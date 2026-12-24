"""Dissections with very large faces: the maximum degree does not see them.

Left, middle: samples with 300 vertices, for a critical offspring law with infinite variance and for
a subcritical one (condensation: one face contains a positive fraction of the vertices). Right: law
of the maximum degree for the second law and n = 2001, against the prediction, which only depends on
mu_0. Needs matplotlib. Runs in about one minute and writes docs/figures/large_faces.png."""
import os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)  # run without installing

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import randtri as rt

BLUE, RED = "#286DB2", "#C0392B"
rng = np.random.default_rng(5)
laws = [("critical, $\\mu_k\\propto k^{-2.5}$", rt.face_power_law(2.5)),
        ("mean 0.6, $\\mu_k\\propto k^{-3.5}$", rt.subcritical_power_law(3.5, 0.6))]


def one_sample(mu, leaves, size=1500):
    seqs, w = rt.sample_leaf_weighted(mu, leaves, size, rng)
    return seqs[rng.choice(size, p=w / w.sum())]


def largest_face(seq):
    """Vertices of the largest face, from the dual tree."""
    best, stack, leaf = [], [], 1
    for c in seq:
        if c:
            stack.append([c, [leaf]])
            continue
        leaf += 1
        while stack:
            stack[-1][0] -= 1
            stack[-1][1].append(leaf)
            if stack[-1][0]:
                break
            face = stack.pop()[1]
            best = max(best, face, key=len)
    return best


fig, ax = plt.subplots(1, 3, figsize=(10, 3.5), gridspec_kw={"width_ratios": [1, 1, 1.2]})
n = 300
for a, (title, mu) in zip(ax, laws):
    seq = one_sample(mu, n - 1)
    deg = rt.dissection_degrees(seq)
    top = int(np.argmax(deg[1:])) + 1
    P = lambda v: (np.sin(2 * np.pi * np.asarray(v) / n), np.cos(2 * np.pi * np.asarray(v) / n))
    face = largest_face(seq)
    a.fill(*P(face), color="#FCEBD4", lw=0)
    a.plot(*P(np.arange(n + 1)), color="#65717E", lw=0.8)
    for e in rt.dissection_edges(seq):
        a.plot(*P(e), color=RED if top in e else BLUE, lw=1.4 if top in e else 0.7)
    a.plot(*P([top]), "o", color=RED, ms=5)
    a.set_title(f"{title}\nlargest face: {len(face)} sides; max. degree: {deg[1:].max()}", fontsize=9)
    a.set_aspect("equal")
    a.axis("off")

mu, n = laws[1][1], 2001
seqs, w = rt.sample_leaf_weighted(mu, n - 1, 6000, rng)
top = np.array([rt.dissection_degrees(s)[1:].max() for s in seqs])
k = np.arange(4, 13)
sim = np.array([w[top == j].sum() for j in k]) / w.sum()
cdf = rt.predicted_cdf_max(rt.typical_tail_dissection(mu[0]), n)  # P(max < k)
ax[2].bar(k, sim, color="#8FB3D9", label="simulation")
ax[2].plot(k, cdf[k + 1] - cdf[k], "-o", color=RED, ms=4, lw=1.2, label="prediction")
ax[2].set_xlabel("maximum degree")
ax[2].set_ylabel("probability")
ax[2].set_title(f"{laws[1][0]}, $n = {n}$", fontsize=9)
ax[2].legend(frameon=False)
ax[2].spines[["top", "right"]].set_visible(False)
fig.tight_layout()
out = os.path.join(ROOT, "docs", "figures", "large_faces.png")
fig.savefig(out, dpi=160)
print("written:", out)
