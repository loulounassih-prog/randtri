"""Groups of words that end or begin between two words, in the same 1,000 sentences in 21 languages.

    python run.py      # downloads the Parallel Universal Dependencies treebanks once (about 40 MB)"""
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import brackets as B
from common import BLUE, GREY, ORANGE, fetch, panel, plt, save

LANG = dict(ar="Arabic", cs="Czech", de="German", en="English", es="Spanish", fi="Finnish", fr="French", gl="Galician", hi="Hindi",
            id="Indonesian", it="Italian", ja="Japanese", ko="Korean", pl="Polish", pt="Portuguese", ru="Russian",
            sv="Swedish", th="Thai", tr="Turkish", zh="Chinese")
LANG["is"] = "Icelandic"
URL = "https://raw.githubusercontent.com/UniversalDependencies/UD_{}-PUD/master/{}_pud-ud-test.conllu"
SHUFFLES = 20


def pooled(sentences):
    e, s = zip(*map(B.counts, sentences))
    return np.concatenate(e), np.concatenate(s), np.array([x.max() for x in e]), np.array([x.max() for x in s])


def main():
    rng = np.random.default_rng(3)
    out, tails = {}, {}
    for c, name in sorted(LANG.items(), key=lambda x: x[1]):
        S = B.read_conllu(fetch(URL.format(name, c), HERE / "data" / f"{c}.conllu"))
        e, s, me, ms = pooled(S)
        ends = [B.counts(h) for h in S]                # bootstrap over sentences
        z = np.array([[x[x >= 1].sum() - (x >= 1).sum(), (x >= 1).sum(), y[y >= 1].sum() - (y >= 1).sum(), (y >= 1).sum()] for x, y in ends], float)
        bs = [z[rng.integers(len(z), size=len(z))].sum(0) for _ in range(1000)]
        ci = np.percentile([[b[0] / (b[0] + b[1]), b[2] / (b[2] + b[3])] for b in bs], [2.5, 97.5], axis=0).T.tolist()
        shuf = [pooled([B.random_order(h, rng) for h in S]) for _ in range(SHUFFLES)]
        k = np.arange(0, 9)
        tails[c] = [(e[:, None] >= k).mean(0), (s[:, None] >= k).mean(0), np.mean([(x[0][:, None] >= k).mean(0) for x in shuf], 0)]
        out[name] = {"sentences": len(S), "words_per_sentence": float(np.mean([len(h) for h in S])),
                     "ratio_ends": B.ratio(e), "ratio_ends_95": ci[0], "ratio_starts": B.ratio(s), "ratio_starts_95": ci[1],
                     "ratio_random_order": float(np.mean([B.ratio(x[0]) for x in shuf])),
                     "largest_per_sentence_ends": float(me.mean()), "largest_per_sentence_starts": float(ms.mean()),
                     "largest_per_sentence_random_order": float(np.mean([x[2].mean() for x in shuf]))}
        print(name, {a: np.round(b, 3).tolist() for a, b in out[name].items() if a.startswith("ratio")})

    fig, ax = plt.subplots(1, 2, figsize=(7.2, 3.3), layout="constrained")
    k = np.arange(1, 9)
    n_gaps = 20000
    for c, i, q, m, lab in (("fr", 0, BLUE, "o", "French, ends"), ("ja", 1, ORANGE, "s", "Japanese, starts"), ("fr", 2, GREY, "^", "French, random order")):
        y = np.array(tails[c][i])[1:]
        keep = y > 5 / n_gaps
        ax[0].plot(k[keep], y[keep], marker=m, color=q, ms=4, lw=1.2, ls={"o": "-", "s": "--", "^": ":"}[m], label=lab)
    ax[0].set(yscale="log", xlabel="$k$", ylabel="share of gaps with at least $k$ groups", xticks=range(1, 9))
    ax[0].legend()
    for name, o in out.items():
        x, y = o["ratio_ends"], o["ratio_starts"]
        ax[1].plot(x, y, "o", color=BLUE if x > y else ORANGE, ms=4)
        ax[1].plot(o["ratio_random_order"], o["ratio_random_order"], ".", color="#AEB8C2", ms=4, zorder=0)
    near = {"Japanese": (5, 2), "Korean": (5, 2), "Turkish": (5, -9), "Hindi": (-3, 6), "Chinese": (5, 1), "Finnish": (6, -4),
            "German": (-14, 7), "Arabic": (-12, -13), "Thai": (-3, 6), "French": (-14, 34), "English": (-30, -13)}
    for name, d in near.items():
        far = dict(arrowstyle="-", color="#9AA7B4", lw=.6, shrinkA=0, shrinkB=3) if abs(d[0]) + abs(d[1]) > 22 else None
        ax[1].annotate(name, (out[name]["ratio_ends"], out[name]["ratio_starts"]), d, textcoords="offset points", fontsize=8, arrowprops=far)
    ax[1].annotate("random order", (.21, .215), (10, -6), textcoords="offset points", fontsize=8, color=GREY)
    ax[1].plot([0, .45], [0, .45], color="#D5DAE0", lw=1, zorder=0)
    ax[1].set(xlabel="ratio for groups that end", ylabel="ratio for groups that begin", xlim=(0, .46), ylim=(-.035, .56))
    panel(ax[0], "a"), panel(ax[1], "b")
    save(HERE / "results", fig, out)
    return fig


if __name__ == "__main__":
    main()
