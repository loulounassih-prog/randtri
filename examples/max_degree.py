"""Compare the simulated law of the maximum degree with the prediction
'maximum of n independent typical degrees' for several models.

    python examples/max_degree.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # run without installing

import numpy as np
import randtri as rt


def kolmogorov(samples, tail, n):
    samples = np.asarray(samples)
    ks = np.arange(samples.min(), samples.max() + 2)
    pred = rt.predicted_cdf_max(tail, n)
    return max(abs((samples < k).mean() - pred[k]) for k in ks)


def main(R=500, seed=0):
    rng = np.random.default_rng(seed)
    n = 2001
    # 1. uniform triangulations (blue tree geometric)
    mu = rt.geometric()
    m = [rt.triangulation_degrees(rt.sample_size_conditioned(mu, n - 1, rng))[1:].max() for _ in range(R)]
    print("uniform triangulations   ", np.mean(m), kolmogorov(m, rt.typical_tail_triangulation(mu), n))
    # 2. triangulations with a power-law blue tree
    mu = rt.power_law(4.5)
    m = [rt.triangulation_degrees(rt.sample_size_conditioned(mu, n - 1, rng))[1:].max() for _ in range(R)]
    print("power-law triangulations ", np.mean(m), kolmogorov(m, rt.typical_tail_triangulation(mu), n))
    # 3. uniform dissections
    mu = rt.dissection_uniform()
    m = [rt.dissection_degrees(rt.sample_leaf_conditioned(mu, n - 1, rng))[1:].max() for _ in range(R)]
    print("uniform dissections      ", np.mean(m), kolmogorov(m, rt.typical_tail_dissection(mu[0]), n))
    # 4. pairs of uniform triangulations
    mu = rt.geometric()
    m = []
    for _ in range(R):
        d1 = rt.triangulation_degrees(rt.sample_size_conditioned(mu, n - 1, rng))
        d2 = rt.triangulation_degrees(rt.sample_size_conditioned(mu, n - 1, rng))
        m.append((d1[1:] + d2[1:]).max())
    print("pairs, summed degree     ", np.mean(m), kolmogorov(m, rt.typical_tail_pairs(), n),
          "predicted mean", rt.expected_max(rt.typical_tail_pairs(), n))
    # 5. stacked triangulations in dimension 2
    tail = rt.typical_tail_stacked(2)
    m = [rt.stacked_degrees(rt.sample_stacked_tree(2, n, rng), 2).max() for _ in range(R)]
    print("stacked, d = 2           ", np.mean(m), kolmogorov(m, tail, n))


if __name__ == "__main__":
    main()
