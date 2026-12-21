"""Exact law of the maximum degree of uniform triangulations by dynamic programming,
compared with the Gao-Wormald prediction (1 - (k+2) 2^-(k+1))^n."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # run without installing

import numpy as np
import randtri as rt

N, K = 300, 20
law = rt.exact_max_degree_law(N, K)
k = np.arange(K + 2)
gamma = (k + 2) * 0.5 ** (k + 1)
for n in (50, 100, 200, 300):
    exact = law[n]                       # P(Delta_n <= K) for K = 0..20
    pred = (1 - gamma[1:K + 2]) ** n     # P(max < K + 1)
    print(n, "Kolmogorov distance:", float(np.max(np.abs(exact - pred))))
