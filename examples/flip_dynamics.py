"""Maximum degree along the flip chain started from the fan."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # run without installing

import numpy as np
import randtri as rt

n = 400
ch = rt.FlipChain(n, rng=0)
for t in range(0, 6 * int(n * np.log(n)) + 1):
    if t % (n // 2) == 0:
        print(t, round(t / (n * np.log(n)), 2), ch.max_degree())
    ch.flip()
