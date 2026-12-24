"""Offspring distributions, as numpy arrays mu[k] = P(xi = k).

Laws with infinite support are truncated at K and renormalised; the default K makes the
truncated mass negligible for the sizes used here (below 1e-30 for the geometric laws)."""
import numpy as np
from math import exp, factorial


def _normalise(p):
    p = np.asarray(p, dtype=float)
    return p / p.sum()


def geometric(K=200):
    """mu_k = 2^-(k+1): the blue tree of a uniform triangulation."""
    k = np.arange(K + 1)
    return _normalise(0.5 ** (k + 1))


def poisson(K=60, lam=1.0):
    """Poisson law of parameter lam (critical for lam = 1)."""
    return _normalise([exp(-lam) * lam ** k / factorial(k) for k in range(K + 1)])


def binary():
    """mu_0 = mu_2 = 1/2 (binary trees; also the dual tree of a uniform triangulation)."""
    return np.array([0.5, 0.0, 0.5])


def power_law(beta, K=100000):
    """Critical law with mu_1 = 0 and mu_k proportional to k^-beta for k >= 2 (beta > 2)."""
    k = np.arange(K + 1, dtype=float)
    w = np.zeros(K + 1)
    w[2:] = k[2:] ** (-beta)
    c = 1.0 / (k * w).sum()
    p = c * w
    p[0] = 1.0 - p.sum()
    if p[0] <= 0:
        raise ValueError("no critical law of this form")
    return p


def subcritical_power_law(beta, mean, K=100000):
    """mu_1 = 0 and mu_k proportional to k^-beta for k >= 2, with the given mean < 1: the condensation
    regime, where a dissection has one face with a positive fraction of the vertices (beta > 2)."""
    if not 0 < mean < 1:
        raise ValueError("mean must be in (0, 1)")
    p = power_law(beta, K) * mean
    p[0] = 1.0 - p[2:].sum()
    return p


def dissection_uniform(K=400):
    """Dual tree of a uniform dissection: mu_0 = 2 - sqrt 2, mu_j = ((2 - sqrt 2)/2)^(j-1), j >= 2."""
    c = (2 - 2 ** 0.5) / 2
    p = np.zeros(K + 1)
    p[0] = 2 - 2 ** 0.5
    j = np.arange(2, K + 1)
    p[2:] = c ** (j - 1)
    return _normalise(p)


def p_angulation(p):
    """Dual tree of a uniform p-angulation: mu_0 = (p-2)/(p-1), mu_{p-1} = 1/(p-1)."""
    mu = np.zeros(p)
    mu[0] = (p - 2) / (p - 1)
    mu[p - 1] = 1 / (p - 1)
    return mu


def face_power_law(beta, K=100000):
    """Boltzmann dissection with face weights mu_j proportional to j^-beta (j >= 2), critical."""
    return power_law(beta, K)


def stacked_law(d):
    """(d+1)-ary trees: the history tree of a stacked triangulation in dimension d."""
    mu = np.zeros(d + 2)
    mu[0] = d / (d + 1)
    mu[d + 1] = 1 / (d + 1)
    return mu


def check_critical(mu, tol=1e-9):
    """True if the mean of mu is 1 (critical law), up to tol."""
    k = np.arange(len(mu))
    return abs((k * mu).sum() - 1) < tol
