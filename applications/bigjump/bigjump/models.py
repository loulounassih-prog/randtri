"""Laws used as benchmarks: unit-variance Student-t and Gaussian (sampler and log-density, the form
that `conditional` expects), and a one-factor model with Student-t shocks (used in the tests)."""
import numpy as np
from scipy import stats


def standardized_t_sample(nu, size, rng):
    """Student-t with nu > 2 degrees of freedom, rescaled to unit variance."""
    return rng.standard_t(nu, size=size) * np.sqrt((nu - 2) / nu)


def standardized_t_logpdf(nu):
    """Log-density of the unit-variance Student-t with nu degrees of freedom (vectorised function)."""
    s = np.sqrt((nu - 2) / nu)
    return lambda x: stats.t.logpdf(x / s, nu) - np.log(s)


def gaussian_sample(size, rng):
    """Standard Gaussian draws."""
    return rng.standard_normal(size)


def gaussian_logpdf(x):
    """Log-density of the standard Gaussian."""
    return stats.norm.logpdf(x)


def one_factor_t(T, N, beta_mean=1.0, beta_sd=0.3, f_vol=0.01, e_vol=0.018, nu_f=4.0, nu_e=3.0, rng=None):
    """r_{t,i} = beta_i f_t + e_{t,i}, with t-distributed factor and idiosyncratic shocks."""
    rng = np.random.default_rng(rng)
    beta = beta_mean + beta_sd * rng.standard_normal(N)
    f = f_vol * standardized_t_sample(nu_f, T, rng)
    e = e_vol * standardized_t_sample(nu_e, (T, N), rng)
    return f[:, None] * beta[None, :] + e, f, beta
