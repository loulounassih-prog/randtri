"""GARCH(1,1) and GJR-GARCH(1,1) with Student-t innovations, fitted by maximum likelihood.

Used twice: to separate volatility clustering from the tails (study B: after dividing returns by the
fitted volatility, extremes should no longer cluster), and to forecast risk out of sample (study C1)."""
import numpy as np
from scipy import optimize, signal, special


def garch_variance(r, omega, alpha, beta, gamma=0.0):
    """h_t = omega + (alpha + gamma 1{r_{t-1} < 0}) r_{t-1}^2 + beta h_{t-1}, started at the sample
    variance (gamma = 0: GARCH; gamma > 0: GJR, where falls raise volatility more than rises)."""
    r = np.asarray(r, dtype=float)
    x = np.empty_like(r)
    x[0] = r.var()
    x[1:] = omega + (alpha + gamma * (r[:-1] < 0)) * r[:-1] ** 2
    h, _ = signal.lfilter([1.0], [1.0, -beta], x[1:], zi=[beta * x[0]])
    return np.concatenate([[x[0]], h])


def _t_loglik(z, nu):
    # log-density of a Student-t rescaled to unit variance
    c = special.gammaln((nu + 1) / 2) - special.gammaln(nu / 2) - 0.5 * np.log(np.pi * (nu - 2))
    return c - (nu + 1) / 2 * np.log1p(z ** 2 / (nu - 2))


def fit_garch_t(r, asymmetric=False, p0=None):
    """Fit (mu, omega, alpha, beta, nu), plus gamma if asymmetric (GJR-GARCH). Returns a dict with the
    parameters, the conditional volatility sigma_t, the standardized residuals z_t, the
    log-likelihood, and `raw`, the unconstrained parameter vector.

    p0: a `raw` vector from an earlier fit, to start from (rolling refits): the optimisation then
    skips the slow Nelder-Mead stage. Parameters are optimised in an unconstrained form that keeps
    the model stationary (alpha + gamma / 2 + beta < 1) and nu > 2."""
    r = np.asarray(r, dtype=float)
    mu0 = r.mean()
    v = r.var()

    def unpack(p):
        mu, lo, la, lb, lnu = p[:5]
        lg = p[5] if asymmetric else -np.inf
        a = 1 / (1 + np.exp(-la))
        g = (1 - a) / (1 + np.exp(-lg)) if asymmetric else 0.0  # alpha + gamma < 1
        b = (1 - a - g / 2) / (1 + np.exp(-lb))  # alpha + gamma / 2 + beta < 1
        return mu, np.exp(lo), a, b, 2.05 + np.exp(lnu), g

    def nll(p):
        mu, om, a, b, nu, g = unpack(p)
        e = r - mu
        h = garch_variance(e, om, a, b, g)
        z = e / np.sqrt(h)
        return -np.sum(_t_loglik(z, nu) - 0.5 * np.log(h))

    res = None
    if p0 is not None:
        res = optimize.minimize(nll, np.asarray(p0, dtype=float), method="L-BFGS-B")
        if not np.isfinite(res.fun):
            res = None
    if res is None:
        start = [mu0, np.log(0.05 * v), np.log(0.08 / 0.92), np.log(9.0), np.log(5.0)] + ([np.log(0.05 / 0.9)] if asymmetric else [])
        res = optimize.minimize(nll, start, method="Nelder-Mead", options={"maxiter": 6000, "xatol": 1e-6, "fatol": 1e-6})
        res = optimize.minimize(nll, res.x, method="L-BFGS-B")
    mu, om, a, b, nu, g = unpack(res.x)
    e = r - mu
    h = garch_variance(e, om, a, b, g)
    return {"mu": mu, "omega": om, "alpha": a, "beta": b, "gamma": g, "nu": nu, "sigma": np.sqrt(h),
            "z": e / np.sqrt(h), "loglik": -res.fun, "raw": res.x}


def simulate_garch_t(T, omega, alpha, beta, nu, mu=0.0, rng=None):
    """T days of a GARCH(1,1) with unit-variance Student-t innovations, started at the stationary
    variance. Used by the synthetic market and the tests."""
    rng = np.random.default_rng(rng)
    z = rng.standard_t(nu, T) * np.sqrt((nu - 2) / nu)
    h = np.empty(T)
    r = np.empty(T)
    h[0] = omega / (1 - alpha - beta)
    for t in range(T):
        if t:
            h[t] = omega + alpha * (r[t - 1] - mu) ** 2 + beta * h[t - 1]
        r[t] = mu + np.sqrt(h[t]) * z[t]
    return r


def simulate_max_loss_fhs(n_paths, horizon, mu, omega, alpha, beta, gamma, h0, z_pool, rng):
    """Worst daily loss over `horizon` days, on `n_paths` paths of a (GJR-)GARCH started at variance
    h0, with innovations drawn from `z_pool` (filtered historical simulation: the model's own
    standardized residuals, so no distribution is assumed for the innovations)."""
    h = np.full(n_paths, float(h0))
    worst = np.full(n_paths, -np.inf)
    for _ in range(horizon):
        e = np.sqrt(h) * rng.choice(z_pool, size=n_paths)
        worst = np.maximum(worst, -(mu + e))
        h = omega + (alpha + gamma * (e < 0)) * e ** 2 + beta * h
    return worst
