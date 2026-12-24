"""bigjump: one big jump or a democratic move? Extremes of sums and maxima of financial returns.

Tools from the probability of conditioned sums (the mechanism behind the maximum degree of random
triangulations) applied to portfolio losses and to the worst days of an index.

Layout: the library (conditional, models, stats, factors, garch, risk, concentration, data, synthetic),
the studies (bigjump.studies, one module per question), and pipeline.run_all, which runs them all."""
from .conditional import conditional_concentration, big_jump_curve
from .models import standardized_t_logpdf, standardized_t_sample, gaussian_logpdf, gaussian_sample, one_factor_t
from .stats import (hill_estimator, extremal_index_intervals, extremal_index_runs, worst_day_var,
                    theta_threshold_curve, theta_bootstrap, rolling_theta, yearly_exceedance_counts,
                    compound_poisson_geometric_pmf, dispersion_theta)
from .factors import pca_factors, simulate_factor_bootstrap
from .garch import fit_garch_t, simulate_garch_t
from . import concentration, pipeline, risk

__version__ = "0.5.0"
__all__ = ["conditional_concentration", "big_jump_curve", "standardized_t_logpdf", "standardized_t_sample",
           "gaussian_logpdf", "gaussian_sample", "one_factor_t", "hill_estimator", "extremal_index_intervals",
           "extremal_index_runs", "worst_day_var", "theta_threshold_curve", "theta_bootstrap", "rolling_theta",
           "yearly_exceedance_counts", "compound_poisson_geometric_pmf", "dispersion_theta", "pca_factors",
           "simulate_factor_bootstrap", "fit_garch_t", "simulate_garch_t", "concentration", "pipeline", "risk"]
