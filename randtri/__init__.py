"""randtri: exact samplers and extremal statistics for random triangulations,
dissections and stacked triangulations, coded by conditioned Bienaymé–Galton–Watson trees."""

from .laws import (geometric, poisson, binary, power_law, dissection_uniform,
                   p_angulation, face_power_law, stacked_law, subcritical_power_law)
from .sampling import (sample_size_conditioned, sample_leaf_conditioned,
                       sample_stacked_tree, sample_leaf_weighted, lukasiewicz_rotation)
from .structures import (triangulation_degrees, triangulation_edges,
                         dissection_degrees, dissection_edges, stacked_degrees)
from .theory import (typical_tail_triangulation, typical_tail_dissection,
                     typical_tail_pairs, typical_tail_stacked, predicted_cdf_max,
                     unique_max_probability, expected_max)
from .dp import exact_max_degree_law
from .weighted import (typical_law_weighted, typical_tail_weighted,
                       exact_max_degree_law_weighted)
from .flips import FlipChain

__version__ = "0.3.0"
__all__ = ["geometric", "poisson", "binary", "power_law", "dissection_uniform", "p_angulation",
           "face_power_law", "stacked_law", "sample_size_conditioned", "sample_leaf_conditioned",
           "sample_stacked_tree", "lukasiewicz_rotation", "triangulation_degrees", "triangulation_edges",
           "dissection_degrees", "dissection_edges", "stacked_degrees", "typical_tail_triangulation",
           "typical_tail_dissection", "typical_tail_pairs", "typical_tail_stacked", "predicted_cdf_max",
           "unique_max_probability", "expected_max", "exact_max_degree_law", "FlipChain",
           "subcritical_power_law", "sample_leaf_weighted", "typical_law_weighted",
           "typical_tail_weighted", "exact_max_degree_law_weighted"]
