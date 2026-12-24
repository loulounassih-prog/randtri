"""The studies of the project, one module per question. Each study is a function of plain data
(DataFrames or Series), writes its figures to an output folder and returns a dict of results."""
from .a1_crash_days import study_a1
from .a2_market_neutral import study_a2
from .a3_a5_weights_sectors import study_a345
from .b_clustering import study_b
from .c1_tail_forecasts import study_c1
from .c2_risk_overlay import study_c2

__all__ = ["study_a1", "study_a2", "study_a345", "study_b", "study_c1", "study_c2"]
