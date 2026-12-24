"""The Markdown report (REPORT.md) and the JSON file of results, written from the dicts returned by
the studies."""
import os
import numpy as np


def _fmt(x, d=3):
    return "–" if x is None or (isinstance(x, float) and np.isnan(x)) else f"{x:.{d}f}"


def write_report(res, out, title):
    """Write out/REPORT.md from the results of run_all."""
    a1, a2, a3, b = res["A1"], res["A2"], res.get("A345", {}), res["B"]
    L = [f"# {title}", ""]
    L += ["## A. One big jump or a democratic move?", "",
          f"Universe: {a1['N']} stocks, {a1['T']} days. Crash days: the {a1['n_days']} worst days (1%) of the equal-weighted portfolio.", "",
          "### A1. Who carried the crash days?", "",
          "| model | mean share of the worst stock, crash days | rally days |", "|---|---|---|",
          f"| observed | {_fmt(a1['mean_share_observed'])} | {_fmt(a1['mean_share_observed_rally'])} |",
          f"| independent stocks, Student-t (ν̂ = {a1['tail_index']:.1f}), conditioned on each day's loss | {_fmt(a1['mean_share_iid_t'])} | – |",
          f"| independent stocks, bootstrap | {_fmt(a1['mean_share_models']['0'])} | {_fmt(a1['mean_share_models_rally']['0'])} |"]
    for k, v in a1["mean_share_models"].items():
        if k != "0":
            L.append(f"| {k}-factor model (PCA + bootstrap) | {_fmt(v)} | {_fmt(a1['mean_share_models_rally'][k])} |")
    for k, v in a1["mean_share_stress_matched"].items():
        L.append(f"| {k}-factor model, residuals drawn from days of similar market stress | {_fmt(v)} | {_fmt(a1['mean_share_stress_matched_rally'][k])} |")
    L += ["", f"Equal share 1/N = {1 / a1['N']:.3f}. Cumulative variance explained by the first factors: {a1['explained_variance']}.", "",
          "![A1](A1_crash_concentration.png)", "", "![A1 models](A1_models.png)", "",
          "### A2. The idiosyncratic part: market-neutral portfolios", "",
          f"Residuals after removing {a2['k_main']} principal components, divided by their EWMA volatility; portfolios with random long/short signs (so that the market cancels). Theory: i.i.d. variables conditioned on their sum (Student-t with ν̂ = {a2['theory']['tail_index']:.1f}, and Gaussian).", "",
          "| loss (sd) | " + " | ".join(f"{c:g}" for c in a2[str(a2['k_main'])]["bin_centres"]) + " |",
          "|---|" + "---|" * len(a2[str(a2['k_main'])]["bin_centres"]),
          "| observed P(worst > 50%) | " + " | ".join(_fmt(p, 2) for p in a2[str(a2['k_main'])]["p_big"]) + " |",
          "| theory, Student-t | " + " | ".join(_fmt(p, 2) for p in a2["theory"]["student_t"]) + " |",
          "| theory, Gaussian | " + " | ".join(_fmt(p, 2) for p in a2["theory"]["gaussian"]) + " |",
          "| days per bin (per sign draw) | " + " | ".join(f"{n:g}" for n in a2[str(a2['k_main'])]["days_per_bin"]) + " |",
          "", "Large market-neutral losses (beyond 3 sd), per portfolio, and the share of them carried by one stock:", "",
          "| residuals | days beyond 3 sd | P(worst > 50%) on those days |", "|---|---|---|"] + [
          f"| {lab} | {a2['nulls'][key]['days_beyond_3sd']:.1f} | {a2['nulls'][key]['p_big_beyond_3sd']:.2f} |"
          for key, lab in (("observed", "observed"), ("sector_neutral", "sector-neutral"),
                           ("divided_by_daily_median", "each day divided by its median absolute residual"),
                           ("shuffled_in_time", "each stock shuffled in time (independent)"),
                           ("iid_empirical", "i.i.d. from the pooled residuals (simulated, scaled to the same number of days)")) if key in a2["nulls"]] + [
          "", "| loss (sd) | " + " | ".join(f"{c:g}" for c in a2[str(a2['k_main'])]["bin_centres"]) + " |",
          "|---|" + "---|" * len(a2[str(a2['k_main'])]["bin_centres"]),
          "| i.i.d. from the pooled residuals: P(worst > 50%) | " + " | ".join(_fmt(p, 2) for p in a2["nulls"]["iid_empirical"]["p_big"]) + " |",
          "| each stock shuffled in time: P(worst > 50%) | " + " | ".join(_fmt(p, 2) for p in a2["nulls"]["shuffled_in_time"]["p_big"]) + " |",
          "| each stock shuffled in time: days per bin | " + " | ".join(f"{n:g}" for n in a2["nulls"]["shuffled_in_time"]["days_per_bin"]) + " |",
          "", f"Mean absolute correlation of the standardized residuals: {a2[str(a2['k_main'])]['mean_abs_residual_correlation']:.3f}. "
          f"Mean correlation of their absolute values (common volatility): {a2['mean_abs_value_correlation']:.3f}. "
          f"Day-to-day coefficient of variation of the median absolute residual: {a2['median_abs_residual_cv']:.2f}.", "",
          "![A2](A2_idiosyncratic_big_jump.png)", ""]
    if "cap_weighted" in a3:
        cw = a3["cap_weighted"]
        L += ["### A3. Capitalisation weights", "",
              f"From {cw['start']}, when share counts are reported for nearly all stocks (before, they are carried back and overstate the companies that issued many shares, such as banks in 2008-2009). "
              f"Mean share of the worst stock on crash days: {_fmt(cw['mean_share'])}, for a mean largest weight of {_fmt(cw['mean_largest_weight'])} "
              f"(excess concentration {_fmt(cw['mean_excess_concentration'], 2)}; equal weights: {_fmt(cw['mean_excess_concentration_equal'], 2)}). "
              f"Effective number of stocks: {cw['effective_number_first_day']:.1f} at the start, {cw['effective_number_last_day']:.1f} at the end. "
              f"Mean share before {cw['split_date']}: {_fmt(cw['mean_share_first_half'])}; after: {_fmt(cw['mean_share_second_half'])}.", "",
              "| date | worst stock | its weight | largest weight that day | share of the loss |", "|---|---|---|---|---|"]
        L += [f"| {d['date']} | {d['stock']} | {d['weight']:.3f} | {d['largest_weight']:.3f} | {d['share']:.3f} |" for d in cw["most_concentrated"]]
        L += ["", "Largest weights (sanity check of the capitalisations):", ""]
        L += [f"- {d}: " + ", ".join(f"{k} {v:.3f}" for k, v in w.items()) for d, w in cw["top_weights"].items()]
        L += ["", "![A3](A3_cap_weighted.png)", ""]
    if "sectors" in a3:
        L += ["### A4. Sectors", "", "Share of each sector in the loss, divided by its share of the stocks, for the longest crash episodes.", "",
              "![A4](A4_sectors.png)", "", "### A5. The most concentrated crash days (equal weights)", "",
              "| date | worst stock | share of the loss |", "|---|---|---|"]
        L += [f"| {d['date']} | {d['stock']} | {d['share']:.3f} |" for d in a3["equal_weighted_most_concentrated"]]
        L += ["", "![A5](A5_timeline.png)", ""]
    g = b["garch"]
    L += ["## B. Do the worst days come in clusters?", "",
          f"{b['n_days']} daily returns, {b['n_years']} complete years. Threshold: 99% quantile of the daily loss.", "",
          "| estimator | daily losses | GARCH-t residuals |", "|---|---|---|",
          f"| intervals (Ferro–Segers) | {_fmt(b['theta_intervals'], 2)} (90% bootstrap {b['theta_bootstrap_90'][0]:.2f}–{b['theta_bootstrap_90'][1]:.2f}) | {_fmt(g['theta_intervals_residuals'], 2)} |",
          f"| runs (r = 10) | {_fmt(b['theta_runs'], 2)} | {_fmt(g['theta_runs_residuals'], 2)} |",
          f"| dispersion of yearly counts | {_fmt(b['theta_dispersion'], 2)} (Var/Mean = {b['dispersion_index']:.2f}) | {_fmt(g['theta_dispersion_residuals'], 2)} (Var/Mean = {g['dispersion_index_residuals']:.2f}) |",
          f"| intervals, asymmetric GJR-GARCH-t residuals | | {_fmt(b['gjr']['theta_intervals_residuals'], 2)} (runs {_fmt(b['gjr']['theta_runs_residuals'], 2)}) |",
          "", f"Daily gains: intervals estimator {_fmt(b['theta_gains'], 2)}. GARCH(1,1)-t fit: α = {g['alpha']:.3f}, β = {g['beta']:.3f}, ν = {g['nu']:.1f}. "
          f"GJR fit: α = {b['gjr']['alpha']:.3f}, γ = {b['gjr']['gamma']:.3f}, β = {b['gjr']['beta']:.3f}, log-likelihood gain {b['gjr']['loglik_gain']:.1f}.", "",
          "Coverage of the worst-day-of-the-year quantile:", "",
          "| level | " + " | ".join(f"{l:g}" for l in b["levels"]) + " |", "|---|" + "---|" * len(b["levels"])]
    L += [f"| {name} | " + " | ".join(f"{c:.2f}" for c in cv) + " |" for name, cv in b["coverage"].items()]
    L += ["", "![B1](B1_theta_threshold.png)", "", "![B2](B2_theta_rolling.png)", "", "![B3](B3_coverage.png)", "",
          "![B4](B4_counts.png)", ""]
    L += _report_c(res.get("C1", {}), res.get("C2", {}))
    with open(os.path.join(out, "REPORT.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(L))


def _report_c(c1, c2):
    L = ["## C. Out-of-sample risk forecasts", ""]
    if "table" in c1:
        lv = [str(x) for x in c1["levels"]]
        L += ["### C1a. One-day VaR and ES of the index", "",
              f"Forecasts for {c1['n_days']} days, {c1['start']} to {c1['end']}, each from the past only. "
              f"GARCH-type models refitted every year on the previous 10 years.", "",
              "| model | " + " | ".join(f"{float(x):.1%} VaR: violations (rate), Kupiec p, independence p" for x in lv)
              + f" | {c1['es_level']:.1%} ES: mean loss / ES on violation days, p-value |",
              "|---|" + "---|" * (len(lv) + 1)]
        for m, row in c1["table"].items():
            cells = [f"{row[x]['violations']} ({row[x]['rate']:.2%}), {row[x]['kupiec_p']:.3f}, {row[x]['independence_p']:.3f}" for x in lv]
            e = row["es"]
            cells.append(f"{_fmt(e['mean_loss_over_es'], 2)}, {_fmt(e['p_value'], 3)}")
            L.append(f"| {m} | " + " | ".join(cells) + " |")
        L += ["", "Targets: violation rates of " + ", ".join(f"{1 - float(x):.1%}" for x in lv)
              + "; a p-value below 0.05 rejects the model (Kupiec: wrong rate; independence: clustered violations; "
              "ES: the ES is too low).", "", "![C1](C1_var_forecasts.png)", "", "![C1 rates](C1_violation_rates.png)", ""]
        if "worst_day" in c1:
            w = c1["worst_day"]
            L += ["### C1b. The worst day of the coming year", "",
                  f"Forecast at the start of each year, {w['first_year']} to {w['last_year']} ({w['years']} years).", "",
                  "| method | " + " | ".join(f"coverage {x:g}" for x in w["levels"]) + " | pinball loss | mean 95% quantile |",
                  "|---|" + "---|" * (len(w["levels"]) + 2)]
            names = {"naive": "naive (independent days)", "theta": "extremal index", "gjr_fhs": "GJR-GARCH simulation"}
            for k, v in w["score"].items():
                L.append(f"| {names[k]} | " + " | ".join(f"{c:.2f}" for c in v["coverage"])
                         + f" | {v['pinball']:.5f} | {v['mean_q95']:.4f} |")
            L += ["", "![C1b](C1_worst_day_out_of_sample.png)", ""]
    if "table" in c2:
        L += ["### C2. Risk overlay for market-neutral books", "",
              f"{c2['books']} factor-hedged books with random long/short signs, {c2['n_days']} days, {c2['start']} to {c2['end']}. "
              "QLIKE: lower is better. Diebold-Mariano t-statistics: negative means better than the reference. "
              "Scaled book: P&L divided by the forecast volatility, rescaled to unit realized volatility.", "",
              "| forecast | QLIKE | DM t vs diagonal fast | DM t vs diagonal slow | days beyond 3 forecast sd | scaled book: ES 99% | worst day | variation of yearly volatility |",
              "|---|---|---|---|---|---|---|---|"]
        for f, r in c2["table"].items():
            L.append(f"| {f} | {r['qlike']:.4f} | {_fmt(r['dm_t_vs_fast'], 2)} | {_fmt(r['dm_t_vs_slow'], 2)} | "
                     f"{r['share_beyond_3sd']:.2%} | {r['es99_scaled']:.2f} | {r['worst_day_scaled']:.2f} | {r['vol_of_yearly_vol']:.3f} |")
        L += ["", "Speed of the common factor (lambda fixed at 0.9 before looking at the data): QLIKE and DM t against the slow diagonal model, "
              + "; ".join(f"lambda = {k}: {v['qlike']:.4f} (t = {v['dm_t_vs_slow']:.2f})" for k, v in c2["sensitivity_lambda_common"].items()) + ".",
              "", "![C2](C2_volatility_forecasts.png)", "", "![C2 tails](C2_standardized_losses.png)", ""]
    return L


def jsonable(o):
    """Convert numpy types for json; drop the per-day arrays of study A1 (keys "days" and "shares"),
    which are large."""
    if isinstance(o, dict):
        return {k: jsonable(v) for k, v in o.items() if k not in ("days", "shares")}
    if isinstance(o, (list, tuple)):
        return [jsonable(v) for v in o]
    if isinstance(o, np.ndarray):
        return o.tolist()
    if isinstance(o, (np.floating, np.integer)):
        return o.item()
    return o
