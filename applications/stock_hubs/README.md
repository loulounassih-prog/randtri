# Are the hubs of a stock network real?

Correlation networks of stocks are often drawn as planar graphs, and their most connected stocks, the *hubs*, are read as leaders of the market. The usual construction, the TMFG (Massara, Di Matteo, Aste, 2016), inserts stocks one by one inside triangles. The result is a **stacked triangulation**, one of the random objects of our paper. So we can ask: how large is the largest hub when there is nothing to see?

**Data.** Daily closing prices of 472 stocks of the S&P 500, February 2013 to February 2018.

![figure](results/figure.png)

*(a) Largest degree of the real network (red line) and of six kinds of random networks. (b) Degree distributions. (c) Of the 20 largest hubs of a year, how many are still among the 20 largest the next year. Bars: 95% ranges.*

## Findings

1. **Pure noise already makes hubs, and the theory gives their size.** With 472 independent series, the largest hub has 34 neighbours on average (95% range 26 to 46). A uniform stacked triangulation, the model of the paper, gives 36 (25 to 55), without any price.
2. **The real network has larger hubs than noise, but the market alone would make them three times larger.** The largest hub, ITW, has 54 neighbours. In a market with one common factor and independent residuals, the largest hub has 156 neighbours (125 to 196).
3. **An ordinary factor model explains the hubs.** With 20 principal components and shuffled residuals, the largest degree is 57 (46 to 73). Nothing is left for a special role of the hubs.
4. **Their turnover is estimation noise.** From one year to the next, 5.2 of the top 20 hubs stay. In an artificial market whose structure never changes, 5.1 do (3.5 to 6.5). A change of hubs is therefore no sign that the market has changed.
5. **Holding the periphery does not pay here.** Portfolios of 30 peripheral stocks have a volatility of 12.8% the next year, random ones 12.9%, and the 30 stocks with the lowest average correlation 12.7%. Pozzi, Di Matteo and Aste (2013) reported an advantage for the periphery, with another measure of centrality, other data and longer periods: this small test does not settle the question.

## Limits

Five years, one market, and only the stocks that survived until 2018. The "factors" are principal components, not named factors. 46 daily returns above 25% in absolute value, mostly splits and spin-offs that the file does not adjust, are set to zero.

## Run

```bash
pip install numpy pandas matplotlib
python run.py                    # downloads the prices once, about 2 minutes
python run.py --csv prices.csv   # your own prices: first column the date, one column per asset
```

`hubs.py` holds the TMFG, the two samplers of random triangulations and the artificial markets; `results/summary.json` holds every number above.

## References

- G. P. Massara, T. Di Matteo, T. Aste (2016). Network filtering for big data: Triangulated Maximally Filtered Graph. *Journal of Complex Networks*. [doi](https://doi.org/10.1093/comnet/cnw015)
- F. Pozzi, T. Di Matteo, T. Aste (2013). Spread of risk across financial markets: better to invest in the peripheries. *Scientific Reports* 3, 1665. [doi](https://doi.org/10.1038/srep01665)
