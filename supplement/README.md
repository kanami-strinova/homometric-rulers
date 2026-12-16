# Reproducible checks for homometric sampling

Run `python verify.py` with Python 3.10 or later and assertions enabled. No outside package or dataset is needed. A reference run is in `results.txt`. The finite examples illustrate the article. The mathematical results do not require these computations.

## What is checked

- The opening six-point example and the nine-point example of Section 8.2 are tested at five signed values of the lag-two correlation. Each loss is computed independently as a rational Gaussian quadratic-form trace and as a polynomial in the correlation.
- The small example in Section 8.2 has normalized quadratic coefficient 1/69 before transfer. The script computes the transferred coefficients in eleven dimensions. The lemma is asymptotic and these values need not increase monotonically.
- The translation tests check the endpoint and the largest gap of the difference set, as well as the modular weight formula for 3,760 triples of span, quotient and remainder.
- For 36 choices of the two small-ruler parameters, the code checks all multiplicities, the formula for the outer lags, the harmonic sum, the central bounds and the example in Figure 1.
- The last six tests check the fixed parts of the construction of Lemma 8.1 and three reproducible random realizations. Here rho equal to zero is a code option for the deterministic part alone. The selected finite cases illustrate completeness, homometry and counts of consecutive triples. They do not estimate extremal ratios or certify an asymptotic rate.

## Arithmetic and conventions

Index sets include 0 and d-1. Differences are computed with exact integer polynomial products. Slots have room for the largest possible coefficient d. Negative lags are accounted for by doubling positive-lag contributions. The two 12-dimensional examples use exact rational arithmetic. Larger risk summaries use floating point and are rounded for display. The comparison of the large lag counts uses exact integers. Seeds for the random masks are in the last function. As in the paper, the size parameter K is an upper bound.

The public supplement is self-contained. The manuscript source includes a separate optional ReportLab script that draws the figure from the same sets.
