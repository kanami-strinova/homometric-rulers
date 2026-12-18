# Risk and information in homometric sampling of Toeplitz covariances

[中文说明](research_zh.md) · [Extended paper](output/pdf/extended.pdf) · [Consolidated paper](output/pdf/merged.pdf) · [Bibliographic checks](refs_zh.md)

Version 3 is an unsigned public research draft. The extended paper is the primary manuscript. The shorter consolidated paper is included as a comparison. Both papers disclose substantial AI use. They have not been independently verified by a human or submitted to a journal. The [previous public version](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v2) is unchanged.

The 30-page consolidated paper includes the earlier local construction and its proof, the real and complex cases, and the infinite-energy results. The 42-page extended paper includes that material and three new sections. Read Sections 9–11 for the strict joint separation, the general ceiling and finite-range lower bounds, and matching linear growth for a fixed density with a spectral gap. The papers are alternative versions of a single project. The separate bibliography patch records the review process and is already reflected in the sources.

Joint comparisons concern a weighted trace of the inverse Gaussian Fisher information with all Toeplitz covariance parameters free, including the variance. The linear order is proved for sufficiently large budgets Q with dimension at least Q to the power 600. This is a sufficient condition in the construction. No claim of linear order for all diverging budgets or for all estimators is intended.

## Reproduce the checks

Use Python 3.10 or newer and NumPy. The reference environment was Python 3.12.9 with NumPy 2.4.4. Run from the unpacked directory, leaving assertions enabled. No external data or network access is needed for these checks.

```sh
python checks/verify.py
```

The driver compares standard output with the text records in the same directory. All 13 tests can also run individually. Section numbers below refer to the extended paper.

| Script | What it checks |
|---|---|
| check_fisher.py | Section 6.5. Exact uniform, signed lagwise and joint loss identities. The 53 distinct rational evaluations certify a polynomial identity after clearing denominators. Two independent matrix formulas agree. |
| check_linear.py | Section 7.3. Innovation expansion versus fourth-order kernel for two filter parameters, including a value outside the small-parameter bound. |
| check_ends.py | Theorem 5.2. Multiplicity near both ends for the modified placement. |
| design_dual.py | Sections 2.3 and 8. Exact rational certificate for a constant strictly above 63/16. Floating-point output is for display only. |
| check_blocks.py | Section 3.2. Complete enumeration of directed integer block pairs, including the common ordinary difference for each group and both orientations after reflection. |
| obstruction_low.py | Independent integer adjacency tests for 11 cyclic templates, including some smaller than the sufficient asymptotic thresholds. |
| obstruction_check.py | Section 3.3. Directness, exact count histograms and ordinary adjacency counts on uncontaminated lags in 18 small-template completions. Some use a separate endpoint period or a smaller admissible spacing than the general proof. The printed mismatch counts include the end and auxiliary lags excluded by the statement. Every retained lag is checked by assertion. |
| edge_check.py | Section 9. Exact local Gaussian covariance identities for three strides, followed by five numerical comparisons of the truncated filter with its integral. |
| balanced_verify.py | Section 10. Grouped counts and signed carries in the balanced construction, selected ordinary integer checks and finite interpolation residuals. |
| alt_check.py | A smaller variant of the split digits of Section 9 using a shorter high index set. It checks directness and local windows. |
| rare_verify.py | An earlier unbalanced version of the rare-lag argument. It checks ordinary neighborhoods and unbiased contrasts. |
| gap_blocks.py | Section 11. Small blocks with one blue residue, grouped counts, direct checks for the smallest template and rational enclosures for the truncated filter residual. The small parameters do not certify all separation constants in the proof. |
| gap_rank.py | Section 11. An exact rational spectral-gap example. It checks the rank of the information update, including lag zero, by the Gaussian trace and product-covariance formulas. |

The finite construction checks isolate steps of the proofs. They do not simulate the full asymptotic family or certify optimality. The numerical inequality in Section 8 and the rational identities in Section 6.5 have finite certificates. The asymptotic theorems do not depend on those computations.

## Build the paper

With Tectonic installed and its TeX bundle available, run the following from this directory. The first build may download fonts and TeX resources.

```sh
cd src
tectonic --outdir ../output/pdf extended.tex
tectonic --outdir ../output/pdf merged.tex
```

The included IMS class and style files are accompanied by their license. The unsigned header does not assert journal submission. The archive contains a SHA-256 manifest for checking the delivered files before rebuilding.
