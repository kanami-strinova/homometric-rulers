# Risk and information in homometric sampling of Toeplitz covariances

Version 2, 16 December 2026. Unsigned research manuscript. The manuscript discloses substantial AI use. It has not been independently peer reviewed.

[PDF](output/pdf/budget.pdf) · [LaTeX](src/budget.tex) · [Prior public manuscript](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v1)

This is a follow-up research draft. The positive-density lower bound in Proposition 7.1 uses the construction in the subsection *A local difference with small total variance* of the prior manuscript, at Git commit d1c3cc95e1dc666c011183d704b65132eddd1509. The statistical results in Section 6 use the new combinatorial theorem in Section 3. The separate-weight criterion assumes access to the true covariance. The joint criterion is a weighted inverse Fisher information bound for the full local Gaussian model. It is not a claim of finite-sample optimality among arbitrary biased estimators.

## Reproduce the checks

Run from this directory with Python 3.10 or later and NumPy. The reference environment used Python 3.12 and NumPy 2.4.4. The two largest tests use NumPy integer arrays. All other scripts use only the standard library. Leave assertions enabled. No external data or network connection is needed to run the checks.

```sh
python verify.py
```

The driver compares each result to the corresponding text file, without rewriting the record.

| Script | What it checks |
|---|---|
| check_fisher.py | Section 6.5. Exact uniform, signed lagwise and joint loss identities. The 53 distinct rational evaluations certify a polynomial identity after clearing denominators. Two independent matrix formulas agree. |
| check_linear.py | Section 7.3. Innovation expansion versus fourth-order kernel for two filter parameters, including a value outside the small-parameter bound. |
| check_ends.py | Theorem 5.2. Multiplicity near both ends for the modified placement. |
| design_dual.py | Sections 2.3 and 8. Exact rational certificate for a constant strictly above 63/16. Floating-point output is for display only. |
| check_blocks.py | Section 3.2. Complete enumeration of directed integer block pairs, including the common ordinary difference for each group and both orientations after reflection. |
| obstruction_low.py | Independent integer adjacency tests for 11 cyclic templates, including some smaller than the sufficient asymptotic thresholds. |
| obstruction_check.py | Section 3.3. Directness, exact count histograms and ordinary adjacency counts on uncontaminated lags in 18 small-template completions. Some use a separate endpoint period or a smaller admissible spacing than the general proof. The printed mismatch counts include the end and auxiliary lags excluded by the statement. Every retained lag is checked by assertion. |

The finite construction checks isolate steps of the proofs. They do not simulate the full asymptotic family or certify optimality. The numerical inequality in Section 8 and the rational identities in Section 6.5 have finite certificates. The asymptotic theorems do not depend on those computations.

## Build the paper

With Tectonic installed and its TeX bundle available, run the following from this directory. The first build may download fonts and TeX resources.

```sh
cd src
tectonic --outdir ../output/pdf budget.tex
```

The included IMS class and style files are accompanied by their license. The unsigned header does not assert journal submission. The [repository manifest](../SHA256SUMS.txt) covers this version, the earlier manuscript and the [additional verification](../verification/README.md).
