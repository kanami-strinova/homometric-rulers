# Finite-sample minimax comparison for linear recovery over convex sets

[Read the manuscript](output/pdf/main.pdf) · [Main text](main.tex) · [Appendices](appendix.tex) · [Bibliography](references.bib)

## Build

Run `tectonic -X compile main.tex` from this directory. Tectonic generates `main.pdf` in the working directory. The packaged copy is in `output/pdf/`. The main file reads `author.tex` and includes the appendices. The BibTeX database and generated bibliography are both supplied.

## Figure and finite checks

Rebuild the diagram with `tectonic -X compile figure1.tex` in this directory. The supplied vector PDF is sufficient for compilation.

The tests check Gaussian matching coefficients, translated polynomial moments and probability and covariance calculations for binary linear maps. The companion paper on Toeplitz designs uses the same polynomial transfer argument with additional geometric bounds.

With Python 3.10 or later and NumPy, run the following from this directory.

```sh
python -B verification/checks.py
```

See [verification output](verification/verification.txt). Floating-point residuals can vary with the numerical library. The tests check selected finite cases and do not verify the full theorems. The manuscript describes the use of OpenAI Codex in the research and writing. This is a preprint and has not been peer reviewed.
