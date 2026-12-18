# Local minimax comparison of sparse sampling designs for Toeplitz covariance estimation

[Read the manuscript](output/pdf/main.pdf) · [Main text](main.tex) · [Appendices](appendix.tex) · [Bibliography](references.bib)

## Build

Run `tectonic -X compile main.tex` from this directory. Tectonic generates `main.pdf` in the working directory. The packaged copy is in `output/pdf/`. The main file reads `author.tex` and includes the appendices. The BibTeX database and generated bibliography are both supplied.

## Figure and finite checks

Run `python figures/make_figure.py` to recompute the finite example and generate the figure source. From the `figures` directory, run `tectonic -X compile rulers.tex` to rebuild the vector PDF. The supplied PDF is sufficient for compilation.

The tests cover polynomial identities, sampling geometry, shift filters, Gram bounds and finite constructions. The second script uses FFTs on arrays of several million entries and can require substantial memory. The companion paper on linear recovery develops the general polynomial argument. The unrestricted comparison near a spectral zero remains open.

With Python 3.10 or later and NumPy, run the following from this directory.

```sh
python -B verification/checks.py
python -B verification/check_geometry.py
```

See [verification output](verification/verification.txt). Floating-point residuals can vary with the numerical library. The tests check selected finite cases and do not verify the full theorems. The manuscript describes the use of OpenAI Codex in the research and writing. This is a preprint and has not been peer reviewed.
