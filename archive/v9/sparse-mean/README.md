# Sparse mean estimation at every sample size under moment and tail bounds

[Read the manuscript](output/pdf/main.pdf) · [Main text](main.tex) · [Appendices](appendix.tex) · [Bibliography](references.bib)

## Build

Run `tectonic -X compile main.tex` from this directory. Tectonic generates `main.pdf` in the working directory. The packaged copy is in `output/pdf/`. The main file reads `author.tex` and includes the appendices. The BibTeX database and generated bibliography are both supplied.

## Figure and finite checks

The figure shows theoretical rate factors. Regenerate it with `python figures/draw.py` using NumPy and Matplotlib. The supplied vector PDF is sufficient for compilation.

`verification/estimators.py` implements the estimators. The tests check the geometric posterior, the product inequality and the implementation on finite inputs.

With Python 3.10 or later and NumPy, run the following from this directory.

```sh
python -B verification/test_estimators.py
```

See [verification output](verification/verification.txt). Floating-point residuals can vary with the numerical library. The tests check selected finite cases and do not verify the full theorems. The manuscript describes the use of OpenAI Codex in the research and writing. This is a preprint and has not been peer reviewed.
