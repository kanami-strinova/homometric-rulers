# Sharp risk ratios for homometric sampling in Toeplitz covariance estimation

**[Read the manuscript (PDF)](homometric.pdf)** · [LaTeX source](src/homometric.tex) · [Reproducibility notes](supplement/README.md) · [Checksums](SHA256SUMS.txt)

**Version 1 — unsigned research manuscript, 16 December 2026.** This draft has not undergone journal peer review. The acknowledgments describe the extensive use of OpenAI Codex in the research, proofs, writing and verification.

Two sampling sets are homometric if they have the same number of pairs at every separation. How far apart can their estimation errors be when both sets measure every lag?

## Results

The paper studies equal-lag averaging for centered real stationary Gaussian observations. The loss is expected squared Frobenius error, with the diagonal estimated. Both designs use the same process, the same number of marks and the same lag multiplicities.

- When the sampling cap $K_d$ satisfies $K_d/\sqrt d\to\infty$ and $K_d/d\to0$, the maximum risk ratio converges to $J=\sum_{t\in\mathbb Z} r_t^2$ for every fixed atomless spectrum. The limit can be infinite. Both growth conditions are necessary for the formula to hold for every square-summable correlation sequence.
- When the only nonzero positive-lag correlation is $r_2=\delta$, the excess of the maximum ratio over one has order $\delta^2+(K/d)^2|\delta|$ for $|\delta|\le 1/2$ and $C_*\sqrt d\le K\le d$.
- For $r_t=(1+|t|)^{-1/2}$, the maximum ratio grows logarithmically in $K^2/d$ as this budget diverges.

## Reproduce the examples

Run the following from the repository root with Python 3.10 or later. No additional packages are required for verification.

```sh
python supplement/verify.py
```

Compare the output with [the reference run](supplement/results.txt). These finite checks illustrate the proofs.

## Build the manuscript

```sh
cd src
tectonic homometric.tex
```

The vector figure is included. To redraw it, run `python draw_starts.py` in the source directory with ReportLab installed. The unmodified [Bernoulli LaTeX support files](https://github.com/vtex-soft/texsupport.ims_supported-bj) are distributed under their [original license](src/LICENSE-imsart).

## 中文简介

两把尺子的每种距离及其出现次数都完全相同时，采样点的排列仍会影响协方差估计精度。本文研究这一差距在不同采样预算下的最大值，并给出白噪声附近的双参数估计。第 4 节讨论怎样把构造推广到每个充分大的维数，第 7 节给出预算界，第 8 节说明正采样密度下的变化。
