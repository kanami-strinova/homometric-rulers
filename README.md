# Homometric sampling of Toeplitz covariances

**[Read the v2 manuscript](v2/output/pdf/budget.pdf)** · [Source and checks](v2/README.md) · [Additional verification](verification/README.md) · [Checksums](SHA256SUMS.txt)

Two sampling sets may contain exactly the same number of pairs at every distance. Can their estimation errors differ? Can the better design change when an estimator uses several lags jointly?

## Version 2 · 16 December 2026

*Risk and information in homometric sampling of Toeplitz covariances* extends the original paper. Both manuscripts are unsigned research drafts without journal peer review. Their acknowledgments describe extensive use of AI in the research, proofs, writing and checks.

For the six-mark rulers $A=\{0,1,2,6,8,11\}$ and $B=\{0,1,6,7,9,11\}$, the following values are for a real Gaussian process with unit variance and only one nonzero positive-lag correlation, $r_1=1/3$. All covariance coordinates are estimated, including the diagonal. Smaller values are preferable.

| Criterion | A | B | Preferred |
|---|---:|---:|:---:|
| Equal-weight squared Frobenius risk | 104.7407 | 104.1852 | B |
| Optimal signed unbiased weighting within each lag | 104.7147 | 104.1746 | B |
| Weighted inverse Fisher information for joint estimation | 97.9768 | 99.9859 | A |

The reversal holds for $0<|r_1|\le1/2$ in this model. See Section 6.5 and the [rational certificate](v2/check_fisher.py). The example uses a published pair of rulers credited in the paper.

### Main results

- **Optimal weighting.** For a fixed Gaussian input with spectral density bounded below by a positive constant, suppose $K/\sqrt d\to\infty$ and $K/d\to0$. The worst risk ratio after optimal unbiased weighting within each lag tends to $J=\sum_{t\in\mathbb Z}r_t^2$. The lower limit of the worst ratio of weighted inverse Fisher information bounds is at least $J$. The latter concerns the full local covariance model and does not imply a pointwise lower bound for arbitrary biased procedures.
- **Sampling budget.** With $K=B\sqrt d$ and fixed first-order moving average correlation $a\ne0$, the asymptotic equal-weight gap from $J$ has order $a^2/B^2$ as $B$ increases after taking dimension limits. For $r_t=(1+|t|)^{-1/2}$ the worst equal-weight ratio is asymptotic to $2\log Q$ whenever $Q=K^2/d\to\infty$ and $Q\le d$.
- **Linear processes.** For a fixed square-summable filter with independent identically distributed innovations of finite fourth moment, the equal-weight risk differs from its Gaussian counterpart by at most $|\kappa|d$, where $\kappa$ is the innovation excess kurtosis. An all-pass example shows why the sampling density matters.

### Reproduction

Run the following from the repository root with Python 3.10 or later and NumPy. The first command runs the seven v2 checks. The second runs the additional finite checks on v1.

```sh
python v2/verify.py
python verification/replay.py --only tests
```

[Build the new paper](v2/README.md) · [Review the sharper lag-two bound and optional Lean proofs](verification/README.md)

## Version 1 · 16 December 2026

[Sharp risk ratios for homometric sampling in Toeplitz covariance estimation](homometric.pdf) · [Original release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v1) · [Original README](https://github.com/kanami-strinova/homometric-rulers/blob/v1/README.md) · [Original checks](supplement/README.md)

The first manuscript studies equal-lag averaging for real stationary Gaussian observations. Its PDF and source remain at their original paths. Proposition 7.1 of v2 uses a construction from Section 8 of v1.

## 中文简介

两把尺子能测量的距离和每种距离出现的次数完全相同，采样位置仍会影响估计精度。第 6.5 节给出一对只有六个刻度的尺子。等权平均与逐滞后最优无偏加权都偏好 B，允许跨滞后联合估计时，加权逆 Fisher 信息界却偏好 A。第 5 节研究采样预算，第 7 节讨论非高斯线性过程。附录中的 Lean 证明只覆盖部分有限维命题。
