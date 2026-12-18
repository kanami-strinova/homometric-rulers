# Homometric sampling of Toeplitz covariances

## Version 18 · 18 December 2026

**[中文速读 · 为什么同差尺不能精确模拟彼此的观测](v18/README.md)**

[Finite decision witnesses](v18/direct-obstruction.md) · [Independent derivation](v18/review-channel.md) · [Active coordinates](v18/active-grid.md) · [Modular comparison](v18/modular.md) · [v17 corrections](v18/audit-grid.md) · [v18 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v18)

For distinct non-reflected homometric rulers, no finite sample from one ruler can exactly simulate a single Gaussian observation from the other on an open Toeplitz model with a variable diagonal. We give a finite binary decision problem witnessing each direction. The resulting advantage can be very small. The worst-case ratio for estimating the full matrix under squared Frobenius loss remains open. These AI-assisted research drafts await human review.

## Version 17 · 18 December 2026

**[中文速读 · 分块比较、混合先验与未解问题](v17/README.md)**

[Block comparisons](v17/grid-comparison.md) · [Exceptional counts](v17/trim-high.md) · [Limits of the criterion](v17/grid-limits.md) · [Heterogeneous bands](v17/heterogeneous-example.md) · [Prior mixtures](v17/real-multiscale.md) · [v17 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v17)

Two coarse Gaussian experiments bound the full-ball minimax risk. A local condition on lag counts gives a constant comparison, even with some exceptional lags. A separate family shows that this condition is sufficient but not necessary. We also extend the mixture bounds under explicit hypotheses. The worst-case logarithmic gap over all tables remains open. Codex developed and checked these working proofs. They await independent human review and end-to-end formal verification.

## Version 16 · 17 December 2026

**[中文速读 · 研究成果与开放问题](v16/quick-read.md)**

[Research index](v16/README.md) · [Full ball](v16/sharp.md) · [Prior mixtures](v16/trial-mixture.md) · [Convex submodels](v16/rev-alternation.md) · [v16 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v16)

For fixed positive radius the all-sample constant comparison now covers up to O(d^(5/6)) marks. A separate working theorem quantifies the worst Bayes risk over mixtures of log-concave priors for a constructed family. Risk rankings can alternate on a specially chosen convex submodel. The unrestricted logarithmic gap on the full ball remains open. Codex developed the arguments and checks. They await independent human review and formal verification.

## Version 15 · 17 December 2026

[Research notes](v15/README.md) · [All-sample result](v15/global.md) · [Iterated comparison](v15/global-A-iterated.md) · [Remaining gap](v15/window.md) · [v15 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v15)

For fixed positive radius, these working proofs extend the all-sample constant minimax ratio to complete homometric rulers with O(d^(4/5)) marks. At d = j^8, n = j^3, and up to j^7 marks, the forward comparison covers all rulers. The unrestricted reverse bound and the full phase diagram remain open. Codex developed and checked these arguments. Independent human review and end-to-end formal verification are pending.

## Version 14 · 17 December 2026

[Research notes](v14/README.md) · [Main argument](v14/main.md) · [Independent calculations](v14/audit-chaos.md) · [v14 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v14)

This working proof compares Gaussian covariance sampling to a common Gaussian shift at sample sizes of order √d or larger. Combined with a small-sample lower bound, it gives a constant minimax risk ratio at all sample sizes when the spectral parameter stays bounded below and Qr² = O(√d). The full phase diagram remains open. Codex developed and checked these arguments. They await human review and formal verification.

## Version 13 · 17 December 2026

[Research notes](v13/README.md) · [Sparse construction](v13/sparse-lift.md) · [Recursive comparison](v13/recursive-transfer.md) · [v13 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v13)

A sparse family at the specified sampling budget exhibits a full logarithmic loss in the coordinatewise bound, while all designs with its lag counts have comparable minimax risks. We derive a four-regime law for this family and a recursive upper bound for general count tables at the test parameters. The worst-case ratio across all tables remains open. These AI-developed working proofs await human review.

## Version 12 · 17 December 2026

[Research notes](v12/README.md) · [Two-sided comparison](v12/grid.md) · [Polynomial degree lower bound](v12/degree-log.md) · [v12 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v12)

This update improves the sample-size dependence of the comparison and gives a degree lower bound for polynomial estimators in the v11 family. It also clarifies the Toeplitz range requirement in the v11 transfer note. The general logarithmic gap remains open. The proofs await independent human review.

## Version 11 · 17 December 2026

[中文研究稿](v11/output/pdf/four-regimes.pdf) · [Proofs and checks](v11/README.md) · [v11 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v11)

For a constructed family of homometry classes, the coordinatewise risk bound loses a full logarithmic factor over a range of sample sizes. Every realisation in a class follows the same four-regime minimax law. New comparison arguments cover additional budgets. The unrestricted logarithmic gap remains open. These AI-developed proofs await independent human review.

## Version 10 · 17 December 2026

[Updated Toeplitz paper](v10/output/pdf/main.pdf) · [中文增补稿](v10/output/pdf/extensions.pdf) · [Algorithms and checks](v10/README.md) · [v10 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v10)

This update gives an exact optimiser for the earlier local bound, weighted pilot estimates and mixed differencing steps. Two explicit homometric families admit a uniform two-way O(1 + d/n) comparison. Removing the logarithmic loss for all complete homometric designs remains open. The proofs await independent human review.

## Version 9 · 17 December 2026

[Three manuscripts by YZsx](v9/README.md) · [Release with PDFs and source archive](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v9)

- [Sparse mean estimation at every sample size under moment and tail bounds](v9/sparse-mean/output/pdf/main.pdf)
- [Finite-sample minimax comparison for linear recovery over convex sets](v9/linear-recovery/output/pdf/main.pdf)
- [Local minimax comparison of sparse sampling designs for Toeplitz covariance estimation](v9/toeplitz/output/pdf/main.pdf)

Each preprint includes appendices, figure sources, a bibliography and checks on finite examples. The latter two papers share a polynomial transfer argument. The unrestricted logarithmic gap in the comparison of homometric designs remains open. OpenAI Codex contributed substantially to the research and preparation of these preprints. They have not been peer reviewed.

## Version 8 · 17 December 2026

**[Comparing local Toeplitz risks by the geometry of lag increments](v8/output/pdf/comparison.pdf)** · [TeX](v8/comparison.tex) · [中文说明](v8/README.md) · [v8 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v8)

The [single-group comparison](v8/comparison.md) uses phase modulation and fixed tests to remove the logarithmic loss under explicit conditions on the lag counts. The [multi-group extension](v8/groups.md) handles groups with different levels of precision and controlled coordinate projections. The unrestricted minimax ratio remains open.

A [counterexample](v8/audit-upper.md) shows that a coordinatewise proxy can overstate the risk of every ruler in one homometry class by order $\log L/\log\log L$. The actual risk ratios in that class stay bounded. See the [non-reflected construction](v8/example-check.md), [finite geometry checks](v8/example_checks.py) and [matrix checks](v8/comparison_checks.py).

These unsigned AI-assisted drafts and reviews have not been peer reviewed or formally verified. The PDF retains its original post-v7 working title.

## Version 7 · 16 December 2026

**[A sharp small-sample approximation for local Toeplitz risk](v7/output/pdf/small-sample.pdf)** · [TeX](v7/small-sample.tex) · [中文说明](v7/README.md) · [Reproducible checks](v7/checks.py) · [v7 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v7)

For $x=nQr^2/d$ tending to zero, the new research note derives a uniform approximation to the normalized local minimax risk of one sampling design. It permits fixed radii. A sequence of [complete rulers](v7/sharpness.md) shows that the $x^{1/5}$ remainder for the continuum benchmark cannot be improved uniformly. The best remainder for the ratio of two risks is a separate question.

Two further proof notes address all sample sizes. With $L=d/(nr^2)$ and $\beta=((1+r)/(1-2|a|+r))^{3/2}$, the [replicated construction](v7/replicated.md) gives a proposed lower bound of order $1+\min\{Q^{3/5},\beta,Q/L\}$. The [upper bound](v7/upper.md) replaces the spectral term $\beta$ by $\beta+\log(1+L)$. The necessity of this extra term remains open in this version.

These unsigned, AI-assisted drafts await independent human review. The [finite checks](v7/checks.txt) test selected identities. The Lean results in v6 do not cover the new minimax proofs. The [review](v7/referee.md) addresses v6 and includes a preliminary weaker approximation.

## Version 6 · 16 December 2026

**[Local minimax separation for homometric rulers near a spectral zero](v6/minimax/output/pdf/minimax.pdf)** · [TeX](v6/minimax/minimax.tex) · [Lean theorems](v6/lean/proofs/EndToEnd.lean) · [Verification log](v6/lean/verification.txt) · [中文说明](v6/minimax/README.md) · [v6 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v6)

The [Lean verification](v6/lean/README.md) proves the MA(1) joint Fisher lower bound of order $Q^{3/5}$ from the finite Gaussian information formula. For all sufficiently large real budgets $Q$ and every integer $d\ge Q$, it supplies a complete homometric pair satisfying the budget. The final theorem has no geometric construction hypothesis. A fresh Lean 4.19.0 build checked 51 modules and audited the axioms of 253 declarations. The [progression theorem](v6/lean/proofs/Progression.lean) records additional properties needed for the statistical lower bound.

The new unsigned research draft studies all measurable estimators on a known-center Toeplitz operator-norm ball of radius $r$. For an MA(1) center of first-lag correlation $a$, it derives a worst-case squared Frobenius risk ratio of order $1+\min\{Q^{3/5},nQr^2/d\}$ when $(1-2|a|+r)/(1+r)\le Q^{-2/5}$. Here $n$ counts independent Gaussian samples. At $|a|=1/2$ and $r=Q^{-2/5}$, the sample-size threshold for a ratio of order $Q^{3/5}$ is of order $dQ^{2/5}$.

The minimax results are mathematical arguments pending independent human review. They have not been formalized. The [finite checks](v6/minimax/checks.txt) test intermediate identities. The Lean scope excludes the probability-theoretic derivation of the Gaussian formulas and the complete two-sided statistical theorem. This research was developed with extensive AI assistance.

**[Revised main paper, 42 pages](v5/paper/main-review.pdf)** · **[Revised addendum, 14 pages](v5/paper/addendum-review.pdf)** · [Lean proofs](v5/proofs) · [中文复核记录](v5/README.md) · [v5 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v5)

## Version 5 · 16 December 2026

This revision clarifies which neighboring lags enter the three-lag test, where the exact pair count applies, and how to fix the placement threshold before choosing the budget constants. New appendices give a finite proof of the $Q^{3/5}$ upper bound from quadratic-form hypotheses and a counting argument for both random selections.

The [Lean 4.19.0 audit](v5/verification.txt) covers 13 modules and 78 declarations. It includes the rectangular energy inequalities, the conditional upper estimate, both mask existence results and a simultaneous parameter choice. A separate [exact rational check](v5/interface_check.txt) tests the statistical identities at 760 lag instances. The statistical identification, the complete lower-bound construction and its risk calculation still require independent verification. The two-sided theorem has no end-to-end Lean proof in v5.

These unsigned research drafts were developed with extensive AI assistance. Independent human verification and peer review remain outstanding. See the [revision diff](v5/revision.diff) and [file checksums](v5/SHA256SUMS.txt).

**[Read the 11-page v4 addendum](v4/addendum.pdf)** · [Main paper (v3)](v3/output/pdf/extended.pdf) · [中文说明](v4/README.md) · [Release history](https://github.com/kanami-strinova/homometric-rulers/releases) · [Checksums](SHA256SUMS.txt)

## Version 4 · 16 December 2026

*Sharp joint ratios for a spectral gap and an MA(1) zero* is a research addendum to v3. Theorem 1 gives two growth rates for complete rulers with identical difference counts at every lag. Write $Q=K^2/d$ for the sampling budget. The comparison uses the weighted trace of inverse Fisher information in the full local real Gaussian Toeplitz model with unknown variance.

- **Spectral gap.** For a bounded spectral density that vanishes on one open arc and has a positive lower bound on another, the worst joint ratio has order $Q$ for all sufficiently large $Q$ and every $d\ge Q$. This removes the earlier sufficient condition $d\ge Q^{600}$.
- **MA(1).** For first-lag correlation $a$ with $|a|\le 1/2$, the worst joint ratio has order $\min\{Q^{3/5},(1-2|a|)^{-3/2}\}$ uniformly in $a$. At $|a|=1/2$ the order is $Q^{3/5}$.

The addendum uses equation (36), Section 10.1 and Lemma 11.2 of the [v3 manuscript](v3/output/pdf/extended.pdf). It is an unsigned AI-assisted research draft pending independent human verification and peer review. The bounds concern the local information criterion and do not cover arbitrary biased estimators.

Run `python v4/verify.py` from the repository root with Python 3.10+ and NumPy to check the v4 file hashes and repeat four sets of finite calculations. These computations test selected parts of the proofs.

[LaTeX source](v4/addendum.tex) · [v4 release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v4) · [v4 file checksums](v4/SHA256SUMS.txt)

**[Read the 42-page v3 manuscript](v3/output/pdf/extended.pdf)** · [Source and 13 checks](v3/README.md) · [中文说明](v3/research_zh.md) · [Release history](https://github.com/kanami-strinova/homometric-rulers/releases) · [Checksums](SHA256SUMS.txt)

## Version 3 · 16 December 2026

The new manuscript brings the previous results together and adds Sections 9–11. All versions are unsigned research drafts with extensive AI involvement. Independent human verification and journal peer review are outstanding.

The question is how much joint estimation can distinguish designs with exactly the same number of observed pairs at every lag. Write $Q=K^2/d$ for the budget and $J$ for the sum of squared correlations. We use the weighted trace of inverse Fisher information in the full local real Gaussian Toeplitz model, including unknown variance.

- **Strict separation.** For every nonwhite input of finite energy with a positive spectral floor, the lower limit of the worst joint ratio exceeds $J$ as the budget diverges.
- **Upper bound and finite-range examples.** The ratio is at most $CJQ$ for finite energy. At any prescribed $J>1$, fixed finite-range examples can attain lower-bound exponents arbitrarily close to one, with the input chosen for each exponent.
- **Linear order.** For a bounded spectral density vanishing on an open arc and bounded below by a positive constant on another arc, the ratio has order $Q$ for sufficiently large $Q$ and $d\ge Q^{600}$. The dimension condition is sufficient. The result concerns a local information criterion and does not quantify the error of arbitrary biased estimators.

Run `python v3/checks/verify.py` with Python 3.10+ and NumPy. The checks cover finite cases and identities. See the [v3 reproducibility notes](v3/README.md) for scope.

[Previous manuscript](v2/output/pdf/budget.pdf) · [Additional verification of v1](verification/README.md)

Two sampling sets may contain exactly the same number of pairs at every distance. Can their estimation errors differ? Can the better design change when an estimator uses several lags jointly?

## Version 2 · 16 December 2026

*Risk and information in homometric sampling of Toeplitz covariances* extends the original paper. The v1 and v2 manuscripts are unsigned research drafts without journal peer review. Their acknowledgments describe extensive use of AI in the research, proofs, writing and checks.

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

[第 4 版研究附录](v4/README.md) 去掉了谱隙结果中额外的维数限制，并给出 MA(1) 在整个相关系数范围内的统一增长阶。边界情形的最坏联合信息比为 $Q^{3/5}$ 阶。请结合第 3 版正文阅读。

[第 3 版](v3/research_zh.md) 增加第 9 至 11 节。在谱密度存在整段缺口并满足定理条件时，联合信息界最坏比值可以随预算线性增长。说明中列出了维数要求和有限核查的范围。

两把尺子能测量的距离和每种距离出现的次数完全相同，采样位置仍会影响估计精度。第 6.5 节给出一对只有六个刻度的尺子。等权平均与逐滞后最优无偏加权都偏好 B，允许跨滞后联合估计时，加权逆 Fisher 信息界却偏好 A。第 5 节研究采样预算，第 7 节讨论非高斯线性过程。附录中的 Lean 证明只覆盖部分有限维命题。
