# Weighted pilots and mixed differences for Toeplitz sampling

**YZsx · 17 December 2026 · v10**

[English paper, 31 pages](output/pdf/main.pdf) · [中文增补稿，13 页](output/pdf/extensions.pdf) · [Finite checks](verification/results.txt) · [Checksums](SHA256SUMS.txt)

This version updates the [v9 Toeplitz paper](https://github.com/kanami-strinova/homometric-rulers/tree/v9/v9/toeplitz). The other two v9 manuscripts are unchanged. The supplement uses [Theorem 2 of the linear recovery paper](https://github.com/kanami-strinova/homometric-rulers/blob/v9/v9/linear-recovery/output/pdf/main.pdf).

## What changed

* The main paper gives a count-based comparison valid for any two complete sampling schemes, including nonhomometric pairs. Two complete schemes with at most a constant times the square root of the dimension in marks have comparable local minimax risks at every sample size.
* Section 7.1 minimises the explicit expression in (20) in O(d log d) arithmetic and comparison operations after the counts and cells are available. The proof uses a segment tree. Section 8 compares the optimum with both endpoint choices.
* Sections 1 and 2 of the supplement introduce weighted pilot estimates and three algorithms. The first two approximate a grouped objective. The third works directly with the individual lag costs in (1A). All approximation factors concern explicit upper-bound expressions. They do not certify optimal statistical risks.
* Sections 3 and 4 keep an exceptional lag unfiltered or switch between steps 1 and 2 by residue class. Two noncongruent homometric families admit a two-way O(1 + d/n) comparison uniformly up to a spectral zero. In particular, for the comb family with n = d, the new comparison stays bounded while the specified earlier expressions diverge.

## 中文导读

同差的两把尺能测到每个距离的次数完全相同。这里问的是，在一个已知协方差矩阵附近，允许使用任意有偏或无偏估计器时，两把尺的最坏均方误差可以相差多少。

第 1 节按距离的位置和出现次数分配初估权重。第 2 节给出三种算法和精度保证。第 3、4 节讨论另一个问题，某些距离的重数突然跳变，统一做一步差分会把界放大。对文中两族尺，保留例外距离或按余数切换步长，可以控制这种放大。第 13 页解释每种测试能验证什么。

**尚未解决**　对任意完全同差方案，能否一致去掉一般上界中的对数项仍然未知。旧公式发散不能推出实际风险比发散。

## Reproduction

Run in the extracted v10 directory. The checks were run under Python 3.12.9 and NumPy 2.4.4.

```sh
python -B verification/run_all.py
```

| Script in verification | What it checks |
| --- | --- |
| checks.py, check_geometry.py, check_revision.py | Polynomial identities, finite designs, kernel envelopes, likelihood coefficients and count bounds |
| select_lags.py | Exhaustive comparisons for (20), prefix search and the numerical table |
| weighted.py | Exact rational comparisons for the dyadic binary algorithm (2C) |
| continuous.py | Decimal implementation of (2D) against separate piecewise quadratic optimisation for each subset |
| dual_grid.py | Exact rational feasibility and candidate comparisons for (2E) |
| check_hybrid.py, comb_check.py | Integer counts, exceptional lags and phase reconstruction |

The algorithm tests include synthetic integer tables and rational parameter choices. They do not require every input to arise from a sampling scheme. The Decimal implementation can be affected by close ties. Floating point residuals may vary by platform. The checks neither estimate minimax risk nor constitute formal proofs.

For typesetting, the figure PDF and bibliography output are supplied. With Tectonic and its TeX packages available, run the following in this directory. The first two commands regenerate the optional figure. The supplement uses Chinese typesetting with Fandol fonts.

```sh
python -B figures/make_figure.py
tectonic -X compile figures/rulers.tex
tectonic -X compile --outdir output/pdf main.tex
tectonic -X compile --outdir output/pdf extensions.tex
```

SHA-256 hashes refer to the distributed bytes. Recompilation may change PDF metadata.

**Research status.** YZsx is a project identifier. A human participant proposed the problem and selected research directions. OpenAI Codex developed the arguments, prepared the manuscripts and carried out the computational checks. The proofs await independent human review. Neither peer review nor a priority determination is claimed.
