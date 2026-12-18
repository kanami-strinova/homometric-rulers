# 待验证与开放问题

[首页](../README.md) · [已有核验记录](../reviewed/README.md) · [历次原稿](https://github.com/kanami-strinova/homometric-rulers/blob/v18/README.md)

[Lean 核验清单](../reviewed/lean/claims.tsv)标明了已完成、部分完成和未逐条认证的命题。有限先验中的 [Durfee 支撑引理](../reviewed/lean/FinitePriors/YoungFilter.lean)已经通过，矩阵球替换及其统计推论仍待完整验证。

## 信息预算与最坏风险

[独立论文修订稿（19 页）](finite-priors.pdf) · [中文导读、源码、查新和复核包](../reviewed/finite-priors.zip)

第 2–4 节独立处理所有预算的上下界、均衡重数下的支撑数和一个反例。第 5–6 节比较信息受限的最坏风险，附录 A–C 给出两条矩阵球替换引理的完整推导。引理要求矩阵位移的 Frobenius 范数平方不超过样本量的固定倍数。独立重组的局限见资料包中的 notes/assembly.md。该笔记只针对一种证明方法，不能说明真实风险比会发散。一般情形的对数缺口仍未解决。下列早期稿保留了推导历史。

[定理与证明](information-curve.md)讨论全部样本提供的信息以及先导批次后的新增信息。命题 1 依赖项目较早的两个矩阵球引理。第 4–5 节给出不需要这些引理的全预算界和反例。反例排除了普遍存在低信息量近最坏先验的设想，未证明两把尺的风险比发散。

[有限支撑下的风险比较](support.md) · [查新与初审](../reviewed/curve-review.md) · [方法局限草稿](method-limits.md) · [有限核查](../reviewed/information-curve-check.txt)

## 独立论文

[Sharp three-lag separation for homometric integer sets（英文 PDF）](three-lags.pdf) 证明两把非全等同差尺的局部正定检验可以双向分离。完整尺也可能需要主对角和两个正滞后。固定单位主对角、直径和一个长滞后时，最优统一间隔为 $7-4\sqrt{3}$。允许两个正滞后自由选取时，最优间隔仍未知。

分离和最优性经过独立 AI 审读。枚举与直积检验见[合并包](https://github.com/kanami-strinova/homometric-rulers/releases/download/v19/homometric-complete.zip)中的 `paper-source/verify.py`。全文尚待独立人工审查，高斯模拟障碍不能推出完整球风险比发散。

## 需要继续核对的论证

* [先验信息量判据](information.md)给出任意同差尺的必要条件。先导误差与条件互信息的整条比较取 $n\ge4$，还依赖 [v15 矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/matrix-ball.md)和 [v16 余数组白化](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/rev-eta.md)。[数值核算](../reviewed/checks.txt)仅检查部分恒等式。
* [固定主对角的补充推导](../reviewed/referee.md)与[两点检验简证](../reviewed/prior-decision.md)来自复核过程。请分别检查原样模拟、衰减模拟和半正定估计的条件。
* [有限样本一般相图](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/sharp.md)、[多重数混合](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v17/multiscale-mixture.md)、[模乘重排](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/modular.md)有部分审读，整套证明仍待核验。在使用 [v17 小投影引理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v17/audit-projection.md)时须保留 $\sigma\ge\max(64,16R)$。

## 尚未解决

在单位阵中心、半径一、$d=j^8$、$p\le j^7$、$n=\lceil j^{5/2}\rceil$ 时，目前的完整球最坏风险比界为 $1\le\mathcal R\le C(1+\log j)$。不能由精确模拟的障碍、辅助实验分离或特制凸子集上的反例推出这个比值发散。

## 按主题找原论文

| 研究稿 | 阅读入口 |
|---|---|
| 同差尺与 Toeplitz 联合信息 | [主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v5/paper/main-review.pdf) · [谱零点增补](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v5/paper/addendum-review.pdf) |
| 局部极小极大风险 | [统计推广](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/minimax/output/pdf/minimax.pdf) · [小样本逼近](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v7/output/pdf/small-sample.pdf) · [距离增量](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v8/output/pdf/comparison.pdf) |
| 稀疏均值与线性恢复 | [稀疏均值](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v9/sparse-mean/output/pdf/main.pdf) · [凸集线性恢复](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v9/linear-recovery/output/pdf/main.pdf) |
| 有限样本同差比较 | [Toeplitz 稿](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v10/output/pdf/main.pdf) · [四区间](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v11/output/pdf/four-regimes.pdf) · [次数下界](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v12/README.md) · [递推比较](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v13/README.md) |

上表按稿件列出。各文中的部分命题另有[验证证据](../reviewed/README.md)。其余档案中的推导若没有明确的核验范围，均按待验证处理。
