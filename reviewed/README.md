# 已有验证或复核

[首页](../README.md) · [待验证](../pending/README.md) · [原始档案](https://github.com/kanami-strinova/homometric-rulers/blob/v18/README.md)

本页按证据列出具体主张。一个定理有机器证明，不表示整篇文章都已验证。

## 形式化验证

[核验总表与复编方法](lean/README.md) · [本轮四项复核](lean/Results.md) · [稿件与命题对应表](lean/claims.tsv) · [编译汇总](lean/summary.tsv) · [文件散列](lean/SHA256SUMS.txt)

同一目录收录 11 个编译组、492 个正式 Lean 源模块，另有一项独立的错误注入测试。[Measured](lean/Measured/README.md) 将 72 个新模块与 186 个已有模块联合复编，汇总去重。检查环境为 Lean 4.19.0，逐条核验表只覆盖选定稿件中列明的命题。

| 研究方向 | 已核内容和边界 |
|---|---|
| 强正则图 | [实现定理](lean/Regular/MainProfile.lean)给出必要性、整数实现和有理基。[短初段维数公式](lean/Regular/ShortDimension.lean)已证。统一隔离阈值仍待核验。 |
| 有限先验 | [Durfee 支撑](lean/FinitePriors/YoungFilter.lean)及[二项反演](lean/FinitePriors/YoungInverse.lean)已证。[校正级数](lean/FinitePriors/ShapeSeries.lean)给出条件界，[有限阶正向及单阶反向风险](lean/Measured/Degree.md)已对接真实样本。两条替换仍缺投影对应、滤波和极限。 |
| 风险反转 | [底尺组合与镜像](lean/Alternation/ExactPair.lean)和[有条件的增厚界](lean/Alternation/ThickStage.lean)已证。实际高斯组件和完整反转仍待核验。 |
| 三模型比较 | [非高斯下界](lean/Linear/RankRisk.lean)覆盖均值、协方差与任意估计器。[小样本分离](lean/Measured/CounterTheorem.lean)已接通标准高斯积分。一般比较定理仍待核验。 |
| Cholesky | [实图轨迹](lean/Elimination/Block25.lean)和[动态规划正确性](lean/Elimination/Solver.lean)已证。[两张图的内核证书](lean/external/README.md)已通过。未验证具体无限连通图族。 |

## 较早的形式化记录

| 已核范围 | 证据和限制 |
|---|---|
| MA(1) 谱零点的联合 Fisher 信息比 $Q^{3/5}$ 下界 | [最终 Lean 命题](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/lean/proofs/EndToEnd.lean) · [范围和环境](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/lean/README.md) · [原始构建日志](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/lean/verification.txt)。从有限维高斯信息公式出发，覆盖几何构造与预算；概率公式的推导和完整统计相变未形式化。 |
| 矩形能量、掩码与部分算子界 | [证明目录](https://github.com/kanami-strinova/homometric-rulers/tree/v18/v5/proofs) · [核查记录](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v5/verification.txt)。上界须保留原假设。 |
| 配对核、有限维比较与部分几何引理 | [核验说明](https://github.com/kanami-strinova/homometric-rulers/blob/v18/verification/README.md) · [收紧上界](https://github.com/kanami-strinova/homometric-rulers/blob/v18/verification/Refined.lean)。不推广到整篇极限定理。 |

以上链接保留历史发布时的构建记录。当前合并稿的 [MA(1) 双侧界](lean/MA/Global.lean)覆盖两种符号及整个谱参数区间。

## 独立 AI 审读与有限计算

| 研究问题 | 复核入口 |
|---|---|
| 双向三滞后分离、有限决策见证 | [原定理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/direct-obstruction.md) · [独立审查](referee.md) · [精确验证脚本](referee.py)。原始四项主张允许主对角变化。固定对角附加结果另标待核。 |
| 三个滞后是否必要 | [第 3 节及具体尺对](prior-cone.md) · [路径长度验证](check-information.py)。这是对最坏支持大小的结论。 |
| 正定锥与统计决策的近邻文献 | [几何查新](prior-cone.md) · [统计查新](prior-decision.md)。只说明所核对的先例，不能保证首创。 |
| 分块比较、多重数和混合先验 | [分块审查及 v17 勘误](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/audit-grid.md) · [先验审查](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/audit-mixtures.md) · [活动分块](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/review-active.md) · [循环重排](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/review-modular.md) |
| 较早的上、下界及迭代 | [有限样本检查](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v14/README.md) · [迭代审读](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/audit-iterated.md) · [相图材料](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/README.md)。整条依赖链仍列入待验证。 |

独立论文的补充复核见[合并包](https://github.com/kanami-strinova/homometric-rulers/releases/download/v19/homometric-complete.zip)的 `audits/` 目录。新脚本对完整尺穷举至跨度 13，确认一个方向必须用三个滞后的最小跨度是 12，两个方向都必须用三个的最小跨度是 13。该检查与下方覆盖至 17 的分离验证采用不同判据。

## 信息预算研究的有限核查

[有限先验论文](../pending/finite-priors.pdf) · [复核与源码包](finite-priors.zip)

本次发布的预印本共 19 页。资料包中的三份查新针对[修订前的 18 页稿](https://github.com/kanami-strinova/homometric-rulers/commit/d5e811b3fb239c0fa11626cfd52e4297dc112fad)。报告里的页码、漏引和修改意见依据当时的稿件，保留原文便于对照。

| 资料包内位置 | 内容与证据范围 |
|---|---|
| novelty/decision.md | 统计决策、信息预算、有限支撑的近邻文献及候选增量 |
| novelty/matrix.md | 两条矩阵替换引理的理论前身与式 (28) 的审查重点 |
| novelty/rulers.md | 同差尺、重数加权风险和项目早期结果的重叠 |
| notes/assembly.md | 独立重组时的算子范数损失，仅限制该论证方法 |
| audits/ | 原有四份 AI 数学复核、五套检验程序与预期输出 |

修订稿已在图 1 补引 Mandereau 等人例 6.3，在第 1.3 节说明两端极限的项目来源以及相关理论的适用条件。报告中的附加推导单独保留，未据此宣布新定理成立。AI 审读不能认证首创，整篇论文尚未经独立人工评审。

在解压后的 finite-priors 目录用 Python 3.12 和 NumPy 运行 `python -B verify.py`。五套程序已复跑，涵盖分拆、似然、平移恒等式、傅里叶方向和整数构造。LaTeX 源码已从压缩包重编译并逐页核对。程序没有证明全部解析推导或求出一般极小极大风险。

[程序](information-curve-check.py) · [复跑记录](information-curve-check.txt) · [论证范围](../pending/information-curve.md) · [有限支撑的推导与文献对照](curve-review.md)

在本目录运行 `python -B information-curve-check.py`，需要 Python 3 与 NumPy，须保留断言。程序检查整数尺的构造、距离重数、投影、白化、分组固定符号、单比特翻转 KL 和高斯似然二阶矩。对 $j=7$ 的大例使用 FFT 后舍入，另有小型直积的精确计数。程序没有求出极小极大风险的数值，也没有证明矩阵球替换引理。

## 如何复跑

在本目录使用 Python 3。第一项只需标准库，第二项需要 NumPy。

~~~sh
python -B referee.py
python -B check-information.py
~~~

[预期输出](checks.txt) · [结果摘要](summary.md)。有限枚举覆盖至跨度 17，去反射后 234 对。条件后验和选择步骤测试只核查代数。
