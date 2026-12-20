# 五项待证结论的复核

2026 年 12 月 20 日更新。最新状态以[本轮四项复核](Results.md)为准。

## 一　强正则图的实现定理

**首个实现定理的对应命题已通过。** 入口为 [SRGAudit.Plant.Nec.realization](Regular/MainProfile.lean)。代码中的 n 是论文的图案阶数 k，宿主图顶点数另计。图以对角为 1、非对角取 ±1 的对称矩阵表示，−1 对应边。对同一个 k 点集合的所有标号取同一规范代表，每个诱导子集只计一次。Core 表示连通且最小度至少三的简单图案。

- [必要性](Regular/Necessity.lean) 适用于任意相同参数的强正则图，顶点按同一有限类型编号。由 k−1 阶计数一致，推出所有不属 Core 的 k 阶图案的带符号坐标差为零。证明显式处理[多个顶点映向同一点](Regular/CancelDup.lean)，没有把任意映射当成单射。
- [整数实现](Regular/ExactDirections.lean) 对每个 k ≥ 4 及每个满足消失条件的整数向量 v，存在阈值 m₀。对所有 m ≥ m₀，令 q = 2^m，构造参数为 (q², (q²−q)/2, (q²−2q)/4, (q²−2q)/4) 的图对，所有低于 k 的诱导计数一致，k 阶计数差是 2q^k v。阈值允许依赖 v。
- [有理基](Regular/RationalBasis.lean) 在每个充分大的固定 q 上，给出一族共享基图和低阶计数的实际计数差。它们按 Core 同构类编号。每个允许的有理向量均存在唯一有理系数展开。这直接给出了维数，代码没有调用 finrank。
- [构造](Regular/Planting.lean) 使用固定有限个指定块和较大的充分阈值。手稿中允许全部块随 q 增长的统一隔离引理及其 64k H_k 阈值未获同等核验。[较短初段的维数定理](Regular/ShortDimension.lean) 已通过，其他扩展仍需另证。

## 二　有限先验与矩阵球替换

**组合引理已通过，两条统计替换引理仍未完成。** [行截断](FinitePriors/YoungDurfee.lean) 和[列截断](FinitePriors/YoungWidth.lean) 均证明，截断系数非零时，含 h 个格子的分拆若最大内接正方形边长为 s，则 h ≥ s(m+s)。这里 m 是截断阈值。

本次用按顺序逐格增长的路径计数定义标准杨表，列情形采用共轭分拆。[反演](FinitePriors/YoungInverse.lean) 和[系数支撑](FinitePriors/YoungFilter.lean) 沿这一定义直接证明。尚缺从解析投影到这些路径系数的表示论论证、[张量估计](FinitePriors/ShapeEstimate.lean)的实际展开输入、概率模型与风险的连接。组合证明不能代替任一方向的统计替换。

## 三　风险随样本数反转

[完整性与重数](Alternation/ExactPair.lean) 已对任意完整底尺 U、V 证明。若它们的跨度为 a、b，则 U+(2a+1)V 与 U+(2a+1)(b−V) 完整、等基数、每个有向距离的重数相同。[特殊距离](Alternation/Bands.lean) 在低位已有指定条带且高位差有唯一代表时给出全部点对。

[增厚后的排序](Alternation/ThickStage.lean) 以未增厚的阶段风险、边缘分布的总变差与相对熵界、可积性等为输入，[范数估计](Alternation/FrobRows.lean) 和[网点估计](Alternation/NetBounds.lean) 处理能量和内外半径。还缺实际的高斯码本、底尺植入、物理观测的分解、有限网存在及边缘概率界。不能据此声称已证明任意多次风险反转，也没有推广到整个算子球。

## 四　三模型比较的小样本下界

**实际有限分布的下界已通过。** [LinearCode.Law.rank_risk](Linear/RankRisk.lean) 中 j=k+r，要求 k ≥ 4、r ≥ 2、1+(r²+2)n ≤ j²。这里的 r 是二进制矩阵的核维数，和风险反转笔记的半径无关。

在每个参数点，独立均匀抽取 n 个核大小恰为 2^r 的二进制矩阵 B，按原稿将 A+B 的输出编码成逐行指示矩阵，再减去均匀基准并缩放。输入为零的那一行恒定且不计入损失。已证明每个均值坐标绝对值不超过 1/2，样本的均值正是目标，任意线性组合的方差不超过系数的平方和。任意估计器都在至少一个参数点具有不低于 2^r/64 的期望平方误差。

[矩阵计数](Linear/RankCount.lean) 把单射和核的图表示配对，证明所需矩阵至少占全部矩阵的 2^(−r²−1)。[直接计数](Linear/Counting.lean) 对每种观测序列，平方误差足够小的参数至多一个，已知参数后噪声序列也唯一。配合[码距](Linear/SeparationCode.lean)，对所有观测序列计数即可给出下界。[协方差](Linear/Actual.lean) 采用实际矩阵的置换对称性、纤维大小和行块分解，未假设目标方差界成立。

[严格比较](Linear/Nonvacuous.lean) 已在非空乘积矩模型中通过。[实际高斯积分与小样本分离](Measured/CounterTheorem.lean)也已验证。平滑噪声增强和一般模型交换定理仍待核验。

## 五　最大度四的 Cholesky 消元

[实图证书](Elimination/Block25.lean) 与[连通性](Elimination/ThreeConnected.lean) 给出 25 点图最大度四、三顶点连通、原边数 47 和两条实际消元轨迹。两条轨迹分别为 104 与 105 条完工边，扣掉原边对应 57 与 58 条填边，运算量为 759 与 742。另有[一般图上界](Elimination/Universal.lean)。

[动态规划](Elimination/Solver.lean) 证明最优性算法正确，并把单块判据等价化为三个整数等式。记 e 为含原边的最终边数，F 为运算量。若 min e = 104、min F = 742、min(17e+F) = 2527，则任何 e = 104 的路径都有 F ≥ 2527−17×104 = 759。第三个数是排除潜在更优路径的关键。

[计算证书](external/README.md) 已覆盖 25 点图全部转移，并在原图定义下给出 [759/742](Elimination/Certificate25.lean)。18 点图也通过了核验。任意长链的具体接合和端口传递仍未完成。
