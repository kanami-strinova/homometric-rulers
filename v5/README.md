# 同差稀疏尺论文再审记录

2026 年 12 月 16 日 · 无署名工作稿 · 基于公开的 [v3](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v3) 和 [v4](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v4)

**结论是保留结果，送交复审。** 本轮没有发现推翻 $3/5$ 的反例。修订稿明确了两处会导出错误结论的读法。Lean 已验证上界的有限代数推导和两类随机集合的存在性，也验证了两类集合与取整、预算和主放置参数能够同时选取。完整的双向统计定理仍须独立复核。

## 先读哪些文件

- [补篇修订稿](paper/addendum-review.pdf) 共 14 页。前 11 页保留原论证和式号。附录 A 给出另一条上界推导，附录 B 给出两类随机选择的有限计数法。
- [主稿修订稿](paper/main-review.pdf) 共 42 页。第 24 页式 (36) 是补篇与统计模型的连接点。两份原文与修改的逐行差异见 [revision.diff](revision.diff)。
- [Lean 全部核验输出](verification.txt) 列出各源码哈希和 78 个声明的公理依赖。[小规模精确计算](interface_check.txt) 另查高斯模型与代数表达式的对应关系。

### 结论的范围

设容量上限为 $|A|^2/d\le Q$，两把尺均完整且在每个距离有相同点对数。局部实高斯模型中，均值已知，估值点的方差为一，估计时方差仍自由，全部 $d$ 个协方差坐标均未知。比较的量为 $F_S=\sum_h\omega_h(I_S^{-1})_{hh}$，即加权逆 Fisher 信息的对角和。此结论不能直接套给任意有偏估计器。

补篇定理 1 第二项主张，存在绝对阈值和正的比较常数，使所有充分大的实数 $Q$、每个整数 $d\ge Q$、每个 $|a|\le 1/2$ 同时满足

$$
\max_{A,B} F_A/F_B\asymp\min(Q^{3/5},\delta^{-3/2}),\qquad
\delta=1-2|a|.
$$

零点处第二项按无穷大理解。最大值取遍有序同差尺对，允许两尺相同。阈值和比较常数与 $a,d,Q$ 无关。达到下界的尺对允许依赖 $a$。本轮机器证明重点在第一项的上界及下界构造的零件。谱隙分支和关于 $\delta$ 的第二个上界仍以正文证明为准。

## 对三项意见的回答

| 审查位置 | 机器核验的结论 | 关键代码 |
| --- | --- | --- |
| 补篇第 2 页式 (3) | 任意非负整数边长、三个严格递增的有符号整数位移。两条矩形能量界可用同一常数 48，包含空矩形。另核对 Green 核逆关系和点对数 | [Rectangle](proofs/Rectangle.lean) 的 `rectangle_bound`、`G_inverse`、`fibre` |
| 第 2–3 页至 $Q^{3/5}$ | 直接以最优二次型测试三个有向滞后，核对协方差分解和四项平方和。用同档跨度、望远镜求和处理重数。由连续三个滞后推出分母下界 $1\le147456QF_B/d^2$ | [Dual](proofs/Dual.lean)、[Covariance](proofs/Covariance.lean)、[Scale](proofs/Scale.lean)、[Envelope](proofs/Envelope.lean)、[Uniform](proofs/Uniform.lean) |
| 附录 A 的最终上界 | 由等权乘积核推导分子界，由实际点集推导计数总量，接入同差条件和二次型原始协方差代价，得到显式五次幂界 | [Equal](proofs/Equal.lean)、[Bridge](proofs/Bridge.lean) 的 `Joint.Runs.homometric_ma` |
| 第 8 页双色填料 | 同时避开同色及跨色禁差。每个允许位移保留线性数量的点对，另证非零平移修复、四类填料直和及副本提升 | [Mask](proofs/Mask.lean)、[Filler](proofs/Filler.lean) 的 `Filler.filler_exists` |
| 第 10 页辅助掩码 | 对每个充分大的 $M$，代入 $D=6M+6,n=100DM^4$。同一个 $W_0$ 含零、避开全部禁差、满足式 (13) 的两个方向及式 (14) 的有序和下界 | [LowMask](proofs/LowMask.lean) 的 `LowMask.addendum_mask` |
| 第 3–6 页及第 11 页 | 验证主等差数列的长度、边缘覆盖数码、相位余量、反射直和、异常区间计数及给定区间界时仍有足够的入选滞后。多个引理以分离或计数界为前提 | [PlacementV4](proofs/PlacementV4.lean) 的 `uniformN`、`mainRightPhase`、`terminalPairs`、`cleanSelected` 等 |
| 同时选参 | 先固定主模板、最小 $N_0$ 和额外预算常数，再选 $C,c,X_0$。对 $X\ge X_0,\delta X^2\le1,X^5\le Q\le d$，同时给出 $M,n,W_0,R_f,S_f$，且 $Cn\le Q,\delta M^2\le1,(cX)^3\le8M^3$。对任意允许的模板宽度都可取 $N\ge N_0$ | [BudgetMask](proofs/BudgetMask.lean) 的 `BudgetMask.uniform_choice` |

### 还需要对照论文的地方

1. **统计解释。** `homometric_ma` 的输入是分子点集、分母有序矩形族以及正的逐滞后方差。它要求完整性、相同计数和点数预算，并要求分子逐项不超过等权高斯配对公式，分母各正滞后有可行二次型，其代价不超过对应方差、正向对角线和在目标处为 $1/2$ 而在其余处为零。没有把矩形界、幂次、分母下界或聚合后的分子界当作假设。要用于真实尺对，仍需主稿 (36)、高斯四阶矩公式、按最大连续段分块及必要的符号变换。程序没有从任意第二把尺自动建立这种分块和统计优化问题。
2. **整尺拼接。** `uniform_choice` 保证两类低位集合和主放置所需尺度同时存在。实际尺的所有高低位组合、各方向普通整数差的唯一性、每个区间的覆盖、最终点数及异常区间总量仍须对照第 3–5 节。尤其要核实 `cleanSelected` 的区间数量和宽度假设是由最终尺产生的。
3. **匹配下界。** 还需把入选滞后的孤立性、两端滤波和无偏修正接成 $F_A$ 与 $F_B$ 的比较，处理小 $X$ 分支。尚无一个以完整模型为起点、以定理 1 的最大值双边估计为终点的 Lean 声明。第三方若继续核验，最有价值的是上述三个连接处。

## 两个反例怎样改变正文

- 令 $S=\{0,1,3,5\}$，重数为 $(4,1,2,1,1,1)$。测试 $h=3$ 时，全局邻居会选到重数为 2 的滞后 2，越过了 $M=1$ 的限制。同档邻居给出 $(1,3,4)$。第 2 页明确先在档内取邻居，再去端点。
- $-D\bmod p\notin C$。填料可有 $s-b=-D$。在 $V_1$ 到 $V_1$ 的方向用偏移 0 与 $D$ 就能得到低位差零。补篇第 9 页只在式 (5) 指定方向讨论特殊数字，并限定每个固定高位解的 $M-2$ 个点对。整把尺的精确点对数仅在式 (10) 筛选且没有其他块干扰的滞后上使用。反例的 $j=0$ 不在筛选范围。

另将固定 $N_0$ 写在 $C_*$ 之前，给出 $r=48$ 的正比例子族。即使 $d=Q$ 也不依赖 $N\to\infty$。辅助掩码单列引理，写出短和至少 $(t+1)/48$ 个表示的依据。主稿摘要限定为一阶移动平均，第 2 页改引第 4.4–4.6 节，第 10.1 节给出显式下界 $d^3/(4Jk^2)$。

## 独立复跑

本轮使用 Lean 4.19.0，提交前缀为 `6caaee842e94`，配套 mathlib v4.19.0。包中不含编译器、mathlib、缓存或外部评审文件。复跑者需准备同版本的已构建 mathlib 及其 Lake 依赖，并将 `MATHLIB4` 设为该仓库根目录的绝对路径。`LEAN_EXE` 可指向匹配的 lean 可执行文件，默认使用 PATH 中的 lean 或原工作区既有环境。原工作区未指定 `MATHLIB4` 时会补充读取既有的 mathlib 编译缓存。运行命令如下。

~~~text
python -X utf8 verify.py
python -X utf8 interface_check.py
~~~

第一条只依赖 Python 3.9 以上标准库和上述 Lean 环境。在新的临时目录逐层重建 13 个模块，警告按错误处理。对 78 个声明检查 `#print axioms` 输出，允许 `propext`、`Classical.choice` 和 `Quot.sound`。各模块源文件哈希见 `verification.txt`。检查通过只说明这些精确声明在当前环境中成立，无独立内核或外部机构背书。

第二条另需 SymPy 1.14.0。对 5 对非平凡同差尺及 1 对相同尺，取 $a=0,\pm1/3,\pm1/2$。共 60 次设计与参数组合、760 次逐滞后检查，含零滞后。按有理数从矩阵直接反演 Fisher 信息，检查对角线约束、符号变换、分块代价、等权配对公式和最优方差比较。此为有限测试。

在 `paper` 目录用 `tectonic main-review.tex` 和 `tectonic addendum-review.tex` 编译两份稿件。主稿配套的 IMS 样式授权文件随附。原稿其余数值实验见公开仓库。`SHA256SUMS.txt` 校验本包正文、证明及记录。此工作稿未变动公开版本。

原始 PDF 的 SHA-256 如下。

~~~text
A0ED8965D5FC4E4F90B62C439EC169FEF5D09B84A761FB7BF5899BC5A85023CB  v3 extended.pdf
EC064A1766DB216F79DBF65E482F756DA22444C6C9D31F67D7F609F7690EDA7B  v4 addendum.pdf
~~~
