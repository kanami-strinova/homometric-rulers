# v18 的三滞后分离与已有文献

2026 年 12 月 18 日，复核范围为《同差尺的原始高斯观测不能互相精确模拟》第 2 节及其与后文的接口。统计实验比较与非负估计另行查新。

**建议保留三滞后分离，降低端点恢复的创新性表述。** 相位恢复文献能直接给出“同差加端点计数确定到镜像”。正定延拓文献也已有两个位置集合测到相同种类的距离、局部正定条件却不同的例子。这里值得单列的是，距离出现次数也完全相同的任意非平凡尺对，在两个方向上都能用主对角、最长距离和一个内距离严格分离，且谱间隔不随尺长缩小。本次核对未见这部分由已有定理直接给出。下面补了一对完整尺，说明这三条滞后在最坏情形下连一条也省不了。

## 1. 端点恢复有直接先例

Beinert 与 Plonka 的 [Ambiguities in one-dimensional discrete phase retrieval from Fourier magnitudes，§5.1，Theorem 5.1，第 25–26 页](https://static.uni-graz.at/fileadmin/_Persoenliche_Webseite/beinert_robert/Preprints/BeinertPlonka2015.pdf#page=25) 研究已知单个参考脉冲的干涉测量。给定加脉冲前后的傅里叶强度，有限序列只剩一种平凡歧义。这里可对奇偶跨度统一使用该定理。

另见[哥廷根大学的论文副本](https://num.math.uni-goettingen.de/plonka/pdfs/Beinert_Plonka.pdf)第 5 节。

把标记位置加倍，写 $X_S(z)=P_S(z^2)$，在位置 $D$ 加单位脉冲，即取原定理的 $N=2D+1,\ n_0=D,\ C=1$。在单位圆上有

$$
|X_S(z)+z^D|^2
= |X_S(z)|^2+1+
z^{-D}\big[P_S(z^2)+P_S^*(z^2)\big].
$$

同差确定右边的第一项。端点计数 $e_S(h)$ 加上已知两端确定括号内的全部系数，中点重计也恰好吻合。该定理剩下的歧义是关于位置 $D$ 的共轭反射，对实指示序列还原为 $S\leftrightarrow D-S$。所以 v18 第 2 节开头的端点恢复可以直接引此定理，正文保留两行多项式证明更方便读者。无须为半整数中点另作假设。

更早的 Rosenblatt 与 Seymour [The Structure of Homometric Sets，1982，论文摘要](https://epubs.siam.org/doi/10.1137/0603035) 已以卷积和反射因子刻画同差。此处仅核对到原刊摘要。多项式或自相关语言本身不宜列作创新。

## 2. 哪个锥在比较

让 $\Delta=S-S$，以共同的滞后坐标写出

$$
K_S=\{t=t_{\rm even}\in\mathbb R^\Delta:
              (t_{i-j})_{i,j\in S}\succeq0\},\qquad
M_\Delta=\left\{\left(\int\cos(h\theta)\,d\mu(\theta)\right)_{h\in\Delta}:
     \mu\ \text{为有限非负测度}\right\}.
$$

同差尺有同一 $\Delta$，故 $M_\Delta\subseteq K_A\cap K_B$。完整正定 Toeplitz 参数只会产生两侧都合法的协方差。v18 的 $H$ 属于 $K_A$ 却不属于 $K_B$，所以它本身不可能是完整协方差。实际实验使用的是开集内的 $T_*+tH$，且只取足够小的 $t$。建议在首次给出 $H$ 时提示这一点，避免读者误以为一把尺允许的真实物理信号在另一把上不能存在。

| 对照原文 | 已有结果和与本稿的关系 |
|---|---|
| Bakonyi 与 Woerdeman，[Matrix Completions, Moments, and Sums of Hermitian Squares，第 1 章 Theorems 1.3.6、1.3.8，第 19–21 页](https://assets.press.princeton.edu/chapters/s9631.pdf#page=19) | 连续整数段有经典三角矩表示。有限整数位置集合上，所有局部半正定数据都可延拓的充要条件是位置构成等差数列。原书用复 Hermitian 数据。即使知道两套局部检验都比全局延拓宽松，也无法判断两套检验谁包含谁。 |
| Kakariadis、Leimbach、Todorov 与 van Suijlekom，[Operator systems and positive extensions over discrete groups，Corollary 4.15，第 25 页](https://arxiv.org/pdf/2603.29958#page=25)，[Theorem 4.22，第 29 页](https://arxiv.org/pdf/2603.29958#page=29)，[Example 5.22，第 43 页](https://arxiv.org/pdf/2603.29958#page=43) | 前两处给出 Toeplitz 系统与平方和系统的对偶，以及算子正定延拓与完全 Fejér–Riesz 性质的等价。末例的 $\{0,1,3\}$ 和 $\{0,1,2,3\}$ 有相同差集。两者点数、重数不同，且前者嵌入后者，局部锥有单向包含。此例尤其值得引用。 |
| Sremac、Woerdeman 与 Wolkowicz，[Maximum determinant positive definite Toeplitz completions，Theorem 1.1，第 3 页](https://arxiv.org/pdf/1802.00653#page=3) | 给定部分整条对角线的值，并允许其他条目自由补全，刻画何时最大行列式补全保持 Toeplitz。这里未选的滞后固定为零，两尺上各自做主子阵检验，没有自由补全变量。 |
| Kellner、Theobald 与 Trabandt，[A Semidefinite Hierarchy for Containment of Spectrahedra，Assumption 4.3、Proposition 4.4，第 11 页](https://arxiv.org/pdf/1308.5076#page=11) | 线性矩阵不等式可行集包含与系数映射的正性有标准等价。取主对角为 1 并删去双方都未观测的滞后，各系数矩阵支撑互斥，集合非空且每个坐标绝对值至多 1，满足该命题条件。该命题把问题改写成映射正性，布局何时强迫这种正性失败仍需证明。不能只排除完全正映射就断言一般正映射不存在。 |
| Wagner、Park 与 Gerstoft，[Gridless DOA Estimation and Root-MUSIC for Non-Uniform Arrays，式 (26)–(27)，第 5 页](https://arxiv.org/pdf/2003.04457#page=5) | 由非均匀阵列导向向量和非负谱权定义协方差，并考虑对角加噪。这对应有谱表示的模型。v18 的分离方向落在局部锥与谱表示之间的差距中。 |
| Sarangi 等，[Super-resolution with Sparse Arrays，Definition III.1，第 5 页](https://arxiv.org/pdf/2301.01734#page=5) | 共阵冗余系数完全由各滞后出现次数确定。同一系数的误差上界不能判断两套局部正定检验是否互相蕴含。 |

特别地，Example 5.22 附近的区别也可用实数直接看见。取 $(t_0,t_1,t_2,t_3)=(1,3/4,0,0)$，压缩到 $\{0,1,3\}$ 后为正定。连续前三个位置的三阶主子式为 $1-2(3/4)^2<0$。这是对上述旧例的直接计算。因而不要笼统声称首次发现相同距离种类下的正定检验不同。

用调和分析的语言也可精确表达剩余问题。对实向量 $u$，$u^\top H_Su$ 是滞后系数与 $\big|\sum_{s\in S}u_s z^s\big|^2$ 的傅里叶系数按有向差配对。若 $H_A\succ0$ 且 $u^\top H_Bu<0$，这个 $B$ 支撑的模平方就不能写成若干个 $A$ 支撑实多项式的模平方之和。交换两尺亦然。这给出相同差重数下两种受限平方和锥互不包含的直接推论。对照 [Fawzi、Saunderson 与 Parrilo，Theorems 1、1D，第 3–4 页](https://arxiv.org/pdf/1503.01207#page=3)，他们在有限阿贝尔群上通过弦图覆盖选择可用的平方和支撑。该充分条件并未判定两组指定同差支撑之间的双向失败。

## 3. 可加的短推论与最坏情形

**只比较单个正滞后不能保证分开。** 本次为核验所做的枚举给出一对完整尺

$$
A=\{0,1,2,3,5,6,8,10,13\},\qquad
B=\{0,1,3,4,5,6,8,11,13\}.
$$

两尺不同也不互为反射。将间距恰为 $h$ 的点连边，每个连通分量都是一条路径或孤点。下表是两尺各自得到的完全相同的非孤立路径点数，孤点数由总点数 9 补足。

| 正滞后 $h$ | 路径点数 | 距离重数 |
|---|---|---|
| 1 | 4，2 | 4 |
| 2，3，5 | 3，3，2 | 5 |
| 4 | 3，2 | 3 |
| 6，10 | 2，2 | 2 |
| 7，8 | 2，2，2 | 3 |
| 9，11，12，13 | 2 | 1 |

对每个固定的 $h$，两把尺的 $(E_h)_{SS}$ 置换相似，置换可随 $h$ 改变。因此所有 $\alpha I+\beta E_h$ 的两侧压缩都同谱。主对角为零又无法在任一侧严格正定。故在第 2 节式 (2) 这种严格分离中，计入主对角的三个滞后在最坏情况下确实必要。这里没有断言例子本身首次出现，也没有断言谱间隔常数最优。

**去掉同差假定后的定性版本。** 若只要求同样点数 $p$，将两尺平移到最小位置为零。重数不同时选取 $m_A(h)\ne m_B(h)$，以 $J$ 表示全一矩阵。由 $J_S$ 的单重顶特征值，

$$
\lambda_{\max}(J_S+t(E_h)_{SS})
=p+\frac{2m_S(h)}p t+O(t^2).
$$

分别取正、负小 $t$，再从两侧顶特征值中点乘单位阵减去 $J+tE_h$，即得两方向严格分离。重数相同时回到第 2 节。因此等点数时局部锥单向包含就迫使平移或反射等价。这个补充使用全一矩阵，未给非同差情形同样的三滞后限制或统一间隔。

## 4. 写作和查新边界

建议引用已知参考脉冲定理、正定延拓例与正映射包含判据。论文可将贡献说成“对每一对非全等同差尺，给出两个方向的显式三滞后检验和统一谱间隔，并用它们构造有限参数统计见证”。若加上第 3 节小表，还能说明适用于所有完整同差尺的严格分离一般需要两个正滞后。

检索覆盖公开英文网页和 arXiv 全文索引。交叉核对了 homometry、known reference phase retrieval、difference coarray、irregular Toeplitz、positive extensions、trigonometric moments、Fourier support、spectrahedral containment、distance spectrum 和 triple correlations。Gabardo 早期论文未直接取到全文，等差数列判据以上引专著原文为据。检索没有覆盖全部付费文献和未公开手稿，也没有专门评估第 3–4 节统计推导的优先权。未发现直接覆盖整项三滞后定理的先例，不能据此保证首创。
