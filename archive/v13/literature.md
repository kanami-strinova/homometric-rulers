# v12 的独立文献复核与一条有限次数比较

2026 年 12 月 17 日。对照 [rank.md](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/rank.md)、[grid.md](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/grid.md)、[local.md](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/local.md)、[degree-log.md](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/degree-log.md) 和 [audit-grid.md](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/audit-grid.md)。只读核对公开稿。本文的短推论尚待独立复核。

**建议优先保留两条主结论。** 第一条是将同一白化度量下的比较因子压到 $b_A b_B$，其中 $b_S=\max(1,|S|/n)$。第二条是在指定的四段尺族上，近最优的原始样本多项式必须达到对数次数。未检出直接给出任一完整结论的公开定理。秩条件本身与已有理论关系更近。把经典的矩阵球展开与统计估计的再生核定理相接，可以很短地得到任意阶可估性判据和改进后的最优统一分母。建议明确标注这些来源。

**还有一个可立即使用的比较。** 若双方都只用总次数 $D\le 2n+1$ 的原始样本多项式，任意两把完整尺的最优风险满足
$$
 \mathcal M_A^{[D]}\le36\,\Lambda_{\rm w}\mathcal M_B^{[D]} .
$$
这条推论不用网格、点数门槛或 $b_A b_B$。在指定的 $a=0,r=1,Q=d^{1/2},n=d^{5/8}$ 检验点，同差尺在这整个次数范围内只能相差常数倍。更一般的估计器仍可能改善风险。第 4 节给出推导并精确列出尚缺的步骤。

## 1. 低秩系数与 Wishart 无偏估计

### 可以直接定位的先例

- [Jung、Schmutzhard、Hlawatsch，式 (10)–(12)，第 7–8 页](https://arxiv.org/pdf/1210.6516#page=7) 给出似然比内积核、规定均值函数能否由平方可积统计量实现的判据，以及最小方差等于核空间范数平方减去基点均值平方。高斯协方差样本在单位点的核为 $K(X,Y)=\det(I-XY)^{-N/2}$，这是一次高斯积分。局部取 $\|X\|,\|Y\|<1$ 可保证平方可积。
- [Arazy 与 Upmeier，Boundary integration and the discrete Wallach points，§1 式 (1.11)–(1.21)](https://www.esi.ac.at/preprints/esi762.pdf#page=4) 的预印本含有完整的分拆分解、Faraut–Korányi 展开、离散参数下可出现的分拆长度以及分块范数换算。若使用[后来的长稿](https://www.academia.edu/95076126/Boundary_Measures_for_Symmetric_Domains_and_Integral_Formulas_for_the_Discrete_Wallach_Points)，对应的是 §1.1 式 (1.1.10)–(1.1.20)。[Roos，§§3.1–3.3 的 III 型域](https://arxiv.org/pdf/math/0410109#page=9) 核对了复对称 $p\times p$ 矩阵球的秩 $p$、重数参数 $1,0$ 及一般范数 $\det(I-XY^*)$。不同作者可能交换 II 与 III 的编号，引用时宜写出矩阵空间。
- [Misra 与 Upmeier，§4 开头和式 (4.1) 后，第 12 页](https://math.iisc.ac.in/~gm/gmhomefiles/papers/Toeplitz.pdf#page=12) 指出 Shilov 边界 Hardy 空间的参数为复维数除以秩。此处正是 $[p(p+1)/2]/p=(p+1)/2$。故 [audit-grid 第五节](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/audit-grid.md) 中 $N=p+1$ 的边界核有明确前例。该节接着对截断复高斯作比较，再用于估计风险，这两步还需稿件自己的论证。

### 从上述定理到秩条件的距离

以下 $(x)_k$ 表示上升阶乘，$j$ 为齐次次数。对分拆 $\lambda\vdash j$，令 $\ell(\lambda)$ 为其非零行数。经典展开以 Fischer 内积为准，各块的核系数为
$$
 (N/2)_\lambda
  =\prod_i((N-i+1)/2)_{\lambda_i}
  =2^{-j}\prod_{(i,c)\in\lambda}(N+2c-i-1).
$$
Fischer 范数平方等于对称系数张量 Hilbert–Schmidt 范数平方乘 $j!$。所以 v11 的 $U_j^*U_j$ 在该块上的特征值为 $(N/2)_\lambda/j!$。当 $N<p$ 时全部行数大于 $N$ 的块消失。实对称矩阵上的开邻域是这些全纯多项式的唯一集，将核限制在该实邻域没有再丢掉其他块。

1. 给定实对称矩阵 $B$，若 $\operatorname{rank} B\le\ell$，则所有行数超过 $\ell$ 的块都在 $B$ 上取零。理由是式 (1.11)–(1.12) 的生成多项式含一个阶数超过 $\ell$ 的主子式，酉合同不改变秩。Fischer 再生性于是给出 $X\mapsto\langle X,B\rangle^j$ 只含行数不超过 $\ell$ 的块。对 $B=R^*v$ 极化，得到全部所需多项式。每个 $B$ 可以有不同的行空间。
2. 若存在 $\operatorname{rank} B>N$，就在 $N+1$ 个非零特征方向上取行列式。它属于分拆 $(1^{N+1})$，在 $B$ 上非零，故 $\langle X,B\rangle^{N+1}$ 含消失块。平方可积的无偏估计不可能存在。若只要求全正定锥各点可积，同样能以略大的标量协方差支配原点附近密度的各阶导数，再用 [audit-grid 第一节](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/audit-grid.md) 的行列式微分检验。这个扩展超出了直接的平方可积核判据。
3. 对 $1\le\ell\le N$，设 $D_{N,\ell}=(N!/(N-\ell)!)^{1/\ell}$。将上面乘积按列分组，一列高 $h\le\ell$，列内因子的几何平均至少为 $D_{N,h}\ge D_{N,\ell}$。故 $U_j^*U_j$ 在保留块上至少为 $(D_{N,\ell}/2)^j/j!$。这给出 [rank 式 (1)](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/rank.md) 分母 $D_{N,\ell}\ge\max(N-\ell+1,N/e)$，也加强了审计中的 $N/e^2$。当 $p=\ell$、$R$ 等距读取全部对称坐标、目标为 $\det(\Sigma-I)$、基点为 $I$ 时，分拆 $(1^\ell)$ 取等。这个统一分母不能再增大。与[本轮独立复核](review-transfer.md)中由实高斯列正交化得到的数值一致。

多项式均值的局部逆可取有限 Hermite 层，故统计量本身为数据多项式，均值从邻域延拓至全锥。再对白化后的各基点使用样本散布矩阵的充分性和完全性，就得到同一个全域估计量。以上说明精确判据和分母均可短推，尚未查到列出 v12 统计学量词的原样陈述。这里的必要性限定在全正定锥，不能转写为 Toeplitz 子模型本身或极小极大比较的必要条件。

## 2. 网格、单端抽样与局部比较

| 稿件步骤 | 可核对的原文 | 竞合判断 |
|---|---|---|
| [grid §2](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/grid.md) 的多尺度分段线性函数 | [BPX 预条件器的多层范数等价，假设 6.1、引理 6.4、定理 6.5、推论 6.6](https://arxiv.org/pdf/2512.06166#page=20) 和 [Yang、Yu、Zhang，§2.2 式 (2.9) 及定理 2.1](https://arxiv.org/pdf/2610.06987#page=6) | 分层帽函数、层间内积衰减、加法预条件及反应项带来的长度尺度都有先例。后一篇的单元网格取一维且 $s\lesssim H$ 时，去掉整体归一化后层权正有 $\sqrt{s}$ 的量级。其定理 2.1 允许条件数随层数平方增长，不能用它替代 v12 的一致常数。前一篇有嵌套剖分和边界假设。任意缺点将整数区间切为多段时，仍用同一原点、按支撑删除帽函数并保留统一常数，需要另外处理。 |
| [grid §§3–5](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/grid.md) 的卷积估计、只抽较大尺度端点 | [Eldar 等，定义 4.1、定理 4.3](https://arxiv.org/pdf/1905.05643#page=14) 及 [Sarangi 等，定义 III.1、定理 1](https://arxiv.org/pdf/2301.01734#page=5) | 逐滞后平均、重数倒数和与谱误差已有直接先例。v12 需要不同连续段之间也有 $u\in s\mathbb Z$，以减小卷积取样的重复，再将抽样保留的乘积压到秩不超过 $2\dim U$ 的系数空间。原文没有给出这一组合或 $b_A b_B\Lambda_{\rm w}$ 的统计结论。 |
| [local §§1–4](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/local.md) 的局部读数与符号下界 | [Cheng 与 Chen，定理 5.8，推论 5.9](https://arxiv.org/pdf/2606.11110#page=15) | 该文区分了采样后的重数加权距离和全矩阵谱损失。这里的目标是全矩阵平方 Frobenius 风险，还要将容易集合 $P$ 的估计误差和困难集合 $J$ 的共享端点数、覆盖比例放进一次**任意规则**的比较。未检出相同充分条件。 |
| [rank §2](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/rank.md) 和混合反演中的有限阶部分 | [Zhou、Li、Zhang，命题 2.1、式 (3.7)–(3.9)](https://arxiv.org/pdf/2112.15591#page=6) | 不同样本乘积与正交分解是成熟工具。它们直接支持至多样本数阶的无偏估计。更高阶涉及高斯模型的额外结构，不能仅靠重复使用这些乘积。 |

文献对重复与新增部分的区分有实际写作意义。网格证明应保留删结点误差求和和位移限制这两段。若每个连续段自行选原点，单段稳定仍可能成立，跨段卷积却没有同一取样间隔。局部式 (2) 的后验步骤只在联合概率下成立，写成对每个真值条件成立的后验尾界会过强。

## 3. 低次多项式下界

- [Dette 等，定理 4 及式 (13)–(14)，第 8 页](https://www.ism.ac.jp/editsec/aism/pdf/s10463-019-00736-0.pdf#page=8) 给出无截距多项式回归的最优斜率试验设计，用插值基函数导数的绝对值分配权重，并讨论奇数阶 Chebyshev 极值点。该文的插值空间有无截距限制。v12 对一般多项式在中心求导，还要通过窗多项式把抽样位置的一阶绝对矩压到 $s/m$。二者有直接技术亲缘，不宜将导数权重本身列为主要贡献。
- [Schramm 与 Wein，定义 2.1、定理 2.2](https://arxiv.org/pdf/2008.02269#page=10) 处理加性高斯观测，借助累积量上界控制与目标的低次相关性。[Berenfeld、Carpentier、Verzelen，定理 10 与其后讨论](https://arxiv.org/pdf/2408.10004#page=11) 处理带加性噪声的潜在位置矩阵排序，作者还明确说明该定理未覆盖其 Robinson Toeplitz 模型。两者与原始样本的协方差本身含未知滞后这一模型有差别。
- [Slow Beats Fast，定理 4.5、推论 4.9](https://arxiv.org/pdf/2610.08872#page=11) 在随机块模型中已经将低次风险与最坏情形风险直接联系起来，其信息论与计算的结论依赖该模型的对称性和低次相关界。故“有低次估计器的极小极大障碍”这一笼统说法已有前例。

[degree-log 式 (1)](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/degree-log.md) 值得强调的是其**两个不同预算同时生效**。单项有 $r^2/m^2$ 上限，总和可用 $r^2/m$。随机激活和未激活的坐标分别检验偏差与方差，在各自的共同真值上求和。只做单条直线的一阶导数检验无法直接恢复这个总预算。未发现上述原文能直接推出这一公式，或在 v11 指定类上给出同一 $R_D/\mathcal M_S\gtrsim \max(1,\log d/(1+D))$。本轮判断只涉及公开的 v12 结论。对数次数是必要条件，原稿没有给出通用的充分次数或时间复杂度下界。

## 4. 检验点可用的推论，双方次数不超过 $2n+1$ 时可以完全去掉点数代价

这一节是本次核对推出的结果，所需两个引理已经见于[项目 v10 的式 (4)–(5)](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v10/main.tex)。证明保留全部 $n$ 个样本，不做初估，直接利用有限次数使 Taylor 尾为零。以下沿用实高斯模型和全矩阵平方 Frobenius 风险。允许 $n$ 小于任一尺的点数。

对任意完整尺 $S$，令 $\mathcal M_S^{[D]}$ 只对原始样本总次数不超过 $D$ 的多项式规则取下确界。另令 $\mathcal E_S^{[m]}$ 允许任意可测规则，只要求其期望在整个可行域是滞后向量的一个**总次数**不超过 $m$ 的多项式，每个输出分量都须如此。取 $0\le m\le n$。对任意完整尺 $A,B$ 有
$$
 \boxed{\ \mathcal M_A^{[2m]}
 \le 36\Lambda_{\rm w}\mathcal E_B^{[m]}
 \le 36\Lambda_{\rm w}\mathcal M_B^{[2m+1]}.\ }                 \tag{A}
$$
最后一步用中心高斯的奇数阶矩为零、偶数阶矩的配对展开。用期望的**总次数**做假设要强于 [degree-log](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/degree-log.md) 对各输出沿自身方向次数的要求。原始样本多项式均可按 (A) 使用。$D=2m$ 或 $2m+1$ 时，由嵌套性便得开头同次数的比较。

**证明。** 记 $z=t-t^0$，$T_*=T_0+3rI/4$，$C_S=(T_*)_{SS}$，
$$
 L_S z=C_S^{-1/2}T(z)_{SS}C_S^{-1/2},\qquad
 x=L_A z,\qquad L=L_B L_A^{-1}\ \text{定义于 }\operatorname{ran} L_A .
$$
完整性保证左逆存在，$x$ 在该像空间用 Frobenius 正交坐标表示。于是 $\|L\|^2\le\Lambda_{\rm w}$。A 端把单样本外积白化、减去白化的已知中心，再正交投影到 $\operatorname{ran}L_A$，得到二次多项式 $Z$，均值 $x$。真实协方差白化后至多 $4I/3$，故 $\operatorname{Cov}Z\preceq v I$，$v=2(4/3)^2=32/9$。

取 B 上满足均值条件且风险有限的任意规则 $f$，令 $\alpha=1/(6\sqrt{\Lambda_{\rm w}})$，把参数改为 $T'=T_*+\alpha T(z)$。它位于模型内部，因 $\alpha\le1/6$，而且 $(T')_{BB}\succeq(1-4\alpha/3)C_B\succeq7C_B/9$。定义 $P(x)=\mathbb E_{T'} f$，这是总次数至多 $m$ 的多项式。由 v10 式 (4) 在 $(T')_{BB}$ 处白化后合成 $L$，
$$
 \|P_j(x)\|_{\rm HS}^2
 \le (9\alpha\sqrt{\Lambda_{\rm w}}/7)^{2j}
       \frac{(n/2)_j}{j!}\operatorname{Var}_{T'} f .
$$
式 (4) 也适用于在基点平方可积的 $f$。把 $f$ 截断后在基点 $L^2$ 收敛，邻域的似然比和每个固定阶导数都属于该 $L^2$，故可取极限。由于 $T'$ 在内部，限制至该滞后像空间后得到的导数正是 $P$ 的导数。

在 A 端用 v10 式 (5) 的不同样本乘积无偏估计 $P(x)$，称为 $\widehat P$，原始总次数至多 $2m$。对每个 $1\le j\le n$，
$$
 \frac{(n/2)_j}{j!\binom nj}
 \le \frac{(3n/2)^j}{(n/e)^j}=(3e/2)^j .
$$
分母是 $n,n-1,\dots,n-j+1$ 的积，其几何平均至少为 $(n!)^{1/n}\ge n/e$。因此
$$
 \operatorname{Var}\widehat P
 \le \sum_{j=1}^{m}(12e/49)^j\operatorname{Var}_{T'} f .
$$
要得到常数 36，可在上式保留各阶的正交性。具体地，v10 式 (4) 在第 $j$ 阶右侧可把 $\operatorname{Var}_{T'}f$ 换为 $f$ 对白化样本的第 $2j$ 阶 Hermite 正交分量的平方范数。因为似然比的第 $j$ 个协方差齐次系数全在这一阶，详见 [v11 §1.1](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v11/transfer/full_rank.md)，也可用第 1 节的谱上界 $(n/2)_\lambda\le(n/2)_j$。各阶平方范数的和至多为 $\operatorname{Var}_{T'} f$，且 $12e/49<1$。所以 $\operatorname{Var}\widehat P\le\operatorname{Var}_{T'}f$。即使不用这一优化，几何级数也给出绝对常数比较。

最终估计为 $T_0+(\widehat P-T_*)/\alpha$。其偏差平方等于 B 端在 $T'$ 的偏差平方乘 $\alpha^{-2}$，方差也至多乘这一因子。取上确界再取下确界证明 (A)。

**尚缺的结论。** 在检验点 $\Lambda_{\rm w}=1$，因而
$$
 \frac{\mathcal M_A}{\mathcal M_B}
 \le 36\,\frac{\mathcal E_B^{[n]}}{\mathcal M_B}
 \le 36\,\frac{\mathcal M_B^{[2n+1]}}{\mathcal M_B}.
$$
若某序列出现发散的有序风险比，较好一端 B 甚至在只限制均值总次数不超过 $n$ 时也必须遭受发散损失。反过来，只要能证明此参数组每把 B 尺都存在一个均值总次数 $\le n$ 的常数倍近最优规则，即可解决该检验点。v12 的次数下界针对另一族参数和较小的次数，它不排除这里的充分条件。直接把一般规则截断到 $n$ 次会产生偏差和导数余项，需要另行控制。

## 5. 一般比较定理的适用边界

- [Ozminkowski、Jiang、Neykov，定理 4.1 与注 4.2–4.3](https://arxiv.org/pdf/2610.10840#page=14) 和[重尾均值估计的定理 4.4](https://arxiv.org/pdf/2604.05063#page=15) 都有局部熵和样本量条件。可用于观察距离与目标损失成比例的情形。本模型中 $a=0$ 时观察距离平方的权为 $(2-\mathbf1_{h=0})m_h$，目标权为 $(2-\mathbf1_{h=0})(d-h)$。直接换范数会付出权比的条件数。还有第二道障碍，在有内点的完整尺模型上，观测像空间维数为 $d$，足够小的局部球包含欧氏球，故固定足够大分离常数下 $\sup_\delta\log M^{\rm loc}(\delta,c)\gtrsim d$。$n=d^{5/8}$ 不满足该样本条件。
- [Juditsky 与 Nemirovski，命题 3.8、式 (3.17)–(3.19)](https://ems.press/content/serial-article-files/28914?nt=1) 讨论加性噪声下的间接线性恢复。以线性矩阵的算子范数界描述参数集符合其几何思路，也允许任意线性目标，但其保证带对数且风险定义需对齐。不能直接替换一个固定尺的高斯协方差观测。v12 的四段族也提醒人们，仿射样本协方差规则可能与全部规则相差对数。
- [Yang 与 Wu，§5 式 (38)–(41) 和定理 5.1](https://arxiv.org/pdf/2612.16060#page=10) 给出另一个高斯协方差实验中，两两 KL 散度和局部 Fisher 信息相同、极小极大风险顺序随重复次数反转的例子。它警示不能仅凭逐对信息就推出一般比较。其对象是随机效应模型中的子空间，不能当成同差尺的反例。

本次检索覆盖公开网页、可读原文和 arXiv 全文检索，关键词涉及 Wishart、unbiased estimability、discrete Wallach points、Fischer norm、BPX、sparse ruler、coarray、low-degree estimation、local entropy 和 linear recovery。近期预印本可能变动。未检出同一条统计结论只说明本轮未发现直接重合，无法证明首创。
