# 同差稀疏尺 v13 查新与谱误差对照

2026 年 12 月 17 日。核对 [v13 主证明](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/sparse-lift.md)、[变重数证明](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/review-variable.md)、[带验证的递推](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/recursive-transfer.md)，并与 [v11 四段稿](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/four-regimes.tex)、[前轮查新](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/literature.md)比对。下文评价公开先例能否直接推出 v13。第 2 节是本次另行推导的对照，尚未经独立审稿。未改动公开稿。

**判断。** 建议保留四段风险与递推比较，把最强的主张落在“稀疏预算下真实可实现的一整族重数表”。最接近的外部文献能在这些表上给出很有力的谱误差下界。换成 v13 的逐项平方和后，该文献并未给出四段式。最接近的内部先例是同一项目的 v11，已包含四段形状及选频引理。v13 要解释的进展是如何把少数困难距离扩成宽度增长的整段，仍兼顾点数、完整覆盖、可变重数和全部同差实现。

**通俗含义。** 在指定样本量下，如果要在所有方向上都估得准，这组尺的最坏方向仍可能有常数大小的误差。如果改看整张矩阵的总平方误差再除以矩阵边长，最优误差已经降到 $1/\log j$ 的量级。用每个距离单独估算会多算一个对数。同表的不同尺在这里都能得到这一改善，因而不能据此说某一把比另一把差了一个对数。

## 1. 四段式的已有部分与新增环节

| 可核对的已有结果 | 可直接借用的部分 | v13 还需证明的部分 |
|---|---|---|
| [Averkov 与 Langfeld，命题 1.1](https://arxiv.org/pdf/1412.7676#page=3) | 直和中反射一个加数保持差多重集。两个加数都非中心对称时可得非平凡同差对。 | 把指定的整段低重数距离放入完整尺，压低其他距离的重数倒数之和，安排尾端进位和点数，再约束每一种同差实现的最长连续段。直接使用该命题只保证所造两把尺同差。 |
| [Eldar、Li、Musco 与 Musco，定义 4.1 及定理 4.3](https://arxiv.org/pdf/1905.05643#page=14)和 [Sarangi 等，定义 III.1](https://arxiv.org/pdf/2301.01734#page=5) | 固定尺、按距离平均、重数倒数和及相应误差控制已有先例。 | v13 的 $G$ 同时计入全矩阵中的重复次数和总能量限制。固定估计量的界并未给出所有估计器中的最优风险，更无法得出所有同差实现的风险比。 |
| [Cheng 与 Chen，定理 5.8、推论 5.9](https://arxiv.org/pdf/2606.11110#page=15)及[注 5.12](https://arxiv.org/pdf/2606.11110#page=17) | 在单位阵附近对固定尺做打包检验。观测差异按 $m_h$ 加权。高斯原始数据也受该下界限制。 | 该文用算子范数分开候选参数。v13 则要在完整矩阵的平方 Frobenius 距离下同时积累多个窗口的损失。下节给出同一族尺上可直接比较的两种量级。 |
| [Aolaritei、Jordan、Pathak 与 Ulichney，§1.1 及定理 1](https://arxiv.org/pdf/2506.10354#page=6) | 高斯序列的 $\ell_p$ 球上，线性估计在某些区间失去最优性，$p=1$ 时可用非线性投影达到最优阶。 | v13 的带内误差来自同一组高斯向量的乘积，相关性随参数和端点变化。把每个角度的系数向量分成前 $q$ 项和其余项后，才分别出现稀疏误差和 $1/q$ 平台。序列模型本身并未把这些向量同时实现为一张 Toeplitz 矩阵。 |

**内部版本的区别。** [v12 中对 v11 的查新](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v12/literature.md)已讨论插值泛函、随机多面体、Sidon 集及高斯序列稀疏风险。v13 沿用[同一批频率控制所有系数的引理](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/all-coefficients.md)。从单点推向宽频带时，不能单纯把 $n$ 改成 $n\rho/U$。上界需在移频后同时保留各带内的低频多项式，用插值分离载波，再对角度积分。下界在约 $U$ 行的 Fejér 窗口中放入独立标签，靠整体模板间距把判错转回矩阵误差。窗口行数始终是 $U$ 的量级。$\rho$ 改变的是单个标签在观测中的可辨别性。带尾重数恒为三，也须另算倒数和。这些步骤是本版相对旧版最值得说明的部分。

## 2. 可补充的短推论，同一组尺在两种损失下表现不同

沿用 v13 [变重数稿的全部假设](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/review-variable.md)，特别是至少半数频带满足 $\rho_i=\rho$。令
$$
 \mathcal O_S=\inf_{\widehat T}\sup_T
 \mathbb E_T\|\widehat T-T\|_{\mathrm{op}}^2,\qquad
 \Phi=\sum_{h=0}^{d-1}m_h^{-1}.
$$
对每个实现、全部 $n\ge1,\ 0<r\le1,\ |a|\le1/2$，有
$$
 \boxed{\displaystyle
 \mathcal O_S\asymp \min\{r^2,\Phi\log d/n\}
 \asymp r^2\min\{1,K\log d/u\},\qquad u=nr^2\rho/U.}
$$
此处是**未量化**独立实高斯向量。下界用 [Cheng 与 Chen 补充材料，命题 S3.7、推论 S3.8](https://arxiv.org/pdf/2606.11110#page=49)中的谱打包，改动中心和半径。上界用直接的高斯二次型集中。原文[推论 5.10](https://arxiv.org/pdf/2606.11110#page=16)另含量化模型和样本量限制，故不宜把本式整体归给原文，也不宜主张谱打包是本稿首创。

**验证打包条件。** 令 $J$ 为所有 $\rho_i=\rho$ 的带内中央 $2U-1$ 个距离的并。由变重数稿式 (2)–(4)，
$$
 |J|\asymp KU,\qquad m_h\asymp\rho\ (h\in J),\qquad
 \sum_{h\in J}m_h^{-1}\asymp\Phi\asymp KU/\rho .
$$
又 $h/d\in[7/12,3/4]$。置 $a_h=(1-h/d)/m_h$，$A_J=\sum_{h\in J}a_h$，故 $A_J\asymp\Phi$ 且 $A_J^2/\sum_{h\in J}a_h^2\asymp KU\gtrsim d^{5/8}$。上述命题 S3.7 保证有频率集合 $\Theta\subset[0,1]$，$\log|\Theta|\gtrsim\log d$，使
$$
 H(t)=\sum_{h\in J}a_he^{2\pi iht},\qquad
 |H(2\theta)|,\ |H(\theta\pm\theta')|\le\zeta A_J
$$
对所有相异 $\theta,\theta'\in\Theta$ 成立，取固定 $0<\zeta<1/3$。

**把原下界平移。** 取 $T_*=T_0+rI/2$。在 $J$ 上令
$$
 b_h^\theta=m_h^{-1}\cos(2\pi h\theta),\qquad
 \delta=c\min\left\{\frac r\Phi,\sqrt{\frac{\log d}{n\Phi}}\right\},
 \qquad T_\theta=T_*+\delta T(b^\theta),
$$
其余 $b_h^\theta$ 置零。因 $\|T(b^\theta)\|_{\rm op}\le2\Phi$，小常数 $c$ 使扰动至多 $r/4$，故可行。以第 $s$ 个分量为 $d^{-1/2}e^{2\pi is\theta}$ 的单位向量测试两模板之差，用余弦乘积公式，得到
$$
 \|T_\theta-T_{\theta'}\|_{\rm op}
 \ge\delta\,[A_J+\Re H(2\theta)-\Re H(\theta-\theta')-\Re H(\theta+\theta')]
 \ge (1-3\zeta)\delta A_J.
$$
每个实现的最长连续段至多三，故 $(T_0)_{SS}$ 最小特征值至少 $1-1/\sqrt2$。从 $T_*$ 到 $T_\theta$ 的观测协方差整条线段也有该下界。由高斯相对熵公式和 $-\log\det$ 的二阶导数，$n$ 样本的相对熵相对于参考 $T_*$ 至多
$$
 Cn\delta^2\|T(b^\theta)_{SS}\|_F^2
 =2Cn\delta^2\sum_{h\in J}m_h(b_h^\theta)^2
 \le2Cn\delta^2\Phi\le 2Cc^2\log d.
$$
选 $c$ 足够小，由 Fano 不等式和最近模板解码，最坏平方误差至少是 $(\delta\Phi)^2$ 的常数倍。

**上界。** 对同距离的乘积做平均，再用 $2d$ 阶循环矩阵嵌入。每个特征值误差是 $n$ 个中心化高斯二次型的平均，原始滞后系数绝对值至多二。单样本对应二次型矩阵的 Frobenius 范数平方至多 $4\Phi$，白化后再乘绝对常数，因为真实观测协方差的算子范数至多三。用卡方矩母函数给出的二次型尾界，在 $2d$ 个频率上取并集再积分，得
$$
 \mathbb E\|\widehat T-T\|_{\rm op}^2
 \lesssim \Phi\big(\log(4d)/n+\log^2(4d)/n^2\big).
$$
当 $n\ge\log(4d)$ 时第二项可吸收。其余情形用中心估计即可，因为 $\Phi\gtrsim j^5$。始终可在两条规则中按已知参数选上界较小者。这就得到所列公式。

在 $n=j^5,r=1$ 时，$\mathcal O_S\asymp1$ 而 $\mathcal M_S/d\asymp 1/\log j$。这里除以 $d$ 是为把两种平方风险的中心估计上界都归一到一。$\mathcal M_S/d$ 不是逐元素均方误差，后者的分母为 $d^2$。这一对照也解释了为何不能把已有的谱范数下界直接乘 $d$ 当作 v13 的下界。

## 3. 带验证的递推与已有统计方法

**验证量有直接先例。** [Robins 与 van der Vaart，§2](https://arxiv.org/pdf/math/0605473#page=8)用额外独立样本判断初估的误差。[Kim 与 Ramdas，§2、PDF 第 11 页](https://arxiv.org/pdf/2011.05068#page=11)把两批样本均值的内积用于估计真均值的平方长度，并在[第 15 页](https://arxiv.org/pdf/2011.05068#page=15)比较零假设下的方差。条件于初值 $p$，把其输入换成 $Z_I-p_I$ 即得 v13 的 $V$。若两个子批各有 $s$ 例，单样本协方差为 $\Sigma$，$\Delta=x_I-p_I$，则独立性直接给出
$$
 \mathbb E[V\mid p]=\|\Delta\|^2,\qquad
 \operatorname{Var}(V\mid p)=
 2\Delta^\top\Sigma\Delta/s+\operatorname{tr}(\Sigma^2)/s^2.
$$
因此 $D/N+d/N^2$ 的方差阶和中位数放大都不宜单列为新方法。$n=d^{5/8}$ 时，$d/n^2=d^{-1/4}$ 是验证可行的直接原因。

**拆分和高阶展开也有直接先例。** [Koltchinskii 与 Li，§§1–2](https://arxiv.org/pdf/2310.16129#page=5)在随机初值处展开目标函数，并以拆分数据估计高阶项。[Zhou、Li 与 Zhang，命题 2.1 及 §3](https://arxiv.org/pdf/2112.15591#page=6)发展高阶退化 U 统计量展开。既有工作支持这一估计思路。v13 的具体难点在于目标函数来自另一把尺上任意有界决策规则的期望。其阶数可随样本量增长，相应各阶常数必须能累加。

**建议强调的增量。** 在 [递推稿式 (3)](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/recursive-transfer.md)中，验证批决定缩放量，末批估计展开式，上一层误差仅乘 $C_*\mu bT$。它没有再乘 $A_P$ 或 $|H|/n$。变动分割、逐层收缩和跨层样本分配把这一点变成逐距离的指数权重。所查论文未见这一整条比较，尤其未见针对任意同差实现的同式结论。第 5 节的缺口频带例子比单独优化指数更能说明用途。第 7 节的真实尺表已显示，即使代入真实风险，右端仍可能达到整个对数，故不能把这个递推称为一般常数界。

## 4. 哪些通用定理可能消去一般对数

| 候选理论 | 核对结果 |
|---|---|
| [Hammami，定理 5.2、6.1、8.1](https://arxiv.org/pdf/2612.01712#page=6) | 该预印本明确区分检验距离和目标损失。在已知协方差的加性高斯均值模型中，对一般星形集合给出两种几何量的下界与覆盖上界。匹配结论涵盖已知子空间内的欧氏球。v13 的参数集是 Toeplitz 算子球的线性像，观测协方差本身未知。从一般界到 v13 尚需证明两种几何量一致，并处理协方差实验的转移。 |
| [Ozminkowski、Jiang 与 Neykov，定理 4.1 及注 4.2–4.3](https://arxiv.org/pdf/2610.10840#page=14) | 即使考虑无污染极限，风险度量仍是观测协方差本身的 Frobenius 距离。完整尺的滞后像空间维数为 $d$，在内部任一点附近包含充分小的 $d$ 维欧氏球，故该文所需各尺度局部对数打包数上确界至少为常数倍 $d$。$n=d^{5/8}$ 也达不到相应样本量门槛。 |
| [Juditsky 与 Nemirovski，§1 及命题 3.3](https://arxiv.org/pdf/1704.00835#page=2) | 允许不同的观测和恢复矩阵，约束也能包含谱范数球。其加性噪声模型下的线性估计保证仍带对数。只用高斯样本乘积的协方差上界可支持线性上界，无法让该文的高斯加性噪声下界自动成为原实验的下界。 |
| [Yang 与 Wu，定理 5.1](https://arxiv.org/pdf/2612.16060#page=10) | 另一类高斯协方差观测中，全部两两相对熵相等仍能出现风险次序反转。它提醒人们不能据相同的局部信息直接宣称风险相等。该例的参数是子空间，损失是平方弦距，未给出同差尺上的发散风险比。 |

在 $a=0$ 时，两把同差尺的观测协方差差值平方长度都有权 $(2-\mathbf1_{h=0})m_h$，全矩阵损失则有权 $(2-\mathbf1_{h=0})(d-h)$。这组不同权重是应用现有几何定理时要保留的条件。**本轮未找到直接消去一般对数的外部定理，也未找到证明真实同差风险比发散的外部例子。** 这一结论只针对公开先例和 v13 原论证，后续新推导应另行核验。

## 5. 检索范围与写作建议

本轮检索公开网页和 arXiv 全文，追到原始论文的具体命题。检索词覆盖 homometric arrays、difference coarray、fixed sparse ruler、Toeplitz covariance minimax、spectral packing、effective support、cross U-statistics、sample splitting、high-order functional expansion、two-metric local entropy、anisotropic Gaussian estimation、comparison of covariance experiments、linear recovery from indirect observations。原文页码以链接 PDF 为准。旧版的频率引理、矩阵球恒等式、次数下界沿用此前专项查新的范围。本次未逐篇复核这些旧引文，也未覆盖全部付费数据库、非英文论文和未公开手稿。

**建议优先补引** Cheng 与 Chen 的补充材料命题 S3.7、Kim 与 Ramdas 的双批内积以及 Robins 与 van der Vaart 的误差验证。把 v13 的主张限定为特定稀疏点数预算、宽频带重数表、全部实现的匹配四段风险和带验证的递推比较。未检出直接覆盖这些结论的公开结果，不足以保证首创。
