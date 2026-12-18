# 信息预算与有限支撑的复核资料

[信息预算定理](../pending/information-curve.md) · [有限支撑加强](../pending/support.md)

下列三份材料整理自独立 Codex 进程，保留各自推导。一般化和补强仍待复核，未经过人工同行评审。

<a id="information"></a>

## 信息预算与最坏贝叶斯风险的查新意见

2026-12-18 · 针对 [f12dff6 中的命题 1 与式 (7)–(8)](https://github.com/kanami-strinova/homometric-rulers/blob/f12dff652d42f4e48e297cc2d8c3fc6e91021c5d/pending/information-curve.md) · 侧进程独立查新

**判断**　值得继续审查。最强的候选贡献是，对每个完整尺，同一个局部高斯平移极小极大风险同时控制两种预算下的风险曲线，允许分子采用增量信息、分母采用全部信息。未发现所核对的公开论文直接给出该结论。量词很重要，两端分别对先验取上确界，不能推出给定同一个先验的实验等价。$n^2$ 是目前证明够得到的预算上限，未证明是相变点。

### 原文对照

| 已核的先例 | 对本稿的影响 |
|---|---|
| [Komaki，Bayesian Predictive Densities Based on Latent Information Priors，定理 2](https://arxiv.org/pdf/1009.5072#page=8) | 已把给定旧数据、未来数据与参数的条件互信息对先验最大化，联系到极小极大 KL 预测密度。本稿对此互信息设上限，最大化另一项平方估计风险，使用全部数据作决策。 |
| [Dytso、Bustin、Poor、Shamai，On the Structure of the Least Favorable Prior Distributions，定理 2、式 (19)](https://www.princeton.edu/~adytso/papers/LFDforMMSE.pdf#page=2) | 已有 MMSE 对先验的凹性及受支持约束的最坏先验理论。仅引入先验上确界、对称化都不宜独立声称为新。信息预算可行集也未必凸。稿中对称化用于没有互信息限制的辅助平移先验，逻辑成立。 |
| [Guo、Shamai、Verdú，I-MMSE，定理 2](https://arxiv.org/pdf/cs/0412108#page=3) | 对加性高斯观测，条件于先导后的先验也可应用 I-MMSE。积分并用 MMSE 随精度单调下降，可得 $\mathrm{mmse}(X\mid S,\sqrt t X+g)\le2 I(X;\sqrt t X+g\mid S)/t$。协方差参数不在高斯均值中，尚需额外证明。 |
| [Xu、Raginsky，Minimum Excess Risk in Bayesian Learning，定理 4 与式 (37)](https://arxiv.org/pdf/2012.14868#page=11) | 有界预测响应的二次损失超额风险受条件互信息控制。样本二次型无界，因此不能径直套用为本稿式 (2)。[Fast Rate Information-theoretic Bounds on Generalization Errors，假设 1 与定理 4](https://arxiv.org/pdf/2303.14658#page=7) 已有指数矩换测度取信息快率的方法，式 (2) 更适合作为本模型的配套引理。 |
| [Barletta、Dytso，Fisher Information and Support Complexity of Gaussian Mixtures](https://arxiv.org/pdf/2610.21726) | 对有界高斯均值的最不利先验分析支持点数与球壳数，并给 MMSE 和互信息上界。稿件不宜将最坏先验的复杂度问题称作首次提出。本稿对任何达到固定风险比例的先验给出新增信息下界，维数、样本量和尺大小可同时变化。 |

### 可强化式 (7) 的短推论

以下是查新时另行推导的建议，没有经过专项查新或外部复核。设 $J\ge\log 2$，把总信息上限进一步收紧为 $\log|\operatorname{supp}\pi|\le J$，则式 (7) 下界仍成立。沿用原稿保留的 $m\ge d/16$ 个实循环正交投影 $P_i$ 和白化矩阵 $A_i$。令 $k=\min(m,\lfloor J/\log2\rfloor)$，把投影分作 $k$ 个大小相差至多一的块。对每个块 $B$ 预先固定符号，使
$$
 \big\|\sum_{i\in B} s_i A_i\big\|_F^2\le\sum_{i\in B}\|A_i\|_F^2
 \lesssim (d/k)(p/d)^2.
$$
存在性来自独立符号的平均。写 $Q_B=\sum_{i\in B}s_i P_i$，取每块一个独立均匀符号 $\varepsilon_B$，以 $T=T_0+\lambda\sum_B\varepsilon_B Q_B$ 作先验，$\lambda^2=c\min(r^2,W k/(nd))$。块正交且总扰动算子范数至多 $\lambda$，原稿正定性下界不变。翻转一块的 KL 至多常数乘 $n\lambda^2(d/k)(p/d)^2$，可令其小于 $1/8$。即使已知其他块，每块判错率仍至少 $1/4$。因 $\|Q_B\|_F^2\gtrsim d/k$，总风险至少常数乘 $d\lambda^2$，而支持数为 $2^k$。这也解释了为何下限需 $J\ge\log2$，更小时只能取一点。

因此对覆盖均匀的尺，若只要求达到某个足够小的固定正比例极小极大风险，所需最小支持数的对数为
$$
 \Theta\big(\max(1,\min(d,n p^2 r^2/d))\big).
$$
下界用 (8) 和一点先验风险为零。上界取 $k$ 为该量级且不超过 $m$。在检验点上须指数多于 $\exp(O(j^5))$ 个原子，且 $\exp(O(j^8))$ 个足够。这个有限码本解释不依赖 v15 的矩阵球引理。

### 评价边界

式 (8) 直接来自式 (7) 和均匀覆盖，不能作为另一个独立的主要突破。写作时宜强调预算曲线的双向比较、两种预算的区别及完整尺上有限码本的必要与充分数量级。最有力的审稿异议会是命题 1 对矩阵球替换的依赖，必须交代前提与可核证明。若只写式 (7)–(8)，建议定位为短文或合并前文。尚无依据声称消除了完整球的一般对数缺口。

检索覆盖公开网页、arXiv 标题摘要及全文，检索组合包括 “least favorable prior / maximum MMSE / mutual information constraint”，“conditional mutual information / Bayes risk / minimum excess risk”，“prior support complexity / Gaussian mixtures”，“fast rate / central condition / posterior sampling”，“local minimax / Gaussian shift / information budget”。未系统覆盖 MathSciNet、zbMATH、付费会议全文和非英语文献，不构成首创证明。

<a id="toeplitz"></a>

## 信息预算与同差采样的文献比较

2026 年 12 月 18 日。针对主分支提交 f12dff6 的定向文献核查。以下为 Codex 独立分析，尚无人类同行评审。

**判断。** 在已核原文中，没有找到同时给出命题 1 的两个信息约束、对先验分别取上确界、共同的局部高斯平移基准以及不依赖维数的比较常数的定理。最值得写的是这一精确组合。式 (7)–(8) 和控制最坏先验规模的推论适合作为另一个可独立阅读的结果。首创性仍有不确定性。

### 最近的同域先例

| 已有工作与可复核位置 | 对稿件的影响 |
|---|---|
| Eldar、Li、Musco、Musco，[定义 4.1、定理 4.3–4.5](https://arxiv.org/pdf/1905.05643#page=14) | 已有按距离重数的倒数求和、逐滞后估计和一般稀疏尺样本量下界。主要目标是高概率相对谱范数误差。不能把按重数加权或采用稀疏尺当作新点。 |
| Sarangi 等，[定义 II.3](https://arxiv.org/pdf/2301.01734#page=3)及[定义 III.1](https://arxiv.org/pdf/2301.01734#page=5) | 已有共阵权函数、冗余平均和冗余系数，服务于超分辨分析。 |
| Xu、Yang，[定理 11 及其后讨论](https://arxiv.org/pdf/2412.12678#page=9)，Xu、Zheng、Yang，[定理 4–5](https://arxiv.org/pdf/2512.22527#page=5) | 量化精度、稀疏观测与误差权衡。后一文定理 5 允许量化步长为零，其覆盖系数进入谱范数误差上界。量化的比特预算与本文先验和真实数据的互信息约束不同。 |
| Cheng、Chen，[定理 5.8 及推论 5.9–5.11](https://arxiv.org/pdf/2606.11110#page=15) | 最接近的下界。已在已知尺度、单位阵邻域使用按距离重数加权的观测 Frobenius 距离、局部 KL 和谱打包。由全精度数据推下界，其论证也涉及未量化观测。目标是算子范数，平衡谱打包的条件也不同于本稿逐距离重数下界。这里不宜以「首个单位阵邻域的稀疏尺极小极大定理」宣传。 |
| Averkov、Langfeld，[命题 1.1](https://arxiv.org/pdf/1412.7676#page=3) | 直和与反射制造同差对有先例。此文并未给出本稿的低位尺对和风险结论。可主张的价值是同时实现指定预算、完整性、逐距离覆盖下界及先验复杂度。 |

### 高斯平移比较的边界

[Golubev、Nussbaum、Zhou 定理 1.1–1.2](https://arxiv.org/pdf/0903.1314#page=3) 对长时间序列、正谱和光滑性给出 Le Cam 渐近等价，白噪声端的漂移涉及对数谱。后续 [Butucea、Meister、Rohde 定理 3](https://arxiv.org/pdf/2410.05751#page=17) 覆盖光滑局部平稳过程。上述结论不能直接用于任意完整尺、有限维算子球及任意维数相对样本量的增长。

[Ouimet 定理 6](https://arxiv.org/pdf/2104.04882#page=10) 的 Wishart 到对称矩阵正态近似要求自由度超过矩阵阶数减一，给出的全变差上界尺度为矩阵阶数的 $3/2$ 次方除以自由度的平方根。近似噪声协方差还依赖未知矩阵。命题 1 比较受约束风险的上确界，不足以声称两个统计实验等价，也没有证明 $n^2$ 是锐利分界。

### 建议补充一条可检验推论

以下是从本稿式 (7) 的证明推得的补强思路，不是文献结论。令 $s=\min\{J,d,np^2r^2/d\}$。保留文中 $m\ge d/16$ 个正交循环投影。取 $K=\lceil s/32\rceil$，必有 $1\le K\le m$。把这些投影尽量均匀分成 $K$ 组。每组 $g$ 内先选择固定符号 $\delta_i$，使

$$
\Big\|\sum_{i\in g}\delta_i A_i\Big\|_F^2
\le\sum_{i\in g}\|A_i\|_F^2
\lesssim (d/K)p^2/d^2 .
$$

独立均匀取符号的期望正好等于中间量，故存在这样的固定符号。第二层只给每组一个独立公平符号。沿用原 $\lambda^2=c_0 d^2s/(np^2 d)$，合法性不变。到中心的平均 KL 上界为 $C c_0 s$，翻转一组的 KL 至多 $C c_0s/K$。取小 $c_0$ 即满足总信息预算与逐组检验要求。各组有符号和在完整损失下仍正交，平方范数为组内各投影秩之和。按组判错相加仍得 $\gtrsim d\lambda^2$。因此式 (7) 下界可由仅 $2^K$ 个支撑点见证。

对满足逐滞后平衡的表，结合 (8) 和 $I(X;Y\mid S)\le\log|\operatorname{supp}\pi|$，取 $J=d$ 后得到一个清楚的有限先验结论。要达到某个充分小的固定比例完整风险，所需最小对数支撑数为 $\Theta(\max\{1,\min(d,np^2r^2/d)\})$。下限中的 1 来自单点先验风险为零。该推导没有证明任意指定比例（例如恰好一半）的支撑上界。

### 审稿风险与检索边界

命题 1 最可能贡献论文的技术主线，但审稿必须能核查 v15 的两条替换引理及其分拆论证。独立短文更适合从式 (7)–(8) 和上述最小支撑数出发，说明必要性和可达性。式 (7)–(8) 单独的方法与经典超立方检验、信息下界接近，作为独立论文的新增幅度有风险。不能据此声称真实风险比发散或一般对数项已经消除。

检索覆盖英文组合词 Toeplitz covariance estimation、sparse ruler、Frobenius minimax、lag multiplicity、coverage coefficient、homometric、coarray redundancy、Gaussian shift、Le Cam distance、Wishart normal approximation，沿原文与后续扩展反查。核对公开论文或预印本版本，未穷尽付费数据库、未公开稿和其他学科对同一问题的不同命名。上述补强未另做专项查新。

<a id="referee"></a>

## 信息预算曲线的独立审查与一般化

2026-12-18。审查对象为 [GitHub 提交 f12dff6 的研究稿](https://github.com/kanami-strinova/homometric-rulers/blob/f12dff652d42f4e48e297cc2d8c3fc6e91021c5d/pending/information-curve.md)。以下是独立 Codex 审读与数学推导，未做外部文献查新、人工同行评议或形式化验证。

### 一、审稿判断

未找到推翻 (1)–(8) 的实质问题。命题 1 以 [v15 的两条矩阵球引理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/matrix-ball.md) 为前提。这轮检查了调用方向、参数范围、形状截断证明的主要接口，没有逐行认证 Schur 核分解、组合支撑和全纯导数估计。正式论文必须给出这些引理的可审查证明或可靠出处。这个依赖和文献重复度都会影响投稿价值。

* (2) 的换测度没有偷用未知值。复制后原始联合律满足 $E\langle X'-X,\widetilde X-X\rangle=E\|X\|^2-E\|E[X\mid S,Y]\|^2$。参考律保留给定 $X,S$ 的两个边缘，信息差正是 $I(X';Y\mid X,S)=I(X;Y\mid S)-I(X';X\mid S)$。$n\ge8$ 时每批至少 $n/15$ 份。
* (3)–(4) 删除低容量坐标的损失由首列总能量控制，无须按维数相加。对保留坐标验证惩罚 $w_*/n$ 和指数余项均能被 $G_J$ 吸收。建议明确中间样本数 $N=n-2\lfloor n/8\rfloor-\lfloor n/4\rfloor$ 属于 $[n/4,n]$，先实际衰减协方差，再调用正向引理。可以共用中间批，留出批需独立。
* (5)–(6) 中的独立化合法。每组从同一对称近最坏先验取边缘，逐次半径各自有界，总预算只需期望有界。平均 KL 对固定中心展开，独立居中使交叉项消失。真实端揭示其他组并补回独立噪声后，逆向引理白化输入的 Frobenius 平方至多 $J/n$。原相关平移先验上的各边缘估计可拼接为可行规则，所以边缘风险相加至少为联合风险。此处交换比较方向会破坏论证。该构造无须声称两种实验对每个相同先验可比。
* (7)–(8) 直接改造 v14 的循环投影和 v19 的先导误差，不依赖 v15。$d=2$ 以 $I_2$ 单独处理即可，$d=3$ 时两个远角仍是新位置。第 5 节给出的非全等同差尺本身风险同阶。反例针对所有尺都能找到低信息近最坏先验的假说，未排除只对可能出现大比值的布局作这种选择。注意 $\Omega(j^8)$ 是下界，在该例由构造可以用 $O(j^8)$ 达到某个固定比例，未推出任意比例近最坏都只需这么多。
* (1) 的增量是同样的 $n$、任意重数表、同一个局部高斯风险和总信息约束下的下界。v19 原稿的分母没有信息限制，不能从该结论直接推出本命题。$J=n^2$ 只是证明适用上界，不能作为已证明的临界点。若只发表本项目现有推论，建议并入相关主稿。下述一般模型提供了更有潜力的主定理候选，仍以 v15 为前提，需独立核验与查新。

### 二、必须超过的简单基准

对任意给定参数后独立同分布的实验，令 $k=\lfloor n/8\rfloor\ge1$。若允许右侧样本数减少 $k$ 份，$J\ge1$ 时已有
$$
 F^{\rm inc}_n(J)\lesssim F^{\rm all}_{n-k}(J).
$$
给定 $S=s$ 后记后验在其余 $n-k$ 份上的总互信息为 $I_s$，贝叶斯风险为 $B_s$。由条件独立和信息链式法则，相同大小的新批次的平均新增信息随先前样本数非增，故 $E I_s\le\lceil(n-k)/k\rceil J$。把该后验以概率 $\lambda_s=\min(1,(1-\log 2)J/I_s)$ 保留，否则取固定单点，零分母视为保留。总互信息至多 $\log 2+\lambda_s I_s\le J$，风险由先验凹性至少 $\lambda_s B_s$。平均并用 $E(1/\lambda_s)\lesssim1$ 即得。这个基准没有给出相同样本量或共同高斯基准。

### 三、主定理可推广到一般凸体与任意线性平方损失

设 $K$ 是有限维实欧氏空间的紧、关于原点对称的凸体，在其张成空间内考虑。实对称矩阵映射 $D$ 线性且 $\|D(x)\|_F=\|x\|$，$\sup_{x\in K}\|D(x)\|_{\rm op}\le1$。给定 $x$，真实样本协方差为 $I+D(x)$，限制于正定情形，目标为任意有限维 Hilbert 空间中的 $Lx$，$L$ 线性，损失为平方范数。定义 $F^{\rm all},F^{\rm inc}$ 同原稿。令 $G_J$ 是 $K_J=K\cap \sqrt{J/n}\,B_2$ 上 $x+g/\sqrt n$ 的相同目标极小极大风险。则依赖 v15 矩阵球引理，有
$$
 G_J\lesssim F^{\rm all}(J)\le F^{\rm inc}(J)\lesssim G_J,
 \qquad n\ge8,\quad 0<J\le n^2 .
$$
常数不依赖 $K,L,D$ 及维数。特别是当两个嵌入保持相同 Frobenius 二次型时，同一预算内的两种风险上确界可比。不限 Toeplitz、对角权重或稀疏尺。

**下界。** 在 $K_J$ 上取有限平移先验，其贝叶斯风险至少 $G_J/2$，缩放为 $\alpha x$，其中 $\alpha$ 为固定小常数。缩放后真实参数合法，总信息由对单位阵的平均 KL 控制，至多 $Cn\alpha^2E\|x\|^2\le J$。v15 式 (2) 对 $D(x)$ 的两项半径条件成立，故真实风险至少为常数倍 $\alpha^2G_J$。

**小预算。** 设 $b_u=\sup_{x\in K_u}\|Lx\|$，$u=\min(J,1)$。两点 $\pm x/4$ 给出 $G_J\gtrsim b_u^2$。若 $b_u=0$，目标恒零。原稿 (2) 仍然成立，用 $D^*$ 投影经验二阶矩即可。后验均值 $q_*$ 在 $K$，给定 $x$ 由凸性与对称性，
$$
 \|L(x-q_*)\|\le b_u\max(2,\sqrt{n/u}\,\|x-q_*\|).
$$
所以 $F^{\rm inc}\lesssim (1+J/u)b_u^2$，对 $J\le1$ 已足够。若 $8\le n<n_0$ 为 v15 门槛下的有界样本量，$J/u\le n_0^2$，上界同样成立。此时不用 v15 下界，直接把达到 $b_u$ 的点取成正负两点再乘小常数，两点真实 KL 为 $O(u)$，总信息可控，风险至少 $cb_u^2$，而 $G_J\le (J/u)b_u^2$。因此只需考虑 $n\ge n_0,J>1$。

**候选。** 令 $b=b_1$。原稿网格舍入和缩放的全部论证保留，把统一阈值上限 $4pr^2$ 换成 $4\max_K\|x\|^2$。由于 $v=\kappa(x-q)/\sigma\in K_J$，$\|Lv\|\le \sqrt J b$，平移规则可投影到该半径球。v15 正向引理余项至多 $Ce^{-cn}J b^2\lesssim G_J$。乘 $\sigma/\kappa$ 后加 $Lq$，得到有限个候选 $f_i$，条件 $\|x-q\|^2\le2^iJ/n$ 下的平方风险至多 $C2^i G_J$。必要时将输出投到 $LK$。

**一般目标下的验证。** 直接用 $L^*$ 作为验证系数会引入不受控的算子范数。对任一单位目标方向 $v$，凸体极性给出
$$
 L^*v=u+z,\qquad \|u\|\le \sqrt n\,b,\qquad \sup_{x\in K}|\langle z,x\rangle|\le b.
$$
事实上 $L^*v\in b(K\cap n^{-1/2}B_2)^\circ=b\,{\rm conv}(K^\circ\cup\sqrt n B_2)$。可取 $z$ 为 $L^*v$ 到 $bK^\circ$ 的欧氏投影，得到连续奇函数。取 $v=(f_i-f_j)/\|f_i-f_j\|$，同值时取零。最后独立验证批给出 $\bar x$，定义
$$
 \xi_{ij}=\langle u,\bar x\rangle-\langle v,Lx\rangle,\quad
 D_{ij}=\|f_i\|^2-\|f_j\|^2-2\|f_i-f_j\|\langle u,\bar x\rangle+P_i-P_j,
 \qquad P_i=2^i b^2 .
$$
给定参数和候选，偏差至多 $b$，中心四阶矩至多 $C\|u\|^4/n^2\lesssim b^4$。于是
$$
 Z_0=\max_{i,j}\left(8\xi_{ij}^2-(P_i+P_j)/2\right)_+,\qquad
 E Z_0\lesssim b^2\sum_{i,j\ge0}(2^i+2^j)^{-1}\lesssim b^2.
$$
令 $\rho_i=\|f_i-Lx\|^2$。由于 $2\|f_i-f_j\||\xi_{ij}|\le(\rho_i+\rho_j)/4+8\xi_{ij}^2$，
$$
 3\rho_i/4-5\rho_j/4+P_i/2-3P_j/2-Z_0
 \le D_{ij}
 \le5\rho_i/4-3\rho_j/4+3P_i/2-P_j/2+Z_0 .
$$
选择 $\hat i$ 使 $\max_j D_{\hat i j}$ 最小。对任一候选 $i$，$D_{\hat i i}\le\max_jD_{ij}$，故
$3\rho_{\hat i}/4\le 5\rho_i/2+3P_i+2Z_0$。分析时取满足半径限制的第一个 $i$，其 $E2^i\lesssim1$，故风险至多 $CG_J$。

该上界同样适用于原稿的非单位中心，因只用到了实际协方差范数上界、先导与加噪后的合法性。下界则是单位中心或具有正的统一谱下界的情形。非单位中心的 $\beta$ 损失仍应采用原稿的余数组论证。

### 四、原命题的小幅加强

原稿记号下，令 $U(t)=\max_h w_h\min(t/n,c_hr^2)$。所有 $n\ge8$、$J>0$ 都有
$$
 cU(\min(J,1)/\beta)\le F^{\rm all}(J)
 \le F^{\rm inc}(J)\le C U(J).
$$
上界按 $c_hr^2<J/n$ 删权，保留坐标均用先导估计；下界在 $T_*$ 上对单个最优滞后作正负扰动，幅度为 $c\min(\sqrt{\min(J,1)/(n\beta)},r\sqrt{c_h})$。由白化界 (6) 和小幅度选择，总信息可控，两点 KL 小于 $1/8$。对 $J\le1$ 有 $G_J\asymp U(J)$，由 (3) 和在 $K_J$ 上按同样划分的零估计即得。有限范围 $8\le n<n_0$ 也只需以 $U(J)\le\max(1,J)U(\min(J,1))$ 吸收固定常数。

命题 1 下界的平移域还可放宽至 $\|E(x)\|\le r\sqrt H$，仍保留 $\|x\|^2\le J/n$，$H$ 与 $\beta$ 按真实半径计算。每组的谱界变成 $2r\sqrt H$，经 $\theta$ 缩放后总扰动仍至多 $4\alpha r$。归一白化映射的算子范数至多 $C H r=O(1)$，其余步骤均不变。该增强并未改变完整球的对数缺口。

以上两项拓展是本次审读中的独立推导，未经其他读者复核或专项查新。
