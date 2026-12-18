# v14 文献核对与小样本问题的一个有限次数改进

2026 年 12 月 17 日。对照 [v14 主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md)、[矩阵集中](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md)、[正向延拓](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md)、[反向跨块](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/cross.md)、[上轮查新](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/novelty-comparison.md) 和 [v13 的有限次数比较](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v13/literature.md)。仅在本目录记录结果。下面的补充推导未经独立同行审阅。

**建议保留主定理，缩小对工具的创新性表述。** v14 允许任意估计规则，在样本量满足条件时，把一把尺的最优平方风险同一项仅由重数表决定的高斯均值估计风险比较。公开资料中未找到可以直接推出这个有限样本双向结论的定理。最应说明的工作是如何用同一个统计量服务所有真值，如何处理样本数远小于观测维数的跨块，以及如何让门槛依赖于低块的谱。实高斯矩阵的单独尾界、协方差似然的行列式核及其按次数的展开，均有直接来源。

**小样本方面。** 第 4 节将项目 v13 在 $a=0,r=1$ 同差条件下的有限次数比较常数从 36 降到 $10.7552$ 以下，并给出用同一重数表定义的高斯多项式风险作中介的版本。这不能判定任意估计器的最坏风险比。尤其在 $d=j^8,n=j^3,p\le j^7$，已有的 $p\le j^6$ 全样本结论仍不能直接套用。

## 1. 矩阵集中部分应怎样归属

### 1.1 实高斯线性矩阵的尾界有更强先例

[Bandeira、Kunisky、Nizić-Nikolac、Pesenti 与 Wang，命题 1.3、定理 1.5](https://arxiv.org/pdf/2610.01982#page=6)及[推论 2.4](https://arxiv.org/pdf/2610.01982#page=14)已经给出所需估计。令 $X=\sum_hg_hB_h$，$g_h$ 为独立标准实高斯，$B_h$ 为实对称 $p$ 阶矩阵。沿用 v14 的假设，
$$
 \sigma(X)^2=\Big\|\sum_h B_h^2\Big\|\le b,\qquad
 v(X)^2=\big\|(\operatorname{Tr}B_hB_k)_{hk}\big\|\le1 .
$$
后一式由向量化系数矩阵两侧的 Gram 矩阵有相同非零谱得到。该文命题 1.3 给 $\kappa(X)\le v(X)$。推论 2.4 用规范迹，故对普通迹及整数 $q\ge1$，
$$
 \mathbb E\operatorname{Tr}X^{2q}\le p[2\sqrt{b+q-1}]^{2q},\qquad
 \Pr\{\|X\|>2e\sqrt{b+q-1}\}\le p e^{-2q}.
$$
因此 [chaos.md 式 (2)](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 的右侧阈值可从 $C(\sqrt b+\log(4d))$ 降为 $C(\sqrt b+\sqrt{\log(4d)})$，这里 $p\le d$。取 $q=\lceil\log(4dn)\rceil$ 并分实、虚两部即可处理截断。这个改进单独作用于拒绝概率，还不能把主定理的 $\log^2(4d)$ 改成 $\log(4d)$。

### 1.2 为什么多列设计的结论还需论证

上述论文的[定理 2.1 与证明](https://arxiv.org/pdf/2610.01982#page=13)已有产生、湮灭算子与次数算子的估计。若直接以“次数乘单个槽的算子范数”控制 v14 的 $AA^*$ 校正项，可能付出 $qb$。下面给出两个具体的代入检查，避免仅从论文标题判断。

取 $\{B_h\}$ 为全体实对称 $p$ 阶矩阵的一组 Frobenius 正交归一基，$d=p(p+1)/2$，$b=(p+1)/2$，$T_i z=B(z)e_i$。对称投影 $U\mapsto(U+U^\top)/2$ 给
$$
 T_iT_j^*=\tfrac12(\delta_{ij}I+e_je_i^\top),\qquad
 [T_iT_j^*]_{\text{行 }j,\text{列 }i}
       =\tfrac12(I+\Omega\Omega^\top),\quad
 \Omega=\sum_i e_i\otimes e_i .
$$
因此单槽校正块的最大特征值确实为 $b$，与样本标签交换作张量积后仍为 $b$。在这个例子里直接逐槽求和不会给所需的 $b+q\sqrt b$。v14 使用两个不同槽乘积的偏迹上界，令样本标签只产生酉交换，才将这一项压低。例子只检验此种代入，具体的全对称模型也可以直接用普通高斯矩阵的奇异值界。

再看 [Bandeira、Lucca、Nizić-Nikolac 与 van Handel，式 (4)–(5)、定理 2.4–2.5](https://arxiv.org/pdf/2412.18468#page=5)。他们对独立两组随机量构成的二次矩阵混沌给出了系数张量的矩阵展开界。取相应的实解耦项
$$
 Y=\sum_{a=1}^m\sum_{i,j=1}^p g_{ai}g'_{aj}T_i^*T_j
$$
及系数 $A_{ai,a'j,h,k}=\mathbf1_{a=a'}(B_hB_k)_{ij}$。把两个随机指标放在行、两个矩阵指标放在列，得到原文的一种 $v$ 展开。对单位向量 $z_{hk}=\delta_{hk}/\sqrt d$，输出有 $m$ 份 $bI_p/\sqrt d$，故 $v(A)\ge\sqrt{mb}$。该例的 $\sigma(A)=\max(\sqrt{mb},b)$。两个随机指标放同侧时，平方范数来自 $m\sum_j T_j^*(\sum_i T_iT_i^*)T_j=mbI$。两个指标分居两侧时，一个展开是 $[T_i^*T_j]_{ij}$，范数为 $b$，另一个为其块转置，范数至多一，后者由 Cauchy 不等式和 $\sum_iT_i^*T_i=I$ 得到。重复标签的直和不改变这两个范数。故在 $m\ge b$ 时，定理 2.5 中乘对数的 $v$ 项不小于主参数。这里已是在考察解耦项，未将原始中心平方项直接当成独立混沌。

**定位。** 所查方法支持 v14 的出发点。上述简单套用没有导出 [chaos.md 式 (1)](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 的统一门槛。宜突出该式所需的共享张量位置的估计，保留参考文献，暂不宣称这个多列估计在所有表述下均为首次。

## 2. 协方差实验与高斯平移实验

| 公开结果与原文位置 | 条件与结论 | 对 v14 的作用 |
|---|---|---|
| [Butucea、Meister 与 Rohde，§2 式 (8)](https://arxiv.org/pdf/2410.05751#page=5)、[定理 1 式 (24)](https://arxiv.org/pdf/2410.05751#page=11)及[定理 2](https://arxiv.org/pdf/2410.05751#page=12) | 以 $K_N$ 个归一化矩阵逼近一个 $N$ 维向量的协方差，谱有上下界，$\sup_{N,k}N\|M_k\|_{\rm op}^2<\infty$，$K_N^{10}\log N/N\to0$。重新全局化的均值模型有随参数变化的协方差 $4\widetilde\Gamma_\theta^{-1}$。 | 是直接应引的通用 Le Cam 渐近等价结果。v14 只比较同一目标的平方风险，使用固定的白噪声且有明确有限样本顺序。两种命题不可互换。 |
| [Bresler 与 Harbuzova，定理 1.2–1.3](https://arxiv.org/pdf/2503.02802#page=10) | 稀疏秩一尖峰协方差模型与尖峰 Wigner 模型的平均情形归约。定理 1.3 对 $\gamma\ge3$ 及 $\gamma=1$ 的指定临界点给出双射等价，另讨论计算门槛。 | 直接研究协方差信号与加性矩阵信号的转移，值得补引。其先验、秩、参数对应与计算目标均受限，不能据此为一般 Toeplitz 算子球上的每个真值传递平方风险。 |
| [Brennan、Bresler 与 Huang，定理 2.6](https://arxiv.org/pdf/2103.14011#page=9)、[定理 3.2](https://arxiv.org/pdf/2103.14011#page=11)与[定理 4.2 的讨论](https://arxiv.org/pdf/2103.14011#page=14) | 对标准 Wishart 的二部图掩码与独立 Gaussian 矩阵元比较总变差。两边各 $k$ 点的完全二部图对应自由度门槛 $k^2$ 量级。 | [cross.md](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/cross.md) 的未知参数是跨块信号 $X$，且在完整样本上比较任意有界决策的风险。短边 $k\le n$，长边任意，允许指数小余项。标准分布的总变差门槛不能充当其必要条件。 |
| [Makur 与 Polyanskiy，定理 1](https://arxiv.org/pdf/1609.06877#page=7) | 同一输入空间的两个通道满足 less noisy 次序，等价于任意两份输入分布诱导的输出 $\chi^2$ 散度满足次序。 | 上轮查新第 3 节对此刻画的使用有依据。对所有先验混合验证不等式仍依赖本稿的逐点统计量构造。不能由一条极小极大风险不等式倒推出随机化支配。 |
| [Yang 与 Wu，定理 5.1](https://arxiv.org/pdf/2612.16060#page=10) | 随机效应子空间问题，两设计的全部两两 KL 散度相同，重复次数改变时平方弦距极小极大风险会反转。 | 说明比较单对参数的信息量有局限。这一反例的目标与模型均不同，不能用来声称同差尺风险比发散。 |

**小样本代入。** 将 $n$ 个样本堆为一个 $N=np$ 维向量。取 $a=0,r=1$，每个 $x=\pm e_h/4$ 均可行，由 $E(e_h)$ 的绝对行和至多二可知。堆叠后的 $d$ 条扰动方向两两正交，长度 $\sqrt n/4$。任意维数 $K_N<d/2$ 的线性空间都至少漏掉一个长度 $\sqrt{n/32}$ 的正交余量，对该方向取正负号可消去中心对下界的影响。因此若要一致逼近，至少要 $K_N\ge d/2$。在 $d=j^8,n=j^3,p\le j^7$，$N\le j^{10}$，于是 $K_N^{10}\log N/N\gtrsim j^{70}\log N$。即使把全部候选限制在谱良好的小邻域，仍过不了该条件。仅换基无法解决这个问题。

## 3. 似然核和有限阶构造的直接来源

1. [Jung、Schmutzhard、Hlawatsch 与 Hero，式 (11)–(13)](https://arxiv.org/pdf/1101.3838#page=2) 已在高斯协方差模型写出似然比的再生核和固定基点、规定均值时的最小方差公式。在单位基点代入 $C_1=I+W,C_2=I+V$，用 $C_1(C_1^{-1}+C_2^{-1}-I)C_2=I-WV$，独立 $n$ 次即得 $\det(I-WV)^{-n/2}$。该文式 (14) 以后的具体方差分析另加正交投影假设。固定基点核公式不能单独保证同一规则在所有基点处都达到所需方差。
2. [Bandeira、Banks、Kunisky、Moore 与 Wein，会议版命题 65，PDF 第 61–62 页](https://proceedings.mlr.press/v134/bandeira21a/bandeira21a.pdf#page=61)，对应 [arXiv 命题 A.6](https://arxiv.org/pdf/2008.12237#page=57)。在一般尖峰 Wishart 模型，$I+X\succ0$，该文给出低次似然投影平方范数的系数公式，以及 $\det(I-t^2XX')^{-N/2}$ 的形式幂级数。原始数据次数为 $2q$ 时，对协方差增量的次数为 $q$。同号半定情形还给出实高斯矩表示。两点先验与极化可提取交叉系数。文中的检测量不足以直接比较任意目标的均方误差。[v14 式 (8)–(10)](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) 还把偶数样本的核实现为复高斯线性设计的平均，并以好设计上的同一左逆定义联合延拓。
3. [Kunisky、Wein 与 Bandeira，定理 2.6、命题 2.8](https://arxiv.org/pdf/1907.11636#page=12) 给出了加性高斯模型的截断指数核及 Hermite 系数。这里用于平移端的各阶正交很标准。该文特别区分按样本多项式次数投影和按自变量截断幂级数，引用时应说明两者在此模型中的对应依据。
4. [Zhou、Li 与 Zhang，命题 2.1、式 (2.3)–(2.7)](https://arxiv.org/pdf/2112.15591#page=6)及[式 (3.7)–(3.9)](https://arxiv.org/pdf/2112.15591#page=10) 给出按不同样本构成的退化 U 统计量及精确方差。若均值函数次数至多 $m\le n$，第 $m$ 阶导数为常数，余项正好消失。这是下节估计量的直接依据。
5. [项目 v13 的文献核对 §1、§4](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v13/literature.md) 已从矩阵球分拆理论讨论 Wishart 可估性，也给出 $36\Lambda_{\rm w}$ 的有限次数比较。后续版本应把上面这些核的来源与项目先前结论分开。v14 在达到样本要求后允许任意估计器，正向证明无需把规则均值的次数限制为 $n$。

## 4. 一个可复核的补充结论

只在本节令 $a=0,r=1$。按 v14 记 $x_h=\sqrt{c_h}(t_h-t_h^0)$，$T(x)=I+E(x)$，全矩阵为估计目标。对同差尺 $A,B$，任一观测子阵都有 $T(x)_{SS}=I+D_S(x)$，其中 $D_S$ 为 Frobenius 等距。令 $\mathcal M_S^{[2m]}$ 为总次数不超过 $2m$ 的原始样本多项式规则的极小极大风险。令 $\mathcal E_S^{[m]}$ 允许任意可测规则，只要求其每个输出的期望在可行域上是 $x$ 的总次数不超过 $m$ 的多项式。定义
$$
 H=\frac{3\sqrt 3}{2},\qquad
 \alpha=(1+\sqrt{3\sqrt3})^{-1},\qquad
 \tau^2=8e .
$$
令 $\mathcal G_{\tau}^{[m]}$ 为观测 $x+\tau g/\sqrt n$ 且只用总次数不超过 $m$ 的多项式规则时的风险。该量完全由重数表决定。对 $0\le m\le n$，
$$
 \boxed{\quad
 \mathcal M_A^{[2m]}
 \le \mathcal G_{\tau}^{[m]}
 \le \alpha^{-2}\mathcal E_B^{[m]}
 \le \alpha^{-2}\mathcal M_B^{[2m+1]},
 \qquad \alpha^{-2}=10.7551665\ldots
 \quad} \tag{C}
$$

**第一步，高斯平移规则的方差。** 对矩阵值多项式 $P$，记 $P_q(x)=\nabla^q P(x)/q!$，范数为输入张量和输出的 Hilbert–Schmidt 范数。若 $f$ 是 $m$ 次平移规则，$P(x)=\mathbb E f(x+\tau g/\sqrt n)$，则
$$
 \operatorname{Var}_x f=\sum_{q=1}^m q!\left(\frac{\tau^2}{n}\right)^q\|P_q(x)\|^2. \tag{D}
$$
这是 Hermite 正交展开，$g$ 各坐标独立标准实高斯。反之每个 $P$ 都能如此实现，取 $f=\exp(-\tau^2\Delta/(2n))P$，$\Delta$ 是输入的 Laplace 算子，作用于多项式时级数有限。因而 $\mathcal G_{\tau}^{[m]}$ 等于在所有 $m$ 次以内的 $P$ 中，最小化 $\|P(x)-T(x)\|_F^2$ 加上 (D) 对可行 $x$ 的上确界。这个表达式不涉及两把尺的具体端点。

**第二步，由尺 A 估计均值多项式。** 对一列样本 $Y_i$，记
$$
 Q_{i,h}=\langle V_h^A,Y_iY_i^\top-I\rangle_F .
$$
则 $\mathbb E Q_i=x$，且 $\operatorname{Cov}Q_i\preceq 8I$。后者来自高斯二次型方差公式和 $T(x)\preceq2I$。写
$$
 \widehat P=P(0)+
 \sum_{q=1}^m\binom nq^{-1}\sum_{i_1<\cdots<i_q}
 P_q(0)[Q_{i_1},\ldots,Q_{i_q}].
$$
多线性和独立性给出 $\mathbb E\widehat P=P(x)$。把每个 $Q_i$ 展开为 $x+(Q_i-x)$，按实际保留的指标集合分组，得到同一公式中把 $0$ 换成 $x$、$Q_i$ 换成 $Q_i-x$ 的表示。不同指标集合正交，故
$$
 \operatorname{Var}_x\widehat P\le
 \sum_{q=1}^m \binom nq^{-1}8^q\|P_q(x)\|^2
 \le \sum_{q=1}^m q!(\tau^2/n)^q\|P_q(x)\|^2 .
$$
最后用 $n,n-1,\ldots,n-q+1$ 的几何平均至少为 $(n!)^{1/n}\ge n/e$。$\widehat P$ 的数据次数不超过 $2m$，故证明 (C) 第一式。

**第三步，由平移数据估计尺 B 上规则的均值。** 取符合 $\mathcal E_B^{[m]}$ 限制且风险有限的规则 $F$，改在
$$
 T'=(2-\alpha)I+\alpha E(x),\qquad
 T'_{BB}\succeq cI,\qquad c=2-2\alpha
$$
处取期望 $P(x)=\mathbb E_{T'}F$。由 $\|T'-I\|\le1$ 及 $c>0$，改动后仍在可行集。令 $F_{2q}$ 为 $F$ 在这个真值处样本白化后的第 $2q$ 阶正交 Hermite 分量。记 $(n/2)^{\uparrow q}=\prod_{i=0}^{q-1}(n/2+i)$。有
$$
 \|P_q(x)\|^2
 \le (\alpha/c)^{2q}\frac{(n/2)^{\uparrow q}}{q!}\|F_{2q}\|_{L^2}^2 . \tag{E}
$$

给出 (E) 的简证以明确归一化。白化后的单个协方差增量为 $W$，其似然第 $q$ 个齐次系数只在样本第 $2q$ 阶 Hermite 层。对每列的标准 Hermite 生成函数取期望，所得联合生成函数为 $\exp(\sum_i z_i^\top Wz_i/2)$，即可读出次数。该系数映射的 Gram 核是 $\det(I-tWV)^{-n/2}$ 的 $t^q$ 系数。把
$$
 \exp\left[\frac n2\sum_{\ell\ge1}\frac{t^\ell}{\ell}
                     \operatorname{Tr}((WV)^\ell)\right]
$$
按置换的循环分解展开，$t^q$ 项为
$$
 \frac1{q!}\sum_{\pi\in\mathfrak S_q}(n/2)^{\#\text{循环}(\pi)}
      \prod_{C\text{ 为 }\pi\text{ 的循环}}\operatorname{Tr}((WV)^{|C|}).
$$
每个迹乘积是 $W^{\otimes q}$ 与 $V^{\otimes q}$ 经 $2q$ 个行列指标置换后的内积，限制到对称张量空间范数至多一。权重总和等于 $(n/2)^{\uparrow q}/q!$，可由加入第 $q$ 个元素的新单点循环或插入原循环递推。再复合白化映射 $u\mapsto \alpha(T'_{BB})^{-1/2}D_B(u)(T'_{BB})^{-1/2}$，其范数至多 $\alpha/c$，得到 (E)。此处只需要固定真值下 $F$ 平方可积，似然在小邻域可在 $L^2$ 展开。若 $T'$ 恰在边界，可以先取内部参数推导最终的风险上界，再由平移多项式风险连续延伸，不需要将任意 $F$ 的风险延拓到集合外。

**第四步，保留阶乘常数。** 因首 $q$ 个递增正因子的几何平均不超过全部 $n$ 个因子的几何平均，
$$
 \frac{(n/2)^{\uparrow q}}{n^q}
 \le \left(\frac{(n/2)^{\uparrow n}}{n^n}\right)^{q/n}\le (H/e)^q .
$$
最后一式取对数，$n^{-1}\log((n/2)^{\uparrow n}/n^n)$ 是递增函数 $\log(1/2+t)$ 在 $[0,1]$ 上的等分左端点和，至多为积分 $\log(3\sqrt3/2)-1$。把 (E) 代入 (D)，每阶系数至多
$$
 \left(8H\,\frac{\alpha^2}{c^2}\right)^q
 =\left(3\sqrt3\,\frac{\alpha^2}{(1-\alpha)^2}\right)^q=1 .
$$
按阶正交求和，平移估计量方差不超过 $\operatorname{Var}_{T'}F$。输出改为 $I+(f-(2-\alpha)I)/\alpha$ 后，偏差平方与方差共同至多放大 $\alpha^{-2}$。这给出 (C) 第二式。最后一式由中心高斯偶数阶矩的配对公式及奇数阶矩为零得到。全程可用固定的 $\tau^2=8e$，取较小的 $\tau_n^2=8n/(n!)^{1/n}$ 也成立，第二步用几何平均原式即可。

**对未决检验点的用途。** 取 $n=m=j^3$，即有
$$
 \frac{\mathcal M_A}{\mathcal M_B}
 \le 10.756\,\frac{\mathcal E_B^{[j^3]}}{\mathcal M_B}.
$$
因此若风险比真的发散，较好的一把尺上，单单要求规则的期望是总次数不超过 $j^3$ 的多项式，就必须产生发散的代价。反向要得到无条件的常数结论，还需要控制这个代价，或证明相应的多项式逼近在 (D) 的加权导数范数下足够好。逐点函数值逼近无法直接保证这一点。这里的必要条件已见 v13，补充的是高斯多项式中介与常数的改进。

## 5. 其他可能的捷径与查新边界

[Cheng 与 Chen，定理 5.8、推论 5.9](https://arxiv.org/pdf/2606.11110#page=15) 以观测端的重数加权 Frobenius 距离控制稀疏采样下候选参数的可辨别性，用谱范数衡量估计损失。[Ozminkowski、Jiang 与 Neykov，定理 4.1](https://arxiv.org/pdf/2610.10840#page=14) 在有污染的协方差估计问题上使用观察矩阵本身的 Frobenius 风险，并要求样本数不小于各尺度局部对数打包数上确界的常数倍。这里模型内含 $d$ 维小球，固定充分大的打包常数时该量至少为 $c d$。[Hammami，定理 5.2、6.1](https://arxiv.org/pdf/2612.01712#page=6) 将检验与损失度量分开，模型是已知噪声协方差的加性均值观测，匹配结果有额外几何假设。这些定理都不足以直接控制上一段中的 $\mathcal E_B^{[j^3]}/\mathcal M_B$。

本轮查询公开网页、arXiv 全文及可读取的会议版，覆盖 Gaussian covariance experiment、Gaussian shift、less noisy、sample covariance、cross covariance、low-degree likelihood ratio、Wishart、Wigner、RKHS estimation、matrix chaos、Fock spaces、partial transpose、repeated block sketch 等词，并回到上述原文核对。未覆盖全部付费数据库、未公开手稿或所有非英语文献。未找到直接覆盖不能作为确认首创的证明。第 4 节没有提供任意估计器情形下的新常数，也没有解决 $p\le j^7$ 的整个窗口。
