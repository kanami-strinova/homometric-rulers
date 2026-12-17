# 从协方差样本估计高斯平移规则，无须限制单点负载

2026 年 12 月 17 日。以下为 AI 的证明草案。基于 [似然核与全锥延拓](audit-kernel.md)，把样本拆为两组，第二组只保留少量指定方向的观测。证明没有假定各滞后在低负载点之间保留固定比例，也没有使用连续段或频带结构。

## 1. 结论

设 $V_1,\ldots,V_d$ 是任意一组实对称 $p$ 阶矩阵，满足 Frobenius 正交归一。写 $D(x)=\sum_h x_hV_h$，$\Sigma(x)=I_p+D(x)$。协方差实验读取 $n$ 个独立实高斯向量 $N(0,\Sigma(x))$，平移实验读取 $x+64g/\sqrt n$，$g\sim N(0,I_d)$。对相同的参数集和同一有界有限维欧氏目标，用平方误差定义极小极大风险 $\mathcal M,\mathcal G_{64}$。假设各真参数满足 $0\prec\Sigma(x)\preceq2I_p$。则有绝对常数 $C$ 使
$$
 \boxed{\qquad n\ge C\sqrt{d\log(4d)}
     \quad\Longrightarrow\quad \mathcal M\le\mathcal G_{64} .\qquad}    \tag{1}
$$
在 [kernel.md](kernel.md) 的完整尺模型，按 $h=0,\ldots,d-1$ 重新编号，用滞后指示阵除以 $\sqrt{(2-\mathbf1_{h=0})m_h}$ 作 $V_h$，目标取全矩阵 $I_d+E(x)$ 即可。$d=j^8,n=j^5$ 时，$n/\sqrt{d\log(4d)}\to\infty$，所有完整尺均适用，包括 $p\le j^6$ 的全部尺。此结论只证明一个方向。

## 2. 两个独立高斯设计同时读取主块和交叉块

取 $m=\lfloor n/4\rfloor$，将观测分成两组，各 $2m$ 个，多余样本不用。以下随机高斯矩阵只用于定义多项式系数，与实际数据无关。

令 $B=\sum_hV_h^2\succeq0$，$\operatorname{tr}B=d$。取 $H$ 为 $B$ 的特征值超过 $4096d/m$ 的谱子空间，$L=H^\perp$，$s=\dim H\le m/4096$。作已知实正交变换后用 $L,H$ 分块。也可在尺上直接取行费用 $\sum_{k\in S}1/m_{|i-k|}>8192d/m$ 的点为 $H$，因总费用 $2d-1$，有同一个维数界。下文令 $b=\max\{1,8192d/m\}$。写
$$
 D(z)=\begin{pmatrix}A(z)&C(z)\\ C(z)^\top&F(z)\end{pmatrix},
 \qquad
 \|A(z)\|_F^2+2\|C(z)\|_F^2+\|F(z)\|_F^2=\|z\|_2^2,
 \quad z\in\mathbb C^d .
$$
记 $A_h=(V_h)_{LL}$。谱分割时 $\sum_h A_h^2\preceq B_{LL}\preceq b I$。若取行费用分割，$B$ 元素非负，每行和至多该行费用，故 $B_{LL}$ 的算子范数也不超过 $b$。始终有
$$
 \|A(z)\|_F\le\|z\|_2,\qquad \left\|\sum_h A_h^2\right\|_{\rm op}\le b.   \tag{2}
$$

取独立标准复高斯矩阵 $G\in\mathbb C^{p\times m}$、$G'\in\mathbb C^{s\times m}$，各实部虚部方差 $1/2$。按行写 $G=(G_L^\top,G_H^\top)^\top$。第二组观测只保留 $H$ 坐标。我们要用的设计为
$$
 \mathcal L z=(D(z)G,\ F(z)G').
$$
在 (1) 的样本条件下，
$$
 \Pr\{\mathcal L^*\mathcal L\succeq(m/32)I_d\}\ge1/2 .                 \tag{3}
$$
其中 $D(z)G$ 的 $H$ 行在证明下界时完全不用。因此可能很大的 $C(z)^\top G_L$ 不会污染 $F(z)$ 的读取。两组的协方差模型稍后延拓为两个独立变化的正定矩阵。

### 2.1 低负载主块的加性误差界

设 $Z$ 为 $\dim L\times k$ 标准复高斯矩阵。对 $0<\delta\le1$，有
$$
 \Pr\left\{\exists z:\left|\frac1k\|A(z)Z\|_F^2-\|A(z)\|_F^2\right|>
               \delta\|z\|_2^2\right\}
 \le 2d\exp[-k\delta^2/(32b)].                                    \tag{4}
$$
这是相对于原始 $\|z\|$ 的加性误差。某些 $A_h$ 可以很小或为零。

为证 (4)，对单列 $g$ 令 $L_g z=A(z)g$，写 $L_g=\sum_i g_i T_i$，$T_i z=A(z)e_i$。置 $X=L_g^*L_g$，则
$$
 M=\mathbb EX=\sum_i T_i^*T_i\preceq I,\qquad
 \sum_i T_iT_i^*=\sum_hA_h^2\preceq bI .
$$
用确定性项补齐均值，$Y=X+I-M\succeq0$，$\mathbb E Y=I$。对整数 $q\ge2$，
$$
 \mathbb E Y^q\preceq 2^q q! b^{q-1}I.                              \tag{5}
$$
展开非交换乘积的 $2^q$ 个词。只含 $I-M$ 的词范数至多一。含 $r\ge1$ 个 $X$ 的词，对复高斯配对得到 $r!$ 个求和，每个求和的矩阵串中每个自由指标各出现在一个 $T_i^*$ 和一个 $T_i$ 上。自右向左施加这些算子，首次遇到自由指标时，把该指标留为一个正交张量槽。若首次遇到 $T_i$，列算子 $v\mapsto\sum_i T_i v\otimes e_i$ 范数至多一，若首次遇到 $T_i^*$，相应列算子范数至多 $\sqrt b$。第二次出现时通过置换现有槽位再施加对应伴随进行收缩。中间的 $I-M$ 在其他张量槽上张乘恒等，范数仍至多一。最右的随机位置必为无星，故每个求和范数至多 $b^{r-1}$，包括交叉配对。求和即得 (5)。

由 (5) 的幂级数估计，对 $0<t\le1/(4b)$，
$$
 \mathbb E e^{\pm t(Y-I)}\preceq\exp(8bt^2)I.
$$
这里可先对正指数用非负幂级数压住绝对矩，再对两种符号逐阶求期望。对 $k$ 个独立副本，逐列使用 Golden–Thompson 不等式及条件期望，得
$$
 \mathbb E\operatorname{tr}\exp\!\left(\pm t\sum_{i=1}^k(Y_i-I)\right)
 \le d e^{8kbt^2}.
$$
取 $t=\delta/(16b)$ 并对两侧取并集，即得 (4)。

### 2.2 消去交叉项，再控制低负载主块的泄露

以概率至少 $7/8$，同时有 $G_HG_H^*,G'G'^*\succeq(m/2)I_s$。具体地，对任一复单位向量 $v$，$\|v^*G_H\|^2$ 为 $m$ 个均值一的独立指数变量之和，偏离 $m$ 超过 $m/4$ 的概率至多 $2e^{-m/64}$。取 $1/4$ 网，大小至多 $9^{2s}$，自伴矩阵二次型的网格最大值乘二控制算子范数。故两矩阵总失败率至多 $4\cdot9^{2s}e^{-m/64}=o(1)$。$s=0$ 时此要求为空。

令 $Q$ 为 $G_H$ 的右零空间的正交基矩阵，有 $m-s$ 列。条件于 $G_H$，$G_LQ$ 仍为标准复高斯矩阵。取 $\delta=1/100$，对 $G_L Q$ 及 $G_L$ 分别用 (4)。由 $m-s\ge m/2$，$m/b\gtrsim\min\{m,m^2/d\}$，(1) 的常数可取足够大使两项总失败率小于 $1/4$。这两个事件无须独立。

在共同好事件上给定任意 $\|z\|=1$，简记 $A=A(z),C=C(z),F=F(z)$，设
$$
 u=m^{-1/2}\|A G_L+C G_H\|_F,\qquad v=m^{-1/2}\|F G'\|_F .
$$
右乘 $Q$ 消掉 $C G_H$，结合 (4) 得 $\|A\|_F^2\le2u^2+\delta$。未投影的 (4) 给 $\|A G_L\|_F^2/m\le\|A\|_F^2+\delta$。由 $G_H,G'$ 的最小奇异值界和三角不等式，
$$
 \|C\|_F^2\le4(u^2+\|A\|_F^2+\delta),\qquad \|F\|_F^2\le2v^2.
$$
于是
$$
 1\le26u^2+17\delta+2v^2,\qquad u^2+v^2\ge(1-17\delta)/26>1/32.
$$
保留 $D(z)G$ 的全部行只会增加范数，故 (3) 成立。整个过程没有针对个别滞后重新归一化。


## 3. 从两个设计到同一个统计量

第二组只观测 $H$ 坐标，因而两组散布矩阵独立，各自有 $2m$ 个样本。把两个协方差分别延拓为任意正定矩阵 $M_1,M_2$，大小为 $p,s$。真值对应
$$
 \boldsymbol\Sigma(x)=(I_p+D(x),\,I_s+F(x)).
$$
$s=0$ 时直接略去第二空间。用 $\mathcal S=\operatorname{Sym}_p(\mathbb R)\oplus\operatorname{Sym}_s(\mathbb R)$，内积为两个 Frobenius 内积之和。对 $W=(W_1,W_2)\in\mathcal S$，记 $\mathcal B W=(W_1G,W_2G')$，$\mathbf I=(I_p,I_s)$。这是作用在全对称矩阵直和空间的辅助随机线性映射。

设 $\mathcal H$ 是式 (3) 左侧的好事件，$\pi=\Pr(\mathcal H)\ge1/2$。在此事件上令 $R=(\mathcal L^*\mathcal L)^{-1}\mathcal L^*$，有 $\|R\|^2\le32/m$。给任意实标量多项式 $P$，以复全纯形式计算，定义
$$
 \widetilde P(M_1,M_2)=
  \pi^{-1}\mathbb E\big[\mathbf1_\mathcal H P(R\mathcal B((M_1,M_2)-\mathbf I))\big].     \tag{6}
$$
坏事件时被积项定义为零。系数可积，因为 $R$ 有界，而 $G,G'$ 有所有矩。共轭不变性使此多项式在实输入时取实值。对每个好设计，$R\mathcal B(\boldsymbol\Sigma(x)-\mathbf I)=x$，所以 (6) 在每个真值处还原原多项式。尤其，若下标 $q$ 表示 $q$ 阶导数除以 $q!$，
$$
 \widetilde P_q(\boldsymbol\Sigma(x))[W^{\otimes q}]
 =\pi^{-1}\mathbb E\left[\mathbf1_\mathcal H P_q(x)[(R\mathcal B W)^{\otimes q}]\right].  \tag{7}
$$
同一个延拓在所有真值处同时满足 (7)，这是让最终规则不依赖未知参数的关键。

### 3.1 核的系数及对偶范数

单位点的联合似然比记为 $\Lambda(W)$，对应两协方差 $\mathbf I+W$。当增量算子范数小于一时，由实高斯积分和辅助复高斯积分，
$$
 \begin{aligned}
 \langle\Lambda(W),\Lambda(V)\rangle
 &=\det(I_p-W_1 V_1)^{-m}\det(I_s-W_2 V_2)^{-m}\\
 &=\mathbb E\exp\langle\mathcal B W,\mathcal B V\rangle_F .
 \end{aligned}                                                       \tag{8}
$$
第二个等号利用每列标准复高斯 $g$ 满足 $\mathbb E e^{g^*A g}=\det(I-A)^{-1}$ 对 $\|A\|<1$ 成立，可先对 Hermitian 的 $A$ 积分再解析延拓。这里 $\mathcal B$ 的两块正好使用独立高斯矩阵，无须在相同列上人为删去部分行。若在第一组上直接把高负载子块当作独立观测，式 (8) 就失去依据。

记 $U_q$ 为 $\Lambda$ 在单位点的 $q$ 阶齐次系数算子，作用于 $\operatorname{Sym}^q(\mathcal S)$，取环境张量空间的范数。$K_q=U_q^*U_q$ 允许有零特征值。比较 (8) 中 $tW,uV$ 的系数，不同阶正交。对纯幂再极化，得到对每个实张量 $v\in\operatorname{Sym}^q(\mathcal S)$，
$$
 q!\langle v,K_q v\rangle=\mathbb E\|\mathcal B^{\otimes q}v\|^2 .                  \tag{9}
$$
直和空间上按总次数 $q$ 展开，右边自然包含两个组间的二项系数，不必额外乘或除组合数。

令 $b_q=\widetilde P_q(\boldsymbol\Sigma(x))$。将 (7) 收缩于 $v$，由 Cauchy–Schwarz 和 (9)，
$$
 |\langle b_q,v\rangle|^2
 \le \pi^{-1}(32/m)^q\|P_q(x)\|^2\, q!\langle v,K_qv\rangle .
$$
所以 $b_q\in\operatorname{ran}K_q$，并且以 Moore–Penrose 逆记，
$$
 \langle b_q,K_q^\dagger b_q\rangle
 \le 2(32/m)^q q!\|P_q(x)\|^2 .                                      \tag{10}
$$

### 3.2 白化与估计量的唯一性

记 $J W=(\Sigma_i^{1/2}W_i\Sigma_i^{1/2})_{i=1,2}$，其中 $\boldsymbol\Sigma(x)=(\Sigma_1,\Sigma_2)$。这是自伴算子，范数至多二。式 (8) 首行的每个行列式均可把 $J$ 从左变量移到右变量，由 $\det(I-AB)=\det(I-BA)$ 即得。逐阶比较，$J^{\otimes q}$ 与 $K_q$ 及其伪逆交换。于是真值白化后的系数 $b'_q=J^{\otimes q}b_q$ 仍在值域中，且
$$
 \langle b'_q,K_q^\dagger b'_q\rangle\le
 2(128/m)^q q!\|P_q(x)\|^2 .                                         \tag{11}
$$

在任意给定真值处，把两组数据分别白化，取统计量
$$
 \widetilde P(\boldsymbol\Sigma(x))+\sum_{q\ge1} U_q K_q^\dagger b'_q .
$$
这是有限和。在任意邻近协方差对的联合分布下，其期望由似然比内积等于 (6)，因为 $K_qK_q^\dagger b'_q=b'_q$。两边都是两个协方差矩阵的多项式，所以对所有正定协方差对成立，包括不满足任何相互关系的两组协方差。各阶正交和 (11) 给出真值处方差界。

上述统计量只依赖两组样本各自的散布矩阵，因为高斯似然比的各阶系数均如此。分别在任意真值和在单位点构造的两个统计量，都是同一个全锥多项式 (6) 的无偏估计。它们在两组散布矩阵上几乎处处相同。事实上，两者的差乘单位点下两组散布矩阵的联合分布是有限符号测度，因两组协方差都可在全正定锥内独立变化，其 Laplace 变换在零的邻域存在且恒为零，故测度为零。该唯一性不要求散布矩阵具有满秩密度。所有正定协方差下的样本律互相绝对连续，因此只须固定使用单位点规则。单位点构造只用 $x=0$，即使零不属于给定参数集，仍满足 (7) 至 (11)。

所以存在与未知真值无关的 $\widehat P$，对每个参数满足
$$
 \mathbb E\widehat P=P(x),\qquad
 \operatorname{Var}\widehat P\le
 2\sum_{q\ge1}q!(128/m)^q\|P_q(x)\|_{\rm HS}^2 .                       \tag{12}
$$
向量值情形按输出坐标求和。$\operatorname{Var}$ 表示到均值的平方距离期望。这个结论只针对在两组协方差上使用 (6) 的延拓，不主张全正定锥内任意高次多项式都能无偏估计。

## 4. 传递任意平移规则

令 $\sigma=64$，$u=n/\sigma^2$。给定平移试验的任意有界规则 $f$，设 $F_0(x)=\mathbb E f(x+\sigma g/\sqrt n)$。由高斯密度整延拓及实平移似然的 Hermite 正交分解，
$$
 \sum_{q\ge1}q!u^{-q}\|(F_0)_q(x)\|_{\rm HS}^2
 \le \operatorname{Var} f(x+\sigma g/\sqrt n).                         \tag{13}
$$
该归一化也可由实平移似然核 $\exp(u v^\top w)$ 直接读出。

取 $P$ 为 $F_0$ 在零点的 Taylor 多项式并令截断次数趋于无穷。因为 $\|x\|=\|D(x)\|_F\le\sqrt p$，由零点的 (13) 及 $\binom{q+k}q\le2^{q+k}$，截断后各阶导数除以阶乘满足
$$
 \|P_q(x)\|_{\rm HS}
 \le\|f\|_\infty\frac{(2u)^{q/2}}{\sqrt{q!}}
        \sum_{k\ge0}\frac{(\sqrt{2up})^k}{\sqrt{k!}}\qquad(q\ge1).
$$
对每个固定模型，$k$ 和有限，代入 (12) 后 $q$ 和的公比为 $256u/m\le256\cdot7/64^2<1$，其中 $n\ge4$ 时 $n/m\le7$。各阶导数及偏差在整个参数集上一致收敛。故可取 (12) 的一致极限。又 $2(128u/m)^q\le1$，由 (13)，极限方差上界不超过原平移规则的方差。极限偏差平方等于原平移规则的偏差平方。先对参数取上确界再取估计风险的上极限即可，不必证明估计量本身收敛。目标有界时，任意平移规则可投影到包含所有目标值的闭球而不增损失，故取下确界得到 (1)。

**边界。** 证明使用统计量的存在性，不提供高效算法，也没有声称两个数据分布间的随机化支配。对完整同差尺，由本稿得到每一把尺的 $\mathcal M_S\le\mathcal G_{64}$，其中右边只依赖共同重数表。仅此方向仍不足以推出两把尺的风险比有界，还需要对分母一端建立反向比较或其他相当的下界。

