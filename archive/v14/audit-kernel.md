# 截断似然核的独立审查与反向转移

2026 年 12 月 17 日。审查稿 [kernel.md](kernel.md) 的 SHA-256 前缀为 `1EF35F0FC4DB5554`。以下保留该稿的实高斯模型、中心 $I_d$、$0<r\le1$ 和 $V_h,D(x),E(x),\ell,\mathcal G_\sigma$ 记号。系数张量按有序输入槽的平方和取范数。为避免方向混淆，平移实验的观测为 $x+\sigma g/\sqrt n$，协方差实验的观测为 $n$ 个协方差 $\Sigma=I_p+D(x)$ 的独立实高斯向量。以下是 AI 的数学核查及新推导，未经人类审稿和形式化验证。

**判断及新结论。** 原稿的正向比较 $\mathcal G_\sigma\lesssim_\sigma \mathcal M_S$ 成立，样本门槛可以从 $\ell\log^2(4d)$ 改为 $\ell\log(4d)$。更重要的是，可将随机设计核用于反向估计，并通过同一个全正定锥多项式延拓消除未知真值基点的依赖。具体地，对固定 $\sigma=64$ 有
$$
 \boxed{\quad n\ge C\ell\log(4d)\quad\Longrightarrow\quad
          \mathcal M_S\le 2\mathcal G_{64},\qquad
          \mathcal G_{64}\le C'\mathcal M_S.\quad}                    \tag{A}
$$
所以两把完整同差尺只要各自满足这个门槛，真实极小极大风险就常数可比。这里不要求 $p=O(n)$。一般情况下 $\ell$ 可能大于 $n$，故 (A) 未解决整个稀疏预算内的最坏比值。

## 1. 反向比较的随机设计

本节取 $m=\lfloor n/2\rfloor$，只用 $2m$ 个实样本，余下一个可忽略。令 $G$ 为 $p\times m$ 的标准复高斯矩阵，各部方差 $1/2$，定义
$$
 L_G z=D(z)G,\qquad
 \mathcal H=\{G:L_G^*L_G\succeq(m/2)I_d\},\qquad \pi=\Pr(\mathcal H).
$$
门槛 $m\ge C_0\ell\log(4d)$ 下有 $\pi\ge1/2$。证明如下。单列 $g$ 诱导 $L_g=\sum_i g_i A_i$，其中 $A_i z=D(z)e_i$。由归一化，
$$
 \sum_i A_i^*A_i=I_d,\qquad \sum_i A_iA_i^*=\sum_h V_h^2\preceq\ell I_p .
$$
令 $X=L_g^*L_g$，由复高斯配对 $\mathbb EX=I_d$，
$\mathbb EX^2=I_d+\sum_i A_i^*(\sum_j A_jA_j^*)A_i\preceq2\ell I_d$。由 $e^{-tX}\preceq I-tX+t^2X^2/2$ 得 $\mathbb E e^{-tX}\preceq e^{-t+t^2\ell}I_d$。对 $m$ 个独立列逐个用 Golden–Thompson 不等式再条件期望，可得
$$
 \Pr\left(\lambda_{\min}\left(\sum_{a=1}^m X_a\right)<m/2\right)
 \le d\exp\{m(-t/2+t^2\ell)\}\le d e^{-m/(16\ell)}
$$
其中 $t=1/(4\ell)$。故 $\mathcal H$ 上存在复线性左逆 $R_G=(L_G^*L_G)^{-1}L_G^*$，范数至多 $\sqrt{2/m}$。

## 2. 反向比较的核心是全锥延拓

设 $P$ 为 $d$ 个实变量的任意有限次标量多项式，计算时延拓为复全纯多项式。对整个实对称矩阵空间定义
$$
 \widetilde P(M)=\mathbb E\left[P\big(R_G((M-I_p)G)\big)\mid\mathcal H\right].       \tag{B}
$$
各阶系数有界可积，因为 $\|R_G\|\le\sqrt{2/m}$ 且高斯有所有矩。对实 $M$ 值为实数，由 $G\mapsto\bar G$ 的对称性可知。最关键的是，在任意真参数 $\Sigma=I_p+D(x)$ 下，逐个好 $G$ 都有 $R_G((\Sigma-I_p)G)=x$。所以 $\widetilde P(\Sigma)=P(x)$，并且对任何实对称方向 $W$，
$$
 \widetilde P_j(\Sigma)[W^{\otimes j}]
 =\pi^{-1}\mathbb E\left[\mathbf1_{\mathcal H}
       P_j(x)[(R_G(WG))^{\otimes j}]\right] .                         \tag{C}
$$
下标 $j$ 表示 $j$ 阶导数除以 $j!$。在 (B) 中先固定同一个延拓，再对各基点求导，因而不会产生各基点对应不同目标多项式的问题。

### 2.1 全锥似然张量的对偶范数

写 $\mathcal S$ 为实对称 $p$ 阶矩阵空间。令 $U_j$ 为单位协方差处 $2m$ 个实样本似然比的第 $j$ 阶齐次张量映射，$K_j=U_j^*U_j$ 作用于 $\operatorname{Sym}^j(\mathcal S)$。$K_j$ 可奇异。原稿式 (3) 对整体协方差方向也成立，逐阶比较给
$$
 \langle W^{\otimes j},K_j V^{\otimes j}\rangle
 =\frac1{j!}\mathbb E_G\langle WG,VG\rangle_F^j .
$$
于是令 $B_G W=WG$，通过极化，对每个实对称张量 $u$ 都有
$$
 j!\langle u,K_j u\rangle=\mathbb E_G\|B_G^{\otimes j}u\|^2 .        \tag{D}
$$
这里是完整矩阵空间的张量，未先压缩到 Toeplitz 方向。由 (C) 对 $u$ 收缩，再用 Cauchy–Schwarz 和 (D)，得
$$
 |\langle \widetilde P_j(\Sigma),u\rangle|^2
 \le \pi^{-1}\|P_j(x)\|^2 (2/m)^j\,j!\langle u,K_j u\rangle .
$$
故 $v_j=\widetilde P_j(\Sigma)$ 属于 $\operatorname{ran}K_j$，且
$$
 \langle v_j,K_j^\dagger v_j\rangle\le
 \pi^{-1}j!(2/m)^j\|P_j(x)\|^2 .                                  \tag{E}
$$
复数内积对第一槽共轭。上式左边用实张量，右边的复线性多项式收缩用系数的模平方即可。对 $G$ 没有作未知真参数相关的改换测度。

### 2.2 白化不破坏 (E)

取 $C_\Sigma W=\Sigma^{1/2}W\Sigma^{1/2}$。它在 $\mathcal S$ 上自伴，范数 $\|\Sigma\|_{\rm op}\le2$。全锥核满足
$$
 \det(I-(C_\Sigma W)V)^{-m}=\det(I-W(C_\Sigma V))^{-m}.
$$
逐阶比较并极化得 $C_\Sigma^{\otimes j}$ 与 $K_j$ 交换，因而也与 $K_j^\dagger$ 及值域投影交换。白化后需要的系数是 $v'_j=C_\Sigma^{\otimes j}v_j$，仍属 $\operatorname{ran}K_j$，且
$$
 \langle v'_j,K_j^\dagger v'_j\rangle
 \le \|\Sigma\|_{\rm op}^{2j}\pi^{-1}j!(2/m)^j\|P_j(x)\|^2 .        \tag{F}
$$
交换性只用完整实对称空间，直接在尺的受限空间使用未必成立。


### 2.3 同一个估计量在所有真值处同时满足方差界

在给定 $\Sigma$ 处对白化样本取统计量
$$
 \widetilde P(\Sigma)+\sum_{j\ge1} U_j K_j^\dagger v'_j .
$$
这是有限和。对协方差为 $\Sigma^{1/2}(I+W)\Sigma^{1/2}$ 的实样本，其期望先在 $W$ 的小邻域内由似然比逐阶内积等于 $\widetilde P(\Sigma^{1/2}(I+W)\Sigma^{1/2})$，再由多项式恒等延至所有正定协方差。各阶正交，$j$ 阶方差为 (F) 左侧。

尽管构造用到了 $\Sigma$，所得统计量仅依赖散布矩阵 $S=\sum_{a=1}^{2m}Y_aY_a^\top$，因为各阶似然比导数都只依赖白化后的散布矩阵。任意两个基点的构造都是同一个全锥多项式 (B) 的无偏估计，故在 $S$ 上几乎处处相等。具体地，差乘单位点下 $S$ 的分布为有限符号测度，因其对所有正定协方差无偏为零，Laplace 变换在零的邻域存在且恒为零。由唯一性该测度为零，允许 $S$ 自身奇异。各正定参数下样本律互相绝对连续，逐参数比较固定的单位点构造即可，不须对不可数个满测集合求交。

这就给出可实际定义的同一条规则 $\widehat P$，只在单位点构造一次，对任意真参数有
$$
 \mathbb E_\Sigma\widehat P=P(x),\qquad
 \operatorname{Var}_\Sigma\widehat P
 \le 2\sum_{j\ge1}j!(8/m)^j\|P_j(x)\|_{\rm HS}^2 .                  \tag{G}
$$
对矩阵输出逐坐标求和即可。这个结论避开了全锥上 $p>2m$ 时高秩多项式不能任意无偏估计的障碍。(B) 给出的延拓在每阶自动避开 $K_j$ 的零空间。

### 2.4 传递平移规则

平移规则 $f$ 可投影到有界输出集。令 $F(x)=\mathbb E f(x+\sigma g/\sqrt n)$，$u=n/\sigma^2$。由实高斯平移似然核 $\exp(u\,v^\top w)$ 的正交展开可知 $F$ 有整延拓，且
$$
 \sum_{j\ge1} j! u^{-j}\|F_j(x)\|_{\rm HS}^2\le
       \operatorname{Var}_{x} f(x+\sigma g/\sqrt n).
$$
取 $P$ 为 $F$ 在零点的 Taylor 多项式并令次数趋于无穷。为说明 (G) 中可一致取极限，设 $M=\|f\|_\infty$，$\|x\|\le\sqrt p$。对 $j\ge1$，各截断均满足
$$
 \|P_j(x)\|_{\rm HS}\le
 M\frac{(2u)^{j/2}}{\sqrt{j!}}
 \sum_{k\ge0}\frac{(\sqrt{2up})^k}{\sqrt{k!}} .
$$
这是零点系数逐个平移并用 $\binom{j+k}j\le 2^{j+k}$ 的结果。对每个固定模型，右端的 $k$ 和有限，代入 (G) 的 $j$ 和公比为 $16u/m\le48/\sigma^2<1$。每阶导数和偏差也在整个参数集上一致收敛。故无需取估计量本身的极限，只须对风险上界取极限。由 $2(8u/m)^j\le1$，$\sigma=64$ 时 (G) 的极限方差上界甚至不超过原平移规则的方差，偏差平方收敛到该规则的偏差平方。取下确界给
$$
 \mathcal M_S\le\mathcal G_{64}.
$$
这是比 (A) 左边稍强的常数。此证明只讨论风险，没有声称两种实验存在随机化支配。


## 3. 正向比较的原审查及样本门槛加强

### 3.1 加权行和及概率截断

$\sum_hV_h^2$ 是非负元素的正半定矩阵，迹为 $d$。每个正滞后的每行至多两个一，故 $\sum_k(V_h^2)_{ik}$ 至多为该滞后接触 $i$ 的边数除以 $m_h$。零滞后贡献 $1/m_0$。逐行求和得原稿的上下界，平均行费用为 $(2d-1)/p$。这条平均值不能替代最大值。

原稿第 1 节的 $\log^2$ 版本成立。矩形高斯级数作 Hermitian 膨胀时，实、虚两组各贡献一半方差，故原尾界正确。截断项的期望仍至多 $I_d$，矩阵 Chernoff 可以用总期望上界 $mI_d$ 作为阈值计算。未计部分的迹期望用
$$
 \mathbb E[Z\mathbf1_{Z>R}]=R\Pr(Z>R)+\int_R^\infty\Pr(Z>s)\,ds,
 \quad Z=\|L_g\|^2
$$
给出，至多 $2(p+d)(R+2\ell)e^{-R/(2\ell)}$。乘 $dm$ 后可压到 $m/16$，不需要对 $m$ 列的坏事件直接取并集。

**可少一个对数。** 改取 $m=\lceil n/2\rceil$。将第 1 节定义 $A_i$ 时的 $D$ 换成原稿的 $B$，现有 $\sum A_i^*A_i\preceq I$，$\sum A_iA_i^*\preceq\ell I$。对单列 $X=L_g^*L_g$，
$$
 \mathbb E X^k\preceq k!\ell^{k-1} I,\qquad k\ge1.                  \tag{I}
$$
事实上，复高斯配对产生 $k!$ 个求和，每个对应一串 $A_{i_1}^* A_{j_1}\cdots A_{i_k}^* A_{j_k}$，每个自由求和指标在有星和无星位置各出现一次。自右向左施加这些矩阵。每当首次遇到某指标，把该指标留为新的正交张量槽，对无星位置用列算子 $v\mapsto\sum_i A_i v\otimes e_i$，范数至多一。对有星位置用 $v\mapsto\sum_i A_i^*v\otimes e_i$，范数至多 $\sqrt\ell$。第二次遇到该指标时，先作张量槽位置换，再用相应列算子的伴随收缩。于是先遇无星的配对代价至多一，先遇有星的至多 $\ell$。最右位置必为无星，故每个求和的范数至多 $\ell^{k-1}$，包括交叉配对。这给出 (I)。

对 $0<t<1/\ell$，$\mathbb E e^{t X}\preceq\exp[t/(1-t\ell)] I$。再用逐列 Golden–Thompson，
$$
 \Pr(\|\textstyle\sum_{a=1}^m X_a\|>4m)
 \le d\exp[m(-4t+t/(1-t\ell))]\le d e^{-m/\ell}
$$
其中 $t=1/(2\ell)$。故 $n\gtrsim\ell\log(4d)$ 就足以保证好集合概率至少一半。

### 3.2 复高斯积分及 Schur 乘积

原稿式 (3) 在 $U$ 上正确。$I+B(z)$ 为复对称矩阵，逆矩阵与单位阵相距至多 $1/3$，所以两个密度相乘后用于积分的精度矩阵 Hermitian 实部至少为 $I/3$。取 $2m$ 个样本使行列式幂为整数，即使 $n$ 为奇数，增加一个不被规则读取的样本也不改变期望。先对实对称矩阵积分，再分别对 $z,\bar w$ 作解析延拓即可。后一式对 $\|A\|_{\rm op}<1$ 的矩阵 $A$ 成立，因为 $\Re(g^*Ag)\le\|A\|_{\rm op}\|g\|^2$，在紧子球上可支配求导，Hermitian 矩阵构成复矩阵空间的实形式。这里 $A=B(w)^*B(z)$ 的范数至多 $1/16$。

设 $K_0$ 是原稿式 (5) 左侧指数内的内积核，$K_1$ 是右侧两个指数内核的和。对任意有限个点，$K_1-K_0$ 的 Gram 矩阵正半定。因
$$
 e^{K_1}-e^{K_0}=e^{K_0}\big(e^{K_1-K_0}-1\big)
$$
这里均为逐点运算，两个因子都由非负系数幂级数给出正定核，故 Schur 乘积定理可用。该点态核偏序也给 $L^2(\nu_0)$ 的积分算子偏序，可由特征映射积分得到。即使 $U$ 因 $B$ 退化而不紧，也有下面的可积控制。

第一因子 $e^{8m\,w^*z}$ 在全空间的迹为 $\sum_\lambda(16m\tau^2/n)^{|\lambda|}<\infty$，因 $\tau\le1/32$。由圆对称复单项式的正交性，各特征值为 $(16m\tau^2/n)^{|\lambda|}$，算子范数一。压缩到 $U$ 用未归一化的 $\nu_0$，故代价仍为一。第二因子为正定核，其对角至多 $\exp(\|R_G\|_F^2/8)$，由特征向量乘法映射及其伴随可得两核逐点乘积的范数至多该数。标准复高斯各实坐标方差 $1/2$，到概率至少一半的闭凸集的距离 $Z$ 满足 $\Pr(Z>t)\le e^{-t^2}$，故
$$
 \mathbb E e^{Z^2/8}\le 1+\frac18\int_0^\infty e^{-7u/8}\,du=\frac87 .
$$
左侧的随机核在 $U\times U$ 还可由 $e^{\|G\|_F^2/16}$ 直接支配，固定维数下可积。于是对 $G$ 取平均合法，原稿式 (4) 的常数可用 $8/7$。

### 3.3 风险应用

$\alpha=\tau/\sigma$，$T_*=(1+3r/4)I_d$，变换后 $T'=T_*+\alpha E(x)$ 合法，其采样矩阵 $V\succeq I_p$。因 $V^{-1}\preceq I_p$，$V_h V^{-1}V_h\preceq V_h^2$，所以白化后第 3.1 节的两个假设保留。接受事件上 $\|A-\alpha D(x)\|_{\rm op}\le 1/8+1/32<1/4$，把 $f-T'$ 代入式 (4) 完全合法。复均值积分对常数保持不变，取实部只会降低到实目标的平方损失。拒绝概率至多 $4p\exp[-c n/(\ell\tau^2)]$，在加强后的样本门槛下也为 $O(1/n)$，因为写 $t=n/\ell$，$np=t\ell p\le td^2$，$t\gtrsim\log(4d)$。归一化前拒绝损失至多 $d r^2$，用 $\mathcal M_S\gtrsim d\min(r^2,1/n)$ 吸收。后者可由 [v10 附录的余弦立方体](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v10/appendix.tex) 在两尺取同一把、中心为单位阵时直接得到。最后乘 $\alpha^{-2}$、消去辅助随机化即得正向结论。

## 4. 适用范围

对于完整同差尺，平移试验的参数集、均值坐标和损失完全相同。由 (A)，在 $n\ge C\max\{\ell_A,\ell_B\}\log(4d)$ 时，两个方向的风险比都有绝对常数上界。反向比较只需要 A 端随机设计的下界，正向比较只需要 B 端的上界及复噪声算子范数尾界。若在 $d=j^8,n=j^5$ 时两把尺的最大加权行和都为 $O(j^{5-\varepsilon})$，该结论适用。没有证明所有 $|S|\le j^6$ 的尺自动满足此条件。


## 5. 另一份反向证明的逐步核对

另核对 [reverse.md](reverse.md)，SHA-256 前缀 `FD8A53C35B7A2385`。它在自己的样本条件下成立，可作为不同的证明保留。若只要求得到风险比较，上面第 1 至 2 节的全锥延拓方法省去 $m^2/p$ 门槛、复权重与随机路径。以下说明原方法的关键环节。

**截断与对偶。** 先用 [tilt.md](tilt.md) 时，$\mathcal E$ 只依赖输入数据和固定真值，未依赖输出变量 $t$，满足其假设。$N$ 的有限性来自 $\mathcal E$ 上 $\|Z\|_2\le\sqrt p\,\delta a/\log(4d)$。在输出限制到 $U$ 后，去掉 $\mathbf1_{\mathcal E}$ 是解除输入正交投影，范数只会增大。先在全空间上去掉指示没有这样的可积保证。共轭变化 $t\mapsto\bar t$ 保持 $\nu|_U$，所以可以用 $t^\top Z$ 计算核。

**复行列式。** 写 $Y_i=\Sigma^{1/2}g_i$。核的第 $i$ 个因子恰为
$$
 \frac{\exp[-\operatorname{tr}A_i(t)-\operatorname{tr}(A_i(s)^*)]}
 {\det(I-A_i(t)-A_i(s)^*)}.
$$
$U$ 上 $\|A_i(t)+A_i(s)^*\|<1/4$，非 Hermitian 复高斯积分由上面第 3.2 节的支配论证合法。由于 $(I-A_i(s)^*)B_i(s)^*=A_i(s)^*$ 和 $B_i(t)(I-A_i(t))=A_i(t)$，两边乘回后交叉项完全抵消，原稿式 (5) 的分解正确，无需矩阵交换。$|\log b(t)|\le mp\sum_{k>m}(Cc\epsilon)^k/k$ 中的对数是迹幂级数的和，幂和抵消只用于 $b$，没有错误地消去混合共轭幂。对 $G$ 的积分在 $U$ 上可由 $\exp(\|G\|_F^2/49)$ 支配，因为 $\|B_i\|\le1/7$，固定维数可积。

**布朗运动。** 以 $s$ 表时间，$W_s=(B_s+iB'_s)/\sqrt{2m}$，在 $U_2$ 边界或一停止。$U_2$ 是紧集，因 $\|t\|_2=\|D(t)\|_F\le2\sqrt p\epsilon a$。$\Psi$ 在邻域全纯，复 Itô 公式的二阶项因 $d[W,W^\top]=0$ 消失。$M$ 的共轭括号密度为 $Q_s=\mathbf1_{s\le\xi}\Psi'(W_s)\Psi'(W_s)^*/m\preceq I$。给独立标准复布朗运动积分 $(I-Q_s)^{1/2}$，与原鞅的互括号为零，补足后实部、虚部联合括号为 $I/2$，由连续鞅的布朗刻画可知末时是标准复高斯。条件于原路径，补偿项是圆对称高斯，所有正次全纯矩为零，故取多项式后条件期望仍为 $f(M_1)$。这不要求补偿项无条件独立于 $M_1$。

给定 $W_1=z$，桥为独立的 $\widetilde W_s-s\widetilde W_1$，其经 $D$ 后最大范数平方期望至多 $16\mathbb E\|D(\widetilde W_1)\|^2\lesssim\ell\log(4d)/m$，因范数为非负次鞅可用 Doob。由 Markov，不妨要求桥的范数严格小于 $\epsilon a$，避免末时以前接触边界。$z\in U$ 时线段始终在 $U$，因而至少一半条件概率上沿途都在 $U_2$ 内部。这给原稿式 (6)。从多项式到指数核可先将输出空间的复单项式截到有限阶，用综合算子与其伴随的乘积，再利用 $\Psi(U)$ 紧与核级数一致收敛。没有假定任意全纯函数的复高斯均方都有限。

**解析映射的微分。** $U_2$ 上令 $\beta_i=cmw_i$，$J(t)=\Sigma^{1/2}D(t)\Sigma^{1/2}$。$\|\beta_i J(t)\|\le Cc\epsilon a$，取小常数后在邻域内也小于 $1/2$。$B_i=Q_i-I$ 的导数确为 $\beta_iQ_iJ(u)Q_i$。左侧各列的 $Q_i$ 和 $\beta_i$ 可用统一范数提出。右侧展开的 $k$ 次项的列拼接为
$$
 J(u)J(t)^kG_0\operatorname{diag}(\beta_i^k),
$$
当 $k=0$ 用好集合的第二个界，$k\ge1$ 用 $\|J(u)\|_F\le2$、$\|J(t)\|\le4\epsilon a$ 和 $\|G_0\|_{\rm op}$。因此几何级数求和给 $C c[\sqrt m+c\epsilon a(\sqrt p+\sqrt m)]\le C' c\sqrt m$。好集合第二个界用 $B_h=\Sigma^{1/2}V_h\Sigma^{1/2}/2$，有 $\sum B_h^2\preceq \Sigma^{1/2}(\sum V_h^2)\Sigma^{1/2}/2\preceq\ell I$。调整常数后两个条件分别失败概率至多 $1/4$。对残差 $R$，$\sup_U\|\Phi_R\|_F\le Cc\epsilon\|R\|_F$，故 Schur 乘积及距离积分按第 3.2 节成立。

**最终风险。** $\nu$ 的复单项式平方范数为 $\lambda!/m^{|\lambda|}$，故 $\sigma^2\ge n/(mc^2)$ 时有 $\int\|H_x(t/c)\|^2d\nu\le2\mathcal G_\sigma$。再生式由单项式正交给出，指数核对每个固定 $Z$ 在该空间平方可积。对偶只需把共轭放到输入、输出两侧，范数不变。实际输出先取 $F(\widehat x)$ 的实部再投影，坏事件上无须未投影估计的任何矩。频率共轭对组成的实循环正交投影秩一或二，翻转一块的均值平方改变量不超过 $8\lambda^2$，秩之和为 $d$。因此 $\mathcal G_\sigma\gtrsim d\min(r^2,1/n)$，坏事件可吸收。

若沿用这个证明本身，[weights.md](weights.md) 与 [tilt.md](tilt.md) 给出的外部条件均为 $\min(m,m^2/p)\gtrsim\ell\log^3(4d)$（固定 $\epsilon,\delta,c$ 后）。其余步骤最多需要 $\ell\log^2(4d)$ 或 $\ell\log(4d)$，故原稿的六次对数可降为三次。此改进仍弱于本文 (A)。

