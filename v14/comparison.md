# 指定参数下任意完整同差尺的常数风险比较

2026 年 12 月 17 日。v13 之后的研究草案，由 Codex 推导和内部交叉检查。以下是证明的合并路线，尚未经人类审稿、端到端形式化或完整专项查新。

## 1. 定理

实中心高斯协方差 $T(t)_{ij}=t_{|i-j|}$ 为 $d$ 阶正定 Toeplitz 矩阵。$T_0$ 的主对角为一、相邻对角为 $a$、其余为零，$|a|\le1/2$。约束 $\|T(t)-T_0\|_{\rm op}\le r$，$0<r\le1$。完整尺 $S\subset\{0,\ldots,d-1\}$ 的每个 $m_h=|\{i:i,i+h\in S\}|>0$。观察 $n$ 个独立的 $N(0,T(t)_{SS})$ 向量，记 $\mathcal M_S$ 为全矩阵平方 Frobenius 极小极大风险，允许任意估计量。

设 $c_h=(2-\mathbf1_{h=0})m_h$，$x_h=\sqrt{c_h}(t_h-t_h^0)$。完整位移写作 $E(x)=T(t)-T_0$，$D(x)=E(x)_{SS}$。写 $D(x)=\sum_h x_h V_h$，则 $V_h$ 在实对称矩阵空间中 Frobenius 正交归一。记 $\mathcal G$ 为观察
$$
 x+128 g/\sqrt n,\qquad g\sim N(0,I_d)
$$
时对同一参数集和目标 $T_0+E(x)$ 的极小极大风险。$\mathcal G$ 仅依赖共同重数表与模型参数。置 $\eta=(1-2|a|+r)/(1+r)$。

**结论。** 存在绝对常数 $C,C'$，若
$$
 n\ge C\sqrt{d\log(4d)},\qquad
 \text{则}\quad \mathcal M_S\le\mathcal G\le C'\eta^{-2}\mathcal M_S.       \tag{1}
$$
特别地对任意两把完整同差尺 $A,B$，$\mathcal M_A/\mathcal M_B\le C'\eta^{-2}$。若 $a=0$ 或 $\eta$ 有固定正下界，则此界为常数。无需稀有频带、连续段、最大点负载或额外点数假设。

对 $d=j^8,n=j^5,Q=j^4,a=0,r=1$，有 $n/\sqrt{d\log(4d)}\to\infty$。故对预算 $|S|\le j^6$ 内的最坏有序同差风险比，
$$
 \boxed{\quad 1\le \mathcal R\le C'\quad(j\text{ 充分大}).\quad}       \tag{2}
$$
这里比较的是允许任意偏差的最优统计风险，不是逐距离预算 $G$。在 [v13 的构造](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/sparse-lift.md) 上，$G/\mathcal M_S\asymp\log j$ 仍然成立。此处的结果是对全部重数表取上确界。若排除同一把尺及镜像对，v13 构造保证充分大时非空，交换顺序可得下界一。

## 2. 从协方差样本估计平移规则

给每个样本加独立 $N(0,2I_p-(T_0)_{SS})$ 再除以 $\sqrt2$，得到 $I_p+D(x)/2$ 为协方差的观测，其中 $p=|S|$。新增协方差半正定，且新观测的谱在 $[1/2,3/2]$。对变量 $x/2$ 用 [通用多项式延拓定理](universal-A.md)，其平移噪声为 $64/\sqrt n$，正是本稿 $\mathcal G$ 将数据除二后的标准差。得到第一式。辅助噪声可由条件期望消除。

这一步不需要 [复权重另一条路线](reverse.md) 的额外负载条件。延拓定理在两个独立样本组上构造同一个环境多项式，其中一组单独读取少数方向。对任一真值它都还原同一个目标多项式，因此能统一取最坏风险。下文用到的是相反方向。

## 3. 从平移观测估计协方差规则

### 3.1 已知中心的白化和分块

取 $T_*=T_0+3rI_d/4$，$C_*=(T_*)_{SS}$，$s=1-2|a|+3r/4$，则 $s\asymp\eta$ 且 $C_*\succeq sI$。令
$$
 B(x)=s C_*^{-1/2}D(x)C_*^{-1/2}=\sum_h x_h B_h .
$$
有 $\|B(x)\|_F\le\|x\|_2$，$\|B(x)\|_{\rm op}\le r$，$\operatorname{tr}\sum B_h^2\le d$。取小常数 $\alpha>0$，在 B 实验（此处 B 指作为比较分母的尺）上的真实输入改成
$$
 T'=T_*+\alpha s E(x),\qquad
 C_*^{-1/2}T'_{SS} C_*^{-1/2}=I+\alpha B(x).
$$
由于 $s\le7/4$，取 $\alpha s\le1/4$，$T'$ 为合法参数。最终除以 $\alpha s$ 会付出 $O(\eta^{-2})$ 的平方风险因子。

以 $L$ 为 $\sum B_h^2$ 的特征值不超过 $b=n/(C_0\log(4d))$ 的谱子空间，$H=L^\perp$，$k=\dim H\le d/b$。$C_0$ 是固定大数，接着把 (1) 的门槛常数取得更大，则 $k\le c_0 n$，$c_0$ 可任意预先取小。按 $H,L$ 顺序写
$$
 B(x)=\begin{pmatrix}P(x)&M(x)\\M(x)^\top&Q(x)\end{pmatrix}.
$$
有 $\|\sum Q_h^2\|\le b$。上述三个映射各自从欧氏空间到 Frobenius 空间都是收缩。空块直接略去。

观察以下三个相互独立的实高斯实验，每个各有 $n$ 个样本，协方差分别为
$$
 I_k+3\alpha P(x),\qquad I_{p-k}+3\alpha Q(x),\qquad
 \begin{pmatrix}I_k&3\alpha M(x)\\3\alpha M(x)^\top&I_{p-k}\end{pmatrix}.      \tag{3}
$$
前两个实验各在缺少的一块补独立标准高斯，三个向量相加除以 $\sqrt3$，再逆白化，即为 $T'_{SS}$ 下的样本。对其施加投影过的原规则并减去 $T_*$，目标为 $v=\alpha s E(x)$。规则及目标都可限制在 Frobenius 半径 $R_0=2r\sqrt d$ 的球内。由条件期望积分掉补入的样本，联合规则风险至多 $2\mathcal M_S$。

### 3.2 用三个独立平移试验替换三个块

从 $\mathcal G$ 的一个观测可以生成三个独立的 $x+\sigma g_i/\sqrt n$，其中 $\sigma=128\sqrt3$。具体地，把三个相同观测叠起，另加在三份拷贝的和为零的子空间上协方差为 $(3\cdot128^2/n)I$ 的独立噪声。总协方差恰为 $(\sigma^2/n)I$。这里独立性指给定固定参数时的样本分布。

对每个块，用它自己的平移数据替代该块的高斯协方差数据。要求的统一估计界为，对任何有界规则 $f$ 和固定目标 $v$，若二者范数不超过 $R_0$，
$$
 \mathbb E\|\widehat f-v\|^2
 \le C_1\mathbb E\|f-v\|^2+C_1 R_0^2/n.                             \tag{4}
$$
可再次投影使输出范数不超过 $R_0$。每次固定其余两个块的输入后使用 (4)，再按它们的分布积分，连续三次即得联合规则的风险上界。每个替代算子只依赖所给函数、已知模型和本块的平移数据，可用显示积分和投影定义为可测函数。无需预知 $v$。以下核对各步。

**低负载主块。** 令 $A(x)=Q(x)$，协方差为 $V=I+3\alpha A(x)\succeq I/2$。以 $Y$ 表示该块平移观测，取独立实标准 $g'$，在
$\|3\alpha A(Y+i\sigma g'/\sqrt n)\|\le 1/8$
时用 $f$ 在该复位移加单位阵处的复高斯积分均值的实部，否则输出零。由 [似然核稿](kernel.md) 式 (3)–(5) 及 [单对数门槛的证明](audit-kernel.md) 第 3 节，(4) 成立。具体地，白化后取系数 $V^{-1/2} A_h V^{-1/2}/2$，其映射范数至多一、平方和的算子范数至多 $b$，复高斯参数 $\tau=6\alpha\sigma$。取 $\alpha$ 充分小。接受时误差算子范数至多 $1/4$（用 $V\succeq(1-3\alpha)I$），拒绝概率至多 $4p\exp[-c n/(\tau^2\min(b,p))]\lesssim 1/n$。单对数门槛所用的是 $n\ge C b\log(4d)$。若 $b$ 大于矩阵维数，仍可按上界 $b$ 直接作矩阵矩估计，或用 $k_{\rm low}=p-k$ 作为更小上界。

**高负载主块。** 用同一规则，取 $A=P$。此处直接对整个 $k$ 维对称矩阵空间使用随机设计核。式 (2) 的好集合只需 $\|G\|_{\rm op}\le C\sqrt n$，因 $\|A(z)G\|_F\le\|z\|\|G\|_{\rm op}$，对 $k\le c_0 n$ 用高斯矩阵的 $1/4$ 网即得。复噪声的实、虚部每单位方向二次型方差至多 $C\tau^2/n$，由 $9^k$ 大小的网，拒绝概率至多 $e^{-c n}$。因此 (4) 同样成立。此处不需要 $k\log d\lesssim n$。

**跨块。** 置 $X=3\alpha M(x)$。取 $\alpha$ 使 $3\alpha\le\kappa$ 且 $3\alpha\sigma\le\lambda/\sqrt2$，其中 $\kappa,\lambda$ 来自 [跨块定理](cross.md)。将平移观测作映射 $3\alpha M$，由于 Frobenius 收缩，能添加独立高斯噪声精确补齐到逐元方差 $\lambda^2/(2n)$。跨块定理的式 (1) 给出 (4)，甚至可用 $C R_0^2 e^{-c n}$ 为余项。本步依赖 [积分形变](contour.md) 的前五节、[二次全纯映射与奇异值换元](quad-Fock.md) 前两节。积分形变时用的是固定矩阵 $-B'$，因其算子范数至多 $R$，硬截断保持不变。特别注意，积分形变稿后部的无界平移反例正是跨块证明还要截断上块数据并使用式 (8) 的原因。

### 3.3 合并

由 (4) 得误差至多 $C(\mathcal M_S+dr^2/n)$。统一下界 $\mathcal M_S\gtrsim d\min(r^2,1/n)$ 可用 [v10 附录](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v10/appendix.tex) 的余弦符号族。也可直接在 $T_*$ 处加上循环频域实对称扰动，给频率 $\{i,-i\}$ 每个共轭类的投影 $P_i$ 配一个独立符号，幅度 $\epsilon\min(r,1/\sqrt n)$。为避免中心谱下界过小，仅在统一有正谱下界的部分频率使用符号，具体论证见下一段。

对 $d\ge3$，令 $C_a$ 是把 $T_0$ 左下和右上角补为 $a$ 的循环矩阵。$2T_0-C_a$ 对称且对角占优、对角正，故 $T_0\succeq C_a/2$。选择 $a\cos(2\pi i/d)\ge0$ 的共轭类，合计秩 $\gtrsim d$，$C_a$ 在其空间特征值至少一。令 $P$ 为所有选中投影之和，每个参数支配 $P/2+rI/2$，并在原参数集内。相邻符号的一次全观测白化增量秩至多二，算子范数至多 $4\epsilon\min(r,1/\sqrt n)$，因为对应基点支配 $P_i/2$。$n$ 样本相对熵至多 $C\epsilon^2$，限制到采样点只会降低相对熵。沿正交投影方向检验符号并相加，得到所需下界。

因此余项可以吸收。平移端估计除以 $\alpha s$ 再加回中心，得到 $\mathcal G\lesssim s^{-2}\mathcal M_S$，完成 (1)。

## 4. 推出的相变区间与仍未覆盖的部分

令 $Q$ 为点数预算 $|S|^2\le Qd$ 中的参数。沿用 [v7 一般上界](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v7/upper.md)、[已有复制下界](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v7/replicated.md) 和 [v11 相图](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/phase.md) 的范围与记号，$\beta=\eta^{-3/2}$，$L=d/(nr^2)$。在 $n\ge C\sqrt{d\log(4d)}$ 时，既有最坏风险比上界还可和 $O(\eta^{-2})$ 取较小者。式 (2) 不依赖这些已有上下界。

若 $\eta\ge\eta_0>0$，小样本界 $O(1+nQr^2/d)$ 与本稿拼接，得到
$$
 Qr^2\lesssim \sqrt{d/\log(4d)}
 \quad\Longrightarrow\quad
 \sup_{n\ge1}\mathcal R\lesssim_{\eta_0}1 .
$$
这里的常数还可依赖预算不等式中的固定常数。就固定正半径看，允许的点数达 $O(d^{3/4}/\log^{1/4}(4d))$。若 $Q=j^4,d=j^8,r=1$，二者仍差一个 $\sqrt{\log d}$ 的预算因子，不能把 (2) 误写成这个预算下任意样本数的结论。

剩余问题包括 $n\ll\sqrt{d\log(4d)}$ 而 $nQr^2/d$ 发散的区间，以及 $\eta\to0$ 时 $\eta^{-2}$ 与期望的 $\eta^{-3/2}$ 之差。在这些情形尚未获得完整相图。当前推导不涉及有效算法或精确渐近常数。
