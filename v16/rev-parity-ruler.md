# 完整同差尺上的完全二部块与匹配，任意样本数的凸子类分离

2026 年 12 月 17 日，v15 后研究草稿。组合使用[行列式符号码](rev-parity.md)、[特殊代表植入](rev-ruler.md)和[相邻频率循环块](fwd-ruler.md)。模型有完整的同差尺、实高斯样本、完整矩阵平方 Frobenius 损失和同一个中心对称凸 Toeplitz 位移子类。维数及子类均由构造选取。最后一个条件限制了结论的解释，不能据此断言**整个**算子范数球的无对数相图失败。

## 1. 命题

任给整数 $n\ge1,L\ge2$，实数 $0<r\le1,\ Q>8,\ \sigma>0$。存在某个 $d$、两把点数均为 $p$ 的完整同差尺 $A,B\subseteq\{0,\dots,d-1\}$，$p^2\le Qd$，以及实对称 Toeplitz 位移组成的紧中心对称凸多面体 $\mathcal K$，满足
$$
       \sup_{E\in\mathcal K}\|E\|_{\rm op}\le r/2 .
$$
给定 $E\in\mathcal K$，协方差为 $I_d+E$。分别用 $n$ 份独立均值零的实高斯样本在 $A,B$ 的观测估计完整矩阵，风险记为 $\mathcal M_A,\mathcal M_B$。再以 $E$ 的滞后系数 $\delta_h$ 记公共平移试验
$$
     Y_h=\sqrt{c_h}\delta_h+\sigma g_h/\sqrt n,\qquad
       c_h=(2-\mathbf1_{\{h=0\}})m_h ,
$$
其中 $m_h$ 是非负距离重数，$g_h$ 为独立标准高斯，风险记为 $\mathcal G_\sigma$。均取不限制估计器的最坏平方 Frobenius 风险下确界。则可以同时达到
$$
          \boxed{\quad
       \frac{\mathcal M_A}{\max(\mathcal M_B,\mathcal G_\sigma)}
                                      \ \ge\ L/8 .\quad}          \tag{1}
$$
即使 $Q$ 固定为任一个大于八的数，倍数也能任意大。该构造可以给任意大的 $d$，未要求覆盖所有 $d$。这里只在以 $I_d$ 为中心的同一个子类上作比较。

## 2. 先固定码，后选尺

取 $\alpha=1/4$，取偶整数 $k>4n$。在[行列式符号码](rev-parity.md)中将样本数取为 $4n$，平移噪声系数为 $\sigma/\alpha$，其余基本参数 $L,\alpha$ 不变。该稿第 3 节的 $\rho$ 可任意再减小。选取它时额外要求
$$
                    60\alpha\rho L k^{3/2}\le r/2 .              \tag{2}
$$
按该稿取各层码本、$q_j$、多面体 $K$ 及损失权。具体地，$x\in K$ 的第 $j$ 层由 $q_j$ 个 $k$ 阶实方阵 $x_{j,a}$ 组成。每个路径点的每个方阵均为 $\sqrt2\rho O$，$O$ 正交。多面体是这些路径点的绝对凸包。损失为
$$
                 \|x\|_W^2=\sum_j
                      \frac{\sum_a\|x_{j,a}\|_F^2}{2\rho^2 k q_j}.
$$
令 $P_j=8q_j,\ P=\max_jP_j$。到此所有这些数据都已固定，下面才取两个足够大的整数底尺长度。

## 3. 一个完全二部图变成一个匹配

以 $j=0,\ldots,L-1$ 重新编号各层，行、列编号为 $u,v=0,\ldots,k-1$。令 $H=R^2$，$R\equiv1\bmod3$，取 $D=16P L k^2$。在 $U\subseteq[0,H-1]\cap\mathbb Z$ 中植入各层的左、右块，块长 $P_j$，起点为
$$
 \begin{aligned}
 X_{ju}&=\lfloor H/4\rfloor+jD+4Pu,\\
 Y_{jv}&=\lfloor H/4\rfloor+\lfloor2H/3\rfloor+jD+4P(k^2j+kv),\\
 e_{juv}&=Y_{jv}-X_{ju}
            =\lfloor2H/3\rfloor+4P(k^2j+kv-u).
 \end{aligned}
$$
每层的 $kv-u$ 从 $1-k$ 到 $k^2-k$ 每个整数恰取一次，故 $e_{juv}$ 互异，间隔至少 $4P$。同一层的左、右块指定了全部 $k^2$ 个起点差。层间交叉差因 $D$ 充分大，不能落入任何 $e_{juv}+[-P_j+1,P_j-1]$。同侧差均有界。由[特殊代表植入](rev-ruler.md)第 1 节的第二、三步，得到完整 $U$，每条特殊带的代表仅为此处指定的左、右块之间的点对。该证明只需初始点数固定、位置在 $H/4+O(1)$ 与 $11H/12+O(1)$、特殊差在 $2H/3+O(1)$ 且初始代表正确，不要求同一层只有一个左块。仍有 $|U|\le2\sqrt H+O(H^{1/4})$。

在第二把底尺 $V\subseteq[0,K_0-1]\cap\mathbb Z$ 中用同样方式仅植入一个层，块长一。此处 $K_0$ 也为足够大的满足同一余数条件的平方数。其 $k$ 个左点、$k$ 个右点分别记为
$$
       X'_u=\lfloor K_0/4\rfloor+4u,\qquad
       Y'_v=\lfloor K_0/4\rfloor+\lfloor2K_0/3\rfloor+4kv .
$$
每个 $e'_{uv}=Y'_v-X'_u$ 只有这个代表。该单层在所有 $j$ 中共用。

设 $c=2H-1$，取
$$
 A=U+cV,\qquad B=U+c(K_0-1-V),\qquad d=H+c(K_0-1).
$$
如[特殊代表植入](rev-ruler.md)第 2 节，$A,B$ 完整同差，$p^2/d\le8+o(1)$。令 $h_{juv}=e_{juv}+ce'_{uv}$，则 $h_{juv}/d\to2/3$，可令所有起点差落在 $[3d/5,4d/5]$。每层内按 $kv-u$ 排序后成等差数列。两尺上特殊块的位置精确如下，表内只写块起点，长度均为 $P_j$。

| 尺 | 左块 | 右块 |
|---|---|---|
| $A$ | $X_{ju}+cX'_u$ | $Y_{jv}+cY'_v$ |
| $B$ | $X_{ju}+c(K_0-1-Y'_v)$ | $Y_{jv}+c(K_0-1-X'_u)$ |

在 $A$，左块只依赖 $j,u$，右块只依赖 $j,v$，每层恰为完全二部块。在 $B$，两端均由全部 $j,u,v$ 唯一确定，各端点在所属尺中只出现一次，故为匹配。不同层的块在两尺上都互不相交。底尺高低位差的唯一分解保证两尺在 $h_{juv}+\tau$ 上的全部代表正是表内块之间的对应点对，$|\tau|<P_j$，重数为 $P_j-|\tau|$。各特殊带两两不交。

## 4. 真实 Toeplitz 位移与完整损失

在每层按[循环块引理](fwd-ruler.md)第 2 节的式 (2) 取实偶周期系数 $b_{juv,\tau}$。具体地，将 $k$ 阶方阵 $x_{j,a}$ 在模 $P_j$ 的频率 $\pm(2a-1)$ 处各置一份，在 $\pm2a$ 处各置其相反数，$1\le a\le q_j$，其他频率取零。所得频率阵记为 $Z_{j,f}$。令
$$
 b_{juv,\tau}=\frac1{P_j}\sum_{f\bmod P_j}Z_{j,f}(u,v)
                         e^{2\pi\mathrm i f\tau/P_j}.
$$
在正滞后 $h_{juv}+\tau,\ |\tau|<P_j$ 处取 $\delta_{h_{juv}+\tau}=\alpha b_{juv,\tau}/\sqrt2$，其余非负滞后取零。得到 $E(x)$，取 $\mathcal K=E(K)$。在路径点，
$$
       \sum_{u,v}|x_{j,a}(u,v)|\le k\|x_{j,a}\|_F
                                      =\sqrt2\rho k^{3/2}.
$$
这直接给出循环块引理式 (1) 所需的一致界，不需另外构造平坦多项式。该稿式 (3)–(6) 及 (2) 于是给 $\|E(x)\|_{\rm op}\le60\alpha\rho Lk^{3/2}\le r/2$，对整个绝对凸包仍有效。

由偶性和 $b_{juv,0}=0$，应用该稿式 (7) 得
$$
  \|E(x)\|_F^2 =
       8\alpha^2\sum_j\frac1{P_j}
                  \sum_{u,v}(d-h_{juv})\sum_a x_{j,a}(u,v)^2 .
$$
记 $D_*=d\alpha^2\rho^2 k$。因 $P_j=8q_j$，$d-h_{juv}$ 落在 $[d/5,2d/5]$，有
$$
         (2/5)D_*\|x\|_W^2\le\|E(x)\|_F^2
                                  \le(4/5)D_*\|x\|_W^2.          \tag{3}
$$
平方损失公式适用于整个环境空间上的任一向量，包括任意两点之差。求下界时先将完整矩阵规则减去 $I_d$ 并正交投影到该线性映射的像，再取唯一原像。求上界时将向量规则代入 $I_d+E(\cdot)$ 即可。

## 5. 两个协方差试验及公共平移试验

对每个物理块使用实正交 Fourier 变换，详见[循环块引理](fwd-ruler.md)第 4 节。此处同一个左块或右块虽与多个异侧块配对，每次使用的都是同一实 Fourier 基。固定 $j,a$，每个正频率 $2a-1,2a$ 有两个实方向，两个频率符号相反，负号可通过把所有左块对应方向乘以 $-1$ 去掉。四个实方向及原先的独立样本一起给出 $4n$ 份独立中心实高斯。在 $A$ 上，左、右各 $k$ 个坐标的协方差为
$$
          \begin{pmatrix}
             I_k&\alpha x_{j,a}/\sqrt2\\
             \alpha x_{j,a}^{\top}/\sqrt2&I_k
          \end{pmatrix}.
$$
在 $B$ 上，协方差是所有 $(u,v)$ 对应的二阶块直和，每块对角为一、非对角为 $\alpha x_{j,a}(u,v)/\sqrt2$。各层、各 $a$ 之间均独立。其余位置和未使用频率仅产生独立标准高斯。由此分别得到[行列式符号码](rev-parity.md)中的第一和第二协方差试验。

最后考察平移试验。记 $\mathcal L x=(\sqrt{c_h}\delta_h)_h$。每带上按模 $P_j$ 合并 $\tau$，同一剩余类的权重 $P_j-|\tau|$ 之和恰为 $P_j$。故由 Parseval，
$$
 \begin{aligned}
 \|\mathcal L x\|^2
    &=\alpha^2\sum_{j,u,v}\sum_{|\tau|<P_j}
                                  (P_j-|\tau|) b_{juv,\tau}^2\\
    &=\alpha^2\sum_j\sum_{f\bmod P_j}\|Z_{j,f}\|_F^2
       =4\alpha^2\sum_{j,a}\|x_{j,a}\|_F^2 .
 \end{aligned}
$$
因此 $\mathcal L/(2\alpha)$ 是线性等距，在像空间逆变换后得到 $x+(\sigma/\alpha)g/\sqrt{4n}$，正交补为独立纯噪声。此处必须按重数加权，不能用完整损失公式 (3) 代替平移试验的观测范数。

按[行列式符号码](rev-parity.md)式 (1) 的三种风险和本稿 (3)，
$$
       \mathcal M_A\ge (2/5)D_*(5L/8)= LD_*/4,\qquad
       \max(\mathcal M_B,\mathcal G_\sigma)\le(4/5)D_*(5/2)=2D_* .
$$
即为 (1)。这里 $\rho$ 可能极小，维数可能极大。两个风险的相对分离不要求它们中的任何一个在整个算子范数球上接近最坏风险。特别是从子类扩大到球时，分母也能大幅增长。$\square$
