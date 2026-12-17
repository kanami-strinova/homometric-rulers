# 全局逆向比较的独立复核

2026 年 12 月 17 日。核查依据为 [小半径矩阵比较](matrix-ball.md) 式 (2)、[形状截断](shape.md)、[v14 主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) §2.1、§3 以及 [v14 复似然核](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) §2。上述四份文件 SHA256 前 12 位依次为 074BFC6377E1、898F00A99998、F77434784D08、1EF35F0FC4DB。矩阵比较的上游条件见 [先前复核](audit-criterion.md) §1–3。

**结论。** 认可这条逆向拼接。关键是先固定第一份平移观测，再把真实位移分成一个低负载误差、一个有界能量矩阵和一个已知矩阵。第二个矩阵的 Frobenius 平方实际上至多 $2nr^2$。不用假设两端点落在哪个子尺内，也不要求两个滞后遮罩的算子范数分别有界。

沿用 v14 的任意完整尺 $S$ 和全部允许的 $a,r$，对每个固定平移噪声 $\sigma>0$ 有
$$
 n\ge C_\sigma\sqrt p\quad\Longrightarrow\quad
 \mathcal G_\sigma(n)\le C'_\sigma\eta^{-2}\mathcal M_S(n).
 \tag{1}
$$
$C_\sigma,C'_\sigma$ 与 $d,p,a,r$ 无关。完整性给 $d\le p(p-1)/2+1\le p^2$，而
$$
 \sup_{p\ge1}\log^2(4p^2)/\sqrt p
 =64\exp(-(8-\log4)/4)<13 .
$$
所以增大 $C_\sigma$ 即同时保证 $n$ 远大于 $\log^2(4d)$。当 $a=0,r=1$ 时可直接令下一节中的 $W_0=I,s=1,T_*=I$。式 (1) 只给逆向。对 $d=j^8,n=j^3,p\le j^7$，仅凭点数上限尚不能调用 (1) 覆盖整个区间。

## 1. 已知白化与分组

写 $E(x)$ 为完整 Toeplitz 位移，$\|E(x)\|\le r$，$D_S(x)=\sum_h x_h V_h=E(x)_{SS}$。$c_h=(2-\mathbf1_{h=0})m_h$，$x_h=\sqrt{c_h}\,\delta_h$，$\delta_h$ 为原始滞后位移。第一列给 $\sum_h\delta_h^2\le r^2$，规范化系数 $V_h$ 在 Frobenius 内积下正交归一。

对于一般 $a,r$，令
$$
 T_*=T_0+3rI/4,\quad C_*=(T_*)_{SS},\quad
 s=1-2|a|+3r/4,\quad W_0=\sqrt s\, C_*^{-1/2}.
$$
则 $\|W_0\|\le1$，$3\eta/4\le s\le 2\eta$，$s\le7/4$。记
$$
 A_h=W_0 V_h W_0,\quad D=\sum_h x_h A_h,
 \quad I=\{h:m_h>n\},\quad J=I^c,\qquad
 D=A(x_I)+B(x_J).
$$
下文 $A$ 为 $I$ 组，$B$ 为 $J$ 组，二者均为 Frobenius 收缩。$\|D\|\le r$，且
$$
 \|B(x_J)\|_F^2\le\sum_{h\in J} c_h\delta_h^2\le2nr^2.         \tag{2}
$$
对 $I$ 组，由正滞后每行至多两个邻点和对角滞后每行一个邻点，$\sum_{h\in I} V_h^2$ 的每行和至多 $\sum_{k\in S:|i-k|\in I}1/m_{|i-k|}\le p/n$。白化后
$$
 \sum_{h\in I} A_h^2\preceq W_0\Big(\sum_{h\in I} V_h^2\Big)W_0,\qquad
 b=\max(1,p/n)
$$
仍可作为上界。由 (1) 的门槛，$b/n$、$\log^2(4d)/n$ 可同时任意小。这是使用 v14 两条随机矩阵估计的全部负载条件。

选固定小 $\alpha>0$，$\alpha s\le1/4$，并记 $\gamma=3\alpha$。$T'=T_*+\alpha sE(x)$ 在原参数集内，因为相对于 $T_0$ 的距离至多 $r$ 且 $T'\succeq T_0+rI/2$。白化后观测协方差为 $I+\alpha D$。在 $a=0$ 的直接取法下 $T'=I+\alpha E(x)$ 显然合法。

## 2. 独立平移和可观察中心

从一份 $Y=x+\sigma g/\sqrt n$ 出发，复制三份并加独立于原观测的联合高斯。新增协方差为
$$
 \frac{\sigma^2}{n}(3I_3-\mathbf1\mathbf1^\top)\otimes I_d .
$$
加上原有的 $\mathbf1\mathbf1^\top$ 项，总协方差为 $3\sigma^2 I_{3d}/n$。对固定真值，三份 $Y_1,Y_2,Y_3$ 相互独立，各自噪声标准差 $\tau/\sqrt n$，$\tau=\sqrt3\,\sigma$。新增的三份噪声彼此相关，不能直接加彼此独立的噪声代替。事实上只需把 $I$ 坐标分成两份，$J$ 坐标单用一次也够。以下保留原提议的三份。

按第一份定义
$$
 W=A(Y_{1,I}),\quad
 W'=\Pi_{\{\|M\|\le2,\ M=M^\top\}}(W),
$$
其中 $\Pi$ 是 Frobenius 投影。实际计算只用 $W,W'$。固定第一份后定义两个分析用未知量
$$
 R=A(x_I)-W,\qquad Q=B(x_J)+W-W',\qquad D=R+Q+W'.           \tag{3}
$$
好事件为 $\mathcal E=\{\|R\|\le1\}$。在该事件上，$W+B(x_J)=D-R$ 的算子范数至多 $r+1\le2$。该矩阵被投影固定，所以
$$
 \begin{aligned}
 \|W-W'\|_F&\le\|B(x_J)\|_F,\\
 \|Q\|_F&=\|\Pi(W+B(x_J))-\Pi(W)\|_F\le\|B(x_J)\|_F,\\
 \|Q\|&\le\|D-R\|+\|W'\|\le4 .
 \end{aligned}                                                   \tag{4}
$$
第一条用最近点性质，第二条用投影不增距。故在 [小半径比较](matrix-ball.md) 式 (2) 中可直接用 $A_*=4,B_*=2$。按原提议只用三角不等式得到 $\|Q\|_F^2\le8n$ 同样足够。

## 3. 第一份平移的好事件

对实标准高斯 $g$，v14 主稿 §2.1 的矩估计给
$$
 \Pr\{\|A(g)\|>2e\sqrt{2b+q\sqrt b}\}\le d e^{-2q}.
$$
v14 的 (5) 里噪声系数写成小常数，而这里第一份噪声系数 $\tau$ 已经固定，可能很大。直接取 $q=\lceil\log(4dn)\rceil$，再增大门槛 $C_\sigma$ 即可。事实上
$$
 \frac{q\sqrt b}{n}
 \le \frac{1+\log(4d)+\log n}{\sqrt n}\sqrt{\frac b n}=o_{C_\sigma\to\infty}(1)
$$
一致成立，因为 $\log(4d)/\sqrt n\le\sqrt{13/C_\sigma}$，$b/n\le 1/n+p/n^2$，且 $n\ge C_\sigma$。因此 $2e\tau\sqrt{(2b+q\sqrt b)/n}\le1/2$，从而 $\Pr(\mathcal E^c)\le 1/n$。

实际还可以得到指数小失败率。$g\mapsto \|\tau A(g)/\sqrt n\|$ 为 $\tau/\sqrt n$-Lipschitz，且中位数至多 $1/2$。记这函数为 $a$，取独立实标准高斯 $g,g'$ 沿 $g\cos t+g'\sin t$ 旋转。对导数积分用 Jensen，因位置与速度独立，得
$$
 \mathbb E e^{u(a(g)-a(g'))}\le e^{\pi^2u^2\tau^2/(8n)}.
$$
限制到 $a(g')\le1/2$ 再优化，给 $\Pr(\mathcal E^c)\le2e^{-n/(2\pi^2\tau^2)}$。非光滑时可先卷积平滑后取极限。以下即使用 $1/n$ 也能完成 (1)。

## 4. 三个辅助实验

在好事件固定 $Y_1$，取三组独立的 $n$ 列实高斯样本，三种协方差为
$$
 V_1=I+\gamma R,\qquad V_2=I+\gamma Q,\qquad V_3=I+\gamma W'. \tag{5}
$$
取 $\gamma\le1/32$ 即均正定。第三组的协方差在所有预备值上都正定且已知。三组逐列相加除以 $\sqrt3$，协方差由 (3) 为 $I+\alpha D$，再左乘 $C_*^{1/2}$ 即得 $T'_{SS}$ 的样本。$a=0$ 的直接取法无需逆白化。

将原近最优规则减去 $T_*$，投影至半径 $R_0=r\sqrt d$ 的 Frobenius 球，目标 $v=\alpha sE(x)$ 也在球内。条件于 $Y_1$，合成数据的分布正是 $T'$ 的原实验，因此风险至多 $2\mathcal M_S(n)$。积分掉已知的第三组只会减小风险。这里只需要固定预备值时的独立性。三种协方差对 $Y_1$ 有共同依赖并不影响此结论。

### 4.1 第一块只需低负载核

对当前任意有界规则 $f$，先固定它的其他输入。条件于 $Y_1$，
$$
 Y_{2,I}-Y_{1,I}=x_I-Y_{1,I}+\tau g_I/\sqrt n
$$
是以残差坐标为均值的平移，线性映射仍是 $A$。取独立 $g'_I$，置
$$
 L=\gamma A(Y_{2,I}-Y_{1,I}+i\tau g'_I/\sqrt n).
$$
$\|L\|\le1/8$ 时输出 $f$ 在复协方差 $I+L$ 下的积分均值的实部，否则输出零。复积分在该球内存在，常数保持。**这里不检验 $\mathcal E$，也不用知道 $R$。**

分析时相对于 $V_1$ 白化，取系数 $B_h=V_1^{-1/2}A_hV_1^{-1/2}/2$，复噪声 $z=2\gamma\tau(g_I+ig'_I)/\sqrt n$。$\|V_1^{-1/2}/\sqrt2\|\le1$，所以 Frobenius 收缩及平方和上界 $b$ 仍成立。接受时
$$
 \|B(z)\|=\|V_1^{-1/2}(L-\gamma R)V_1^{-1/2}\|
 \le\frac{1/8+\gamma}{1-\gamma}\le 5/31<1/4 .
$$
用 $m=\lceil n/2\rceil$ 列复高斯设计，由 v14 主稿 (4) 得 [似然核稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) 式 (2) 的好事件。实际使用的是该稿 §2 的条件性核界，并不需额外的 $b\log^2 d$ 样本门槛。取 $2\gamma\tau$ 充分小，将核界用于 $f-v$，接受部分的未归一化风险至多 $C\mathbb E_{V_1}\|f-v\|^2$。奇数样本时附加一列只用于积分，规则忽略该列。

对实、虚部各用第 3 节的尾界，除去 $O(e^{-c_\sigma n})$ 概率，二者经 $\tau A/\sqrt n$ 后算子范数各不超过一。故 $\|L\|\le3\gamma<1/8$，并得到
$$
 \mathbb E\|\widehat f_1-v\|^2\le C\mathbb E_{V_1}\|f-v\|^2+
                 Ce^{-c_\sigma n}R_0^2.                           \tag{6}
$$
将输出投回球后交给下一步。此核从未要求 $\|R\|_F^2=O(n)$。

### 4.2 第二块是已知仿射平移

取第三份平移，构造
$$
 Y_Q=B(Y_{3,J})+W-W'+\zeta,\qquad
 \zeta\sim N(0,(\tau^2/n)(I-BB^*)).
$$
协方差在对称矩阵空间的 Frobenius 正交坐标中定义。$B$ 收缩，故可补入这样的独立噪声。给定 $Y_1$，$Y_Q$ 恰是 $Q$ 加各正交坐标方差 $\tau^2/n$ 的标准平移，且独立于上一块使用的第二份观测及辅助随机性。

在 [小半径矩阵比较](matrix-ball.md) 式 (2) 中以 $x=X=Q$，映射取恒等，噪声系数 $\tau$，协方差参数取 **$\gamma=3\alpha$**。由 (4) 取两个半径 $4,2$，先定 $\tau$ 后将 $\gamma$ 选得足够小，可同时满足 §4.1 的约束。对固定其余输入的有界规则，
$$
 \mathbb E\|\widehat f_2-v\|^2\le C\mathbb E_{V_2}\|f-v\|^2.     \tag{7}
$$
平移的已知偏置 $W-W'$ 不用单独满足算子半径条件。只有整块 $Q$ 要求这两个半径。若 $I$ 或 $J$ 为空，保留公式并把对应映射视为零即可。

## 5. 统一规则和坏事件

依次固定其余输入用 (6)、(7)，每次投影回半径 $R_0$ 的球并按其余输入积分。给定好预备值，所得风险至多 $C_\sigma(\mathcal M_S+e^{-c_\sigma n}R_0^2)$。原样本规则、各步截断、投影和高斯积分均可取为 Borel 函数。第一块的接受区域和第二块在单位点构造的有限多项式对任意预备值都可计算。即使坏预备值导致 (5) 的前两个矩阵不正定，实际构造也不需要抽取这两组的真实数据。第三组由 $W'$ 的全局范数界保证始终合法。这一点是把条件性分析变成同一个全局规则的关键。

坏事件上的投影损失至多 $4R_0^2$，积分后仍是上述同阶界。除以 $\alpha s$ 再加回 $T_0$，由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md)
$$
 \mathcal M_S(n)\gtrsim d\min(r^2,d^2/(np^2))\ge dr^2/n .
$$
故可以吸收余项，$\alpha$ 为固定小常数，$s\asymp\eta$，得到 (1)。各辅助变量最终按原平移数据作条件期望即可消除。

## 6. 范围和压力测试

**常数倍的点数范围。** 固定 $K_0$，若只假设 $p\le K_0 n^2$，可改取 $I=\{h:m_h>L_0 n\}$，其中 $L_0$ 为足够大的固定常数。此时 $b/n\le1/n+K_0/L_0$，(2) 的上界改为 $2L_0 nr^2$。先给定 $\sigma,K_0$，再取 $L_0$，随后定 $\alpha$，大 $n$ 时证明相同。小 $n$ 可用中心估计及 v14 定理 2 吸收。更一般地，若只知某个 $I$ 的规范化平方和为 $\le c_\sigma n$、$J$ 上 $m_h\le L_0 n$，且有足够的 $\log^2(4d)$ 样本，同样成立。

**投影确会触发的例子。** 取 $a=0,r=1$，$d=p=3n$ 的完整区间，$D$ 的非零滞后为 $\delta_0=-0.95/3,\ \delta_n=\delta_{2n}=1.90/3$。按模 $n$ 重排，每块都是 $0.95(2\mathbf1\mathbf1^\top/3-I_3)$，所以 $\|D\|=0.95$ 且 $I+D\succ0$。滞后 $0,n$ 属于 $I$，滞后 $2n$ 属于 $J$。$A(x_I)$ 的最小特征值为 $-0.95(1+2\sqrt2)/3$，其绝对值大于一。取预备误差 $W-A(x_I)=-0.9 I$，满足好事件且 $\|W\|>2$，故投影确实改变 $W$。附近开集同样如此。这个例子说明不能忽略投影或假设遮罩保留原算子范数。

**数值复核。** 用 NumPy 2.4.4、随机种子 20261217 在 240 组小矩阵上检验一般 $a,r$ 下的白化、分组和重组恒等式。$d=8,\ldots,22$，$n=1,\ldots,8$，$a$ 取 $-1/2,0,1/2,0.3$，$r$ 取 $0.001,0.2,0.8,1$，其中 233 组两个分量都非空。重组后与预期协方差的最大算子误差小于 $1.45\times10^{-14}$，(4) 的不增距平方残差最大正偏差小于 $1.78\times10^{-15}$。这些随机测试未触发投影，故另给上面的显式例子。数值复核只检验代数，不验证统计风险定理。
