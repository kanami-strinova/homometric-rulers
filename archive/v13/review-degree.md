# 低次估计的复核与加强

2026 年 12 月 17 日。独立推导草案，尚未经过人类同行评审、形式化验证或专门查新。复核的公开文件为 [v12 单路径](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/low-degree.md)、[v12 多路径](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/degree-log.md)、[v11 四段稿](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v11/four-regimes.tex)，SHA-256 前缀依次为 629AFBABB669、300898408D85、E632BA209A2C。

## 先说结论

两份已公开的次数下界可以保留。原稿没有说对数次数足够。下面的新推导给出否定答案，至少在平台的左端，即便允许任意固定倍的最优风险，原始样本多项式仍须有
$$
 D=\Omega(q L)=\Omega(\log d\,\log\log d).
$$
因此整个区间不能统一用 $O(\log d)$ 次数达到常数倍最优。更强下界的关键在于，风险很小会同时压低很多阶导数。旧下界只用了一阶。

还可以在一类附加约束下做出匹配这个新下界的多项式。附加约束限制了例外频率以外的干扰，原模型没有该限制。本文末尾给出反例，说明为什么不能直接把这个上界推广到原模型。原模型的匹配充分次数仍待确定。第五节还给出另一条不限制次数的结论。若每个例外滞后的估计只能用固定数量的标记，即便允许任意非线性规则，也会损失整个对数因子。

## 一、已公开两篇的条件复核

沿用 v11 模型。$S$ 是完整尺，观测为 $n$ 个独立的中心实高斯向量，协方差为 $T(t)_{SS}$。$T_0$ 主对角为 1，第一副对角为 $a$，$|a|\le1/2$。$0<r\le1$，$T(t)\succ0$ 且 $\|T(t)-T_0\|_{\rm op}\le r$。$H_h$ 是对称滞后矩阵，$H_0=I$。$T_*=T_0+rI/2$，$b=\lambda_{\min}((T_*)_{SS})$。风险 $R$ 是最坏情形下的平方 Frobenius 风险。投影到实对称 Toeplitz 线性空间后，各坐标平方误差的权为 $\omega_h=(2-\mathbf1_{h=0})(d-h)$。

1. 单路径的 $|z|\le r/8$ 留出了内点余量。令 $g$ 为坐标期望减去真值，$g((r/8)\sin u)$ 的三角次数至多 $m$。原点求导给出 $\sqrt{\omega_h}|g'(0)|\le8m\sqrt R/r$。基点处得分方差至多 $nm_h/b^2$，这里 $\|(H_h)_{SS}\|_F^2=(2-\mathbf1_{h=0})m_h$，零滞后也包括在内。将两项在权 $\omega_h u_h$ 下用二范数三角不等式合并，恰得 $G(r/m)/(8+b^{-1})^2$。上界中 v11 的仿射收缩同时属于所列各类。
2. 多路径的插值节点因 $N$ 为奇数而避开了零。节点多项式为偶函数，$L_j'(0)$ 交替变号，与 $T_N$ 配对即得总变差 $N$。窗的次数至多 $2m$，乘积的次数至多 $3m\le N$。$|x|W(x)\le1/M$，概率剩余量放零可行。最小奇数的取法在 $m=1,2$ 时分别有 $N=3,7$，仍满足 $N\le4m$。
3. 偏差的共同中心用 $\xi_h=1$ 恢复，方差的共同中心用 $\xi_h=0$ 恢复。$E_h$ 排除了第 $h$ 个标记和偏移，两个等式有各自所需的独立性。偏差有贡献即 $\|\theta\|_1\le 2s$，方差有贡献即 $\|\theta\|_1\le s$，其中 $s=r/16$ 是旧稿记号。对每个共同随机向量，风险只须计一次。前者有 $V\succeq T_*/2$，后者得分方差至多 $4nm_h/b^2$。代回旧稿可取
$$
 \frac34\sum_h\omega_h u_h\le(128+4/(\sqrt3 b))^2R .
$$
此处必须保留多中心的均值假设。只有穿过一个基点的多项式条件不足以支撑这段证明。
4. v11 中的例外集 $E$ 有 $K=\lceil q^{5/2}\rceil$ 项，$m_e=1$，$\omega_e\ge d/2$，$L=\log(2K)$，$\log d\asymp q$。任何同差实现的连续段至多长三，所以 $b\ge b_0=1-1/\sqrt2$。这来自 $p_S(-b')=0$ 或反射后成立，其中 $b'+(b')^3=1$。若缺 $z$ 或 $z^3$，剩余高奇次项至多 $(b')^5/(1-(b')^2)<(b')^3$，无法抵消常数项。逐块消去 $1+z+z^3$ 后得到所需连续段限制。将 $u_e=\min(1/n,r^2/(Km))$ 代入旧多路径式只需 $m\le K$。比较最优风险时只用 v11 的上界方向，故不必另加最优估计量存在性假设。

## 二、新下界

以下重设 $s$ 为无量纲参数，$u=nr^2$。令 $A\ge1$ 为固定常数。对充分大的 $q$，若
$$
 s_0(A)\le s\le q,\qquad s^2L\le u\le K,\qquad R\le A d r^2/s,
$$
且投影后各坐标的均值沿自身方向每条可行线段都是至多 $m\ge1$ 次多项式，则
$$
 \boxed{\displaystyle
 m\ \gtrsim_A\ \frac{sL}{\log(e+u/(s^2L))}.}               \tag{1}
$$
这里对数内的 $e$ 表示自然常数。只要对 $T_*+\sum_{h\in E}\theta_h H_h$、$\|\theta\|_1\le r/8$ 这一个子模型有相同风险和多项式条件，证明也成立。原始样本总次数 $D$ 可以取 $m=\max(1,\lfloor D/2\rfloor)$，因为中心实高斯的奇阶矩为零，偶阶矩是协方差元的多项式，其次数为矩阶数的一半。

在平台 $q^2L\le u\le K$ 取 $s=q$。若 $u\asymp q^2L$，式 (1) 给出 $D\gtrsim_A qL$。若 $u/(q^2L)=q^{o(1)}$，仍有 $D/q\to\infty$。若 $u=K$，新式只给出 $\Omega_A(q)$。在第二段 $s=\sqrt{u/L}\le q$ 且 $s$ 足够大时，式 (1) 给出 $D\gtrsim_A \sqrt{uL}$。这些都是次数的必要条件，不涉及运行时间的下界。

### 1. 用同一个多项式控制偏差和二阶矩

置 $\tau=r/s$，$H=s/16$，取 $a_1=10^4 A$，令 $s_0(A)$ 足够大使 $H\ge16a_1$。以 $\nu$ 表示一个各占一半的混合分布。一半是 $a_1$ 处的点质量，另一半在 $[-H,H]$ 上的密度正比于 $(1+z^2)^{-2}$。于是 $\mathbb E_\nu|Z|\le a_1+2$。对 $h\in E$ 独立抽取 $Z_h\sim\nu$ 和成功概率 $p=s/(256a_1K)$ 的 Bernoulli 标记 $\xi_h$，令
$$
 \theta_h=\tau\xi_h Z_h,\qquad
 B_h=\left\{\sum_{j\ne h}|\theta_j|\le r/16\right\},\qquad
 M_0=\sum_h\Pr(B_h)\ge3K/4 .
$$
末式来自 $\mathbb E\|\theta\|_1\le r/64$。$B_h$ 成立时，固定其余坐标，将第 $h$ 项替换为 $\tau z$，$|z|\le H$。整条线都满足 $\|\theta\|_1\le r/8$，故全矩阵支配 $T_0+rI/4$，观测子矩阵支配 $b_0 I$。

用 $\mu$ 表示对 $h$ 及其余坐标按 $M_0^{-1}\sum_h\mathbf1_{B_h}\,d\Pr$ 取平均。在上述直线上，记 $\mathbb E_z$ 为给定 $h$ 和其余坐标后的样本期望。例外滞后在 $T_*$ 处的真值均为零。定义
$$
 F(z)=\mathbb E_\mu\mathbb E_z[\widehat t_h/\tau].
$$
这是次数至多 $m$ 的实多项式，可先在 $m+1$ 个不同点上平均再插值。由 Jensen 不等式和 $\xi_h=1$ 的共同向量，
$$
 \int |F(z)-z|^2\,d\nu(z)
 \le\frac{2R}{d\tau^2 p M_0}\le 700 A a_1 .                 \tag{2}
$$
确切地说，右端分子来自对同一个 $\theta$ 求和
$\sum_h\mathbf1_{B_h}\xi_h\mathbb E_\theta|\widehat t_h-\theta_h|^2\le2R/d$。
只要有项非零，$\theta$ 就可行。因点质量为 $1/2$，$F(a_1)\ge a_1/2$。连续部分给出
$$
 \int_{-H}^H\frac{|F(z)|^2}{(1+z^2)^2}\,dz\le C_A .        \tag{3}
$$
这次改用 $\xi_h=0$ 的共同向量，得到
$$
 \mathbb E_\mu\mathbb E_0 |\widehat t_h/\tau|^2
 \le \frac{2R}{d\tau^2(1-p)M_0}\le4As/K .                  \tag{4}
$$
式 (4) 也控制常数项，后面不用另设无偏假定。

### 2. 高斯似然比同时限制低阶 Taylor 系数

固定 $\mu$ 的一个中心，记 $V$ 为 $z=0$ 时的观测协方差，$C=V^{-1/2}(H_h)_{SS}V^{-1/2}$。因 $m_h=1$ 且 $h>0$，矩阵 $C$ 的秩为二，两个非零特征值 $\lambda_1,\lambda_2$ 均满足 $|\lambda_i|\le b_0^{-1}$。记 $L_z$ 为相对 $z=0$ 的 $n$ 样本联合似然比。对白化后的高斯密度逐个特征方向积分，在零附近有
$$
 \mathbb E_0 L_z L_w
  =\prod_{i=1}^2 (1-\tau^2 zw \lambda_i^2)^{-n/2}.
$$
单个标准正态方向的因子来自
$(1+x)(1+y)(1-x/(1+x)-y/(1+y))=1-xy$。
固定阶求导可在积分内进行，因为在足够小的邻域，任意固定阶的导数均受多项式乘 $\exp(\epsilon\|X\|^2)$ 控制，白化后可取 $\epsilon<1/4$。比较 $z^jw^j$ 系数得到
$$
 \mathbb E_0|[z^j]L_z|^2
 \le \binom{n+j-1}{j}(\tau/b_0)^{2j}.
$$
这里 $[z^j]$ 取通常 Taylor 系数，已经除了 $j!$。对 $\mathbb E_0[(\widehat t_h/\tau)L_z]$ 取系数，再在共同的 $\mu$ 和样本上用柯西不等式。式 (4) 给出
$$
 |[z^j]F|\le 2\sqrt{As/K}\,\binom{n+j-1}{j}^{1/2}(\tau/b_0)^j.     \tag{5}
$$
先对每个固定中心取系数再平均合法，因为均值多项式的每个系数都是在同一组 $m+1$ 个点上取值的固定线性组合。

设 $v=n\tau^2=u/s^2\ge L$，$D_0=\log(e+v/L)$，取 $J=\lfloor\delta L/D_0\rfloor$，其中 $0<\delta<1$ 只依赖 $A$。若 $1\le j\le J$，则 $j\le n$，式 (5) 右端乘以 $a_1^j$ 至多
$2\sqrt{As/K}(C_Av/j)^{j/2}$。取 $C_A\ge e$，指数 $x\log(C_A v/x)$ 在 $0<x\le L$ 上递增。又
$$
 \log(C_A v D_0/(\delta L))\le (\log(C_A/\delta)+2) D_0 .
$$
因 $s\le q$，$\sqrt{s/K}\le C e^{-3L/10}$，取 $\delta$ 足够小后即有
$$
 \sum_{j=0}^J |[z^j]F|a_1^j
 \le 2\sqrt{As/K}(J+1)
 \exp\left(\frac{\delta L}{2}[\log(C_A/\delta)+2]\right)=o(1).    \tag{6}
$$

### 3. 局部二阶矩排除高阶项的弥补

直接用整条线上偏差的最大值会留下随 $s$ 增长的因子。式 (3) 允许使用一个有界的多项式窗。令 $M$ 为不小于 $H/(4a_1)$ 的最小奇数，定义
$$
 W_M(x)=\left[\frac{\sin(M\arcsin x)}{Mx}\right]^2,\qquad
 B(z)=(1-(z/H)^2)W_M(z/H),\qquad G_1(z)=B(z)F(z),
$$
其中 $W_M(0)=1$。$W_M$ 为 $2(M-1)$ 次多项式。在 $[-1,1]$ 上，
$0\le W_M(x)\le\min(1,(M|x|)^{-2})$。取 $H\ge16a_1$，有 $H/(4a_1)\le M\le3H/(8a_1)$，故 $M\arcsin(a_1/H)\le3/4$，$B(a_1)\ge1/2$。在复圆盘 $|z|\le2a_1$ 内，$|\arcsin(z/H)|\le2|z|/H$，由正弦的幂级数及可去奇点知 $|B(z)|\le C$。于是柯西系数界给出
$\sum_{j\ge0}|[z^j]B|a_1^j\le 2C$，结合 (6) 可知 $G_1$ 的零至 $J$ 阶在 $a_1$ 的绝对贡献之和为 $o(1)$。

$Q(x)=G_1(H\sin x)$ 是次数至多 $N=m+2M$ 的三角多项式。由变量代换和 (3)，
$$
 \begin{aligned}
 \frac1{2\pi}\int_0^{2\pi}|Q(x)|^2\,dx
 &=\frac1{\pi H}\int_{-H}^H
 (1-(z/H)^2)^{3/2}W_M(z/H)^2|F(z)|^2\,dz\\
 &\le C_A/H ,
 \end{aligned}
$$
因为 $W_M(z/H)^2\le\min(1,(4a_1/|z|)^4)\le C_A(1+z^2)^{-2}$。对 $|z|\le2a_1$，代 $x=\arcsin(z/H)$，由 Fourier 级数、柯西不等式和 Parseval 等式，
$$
 |G_1(z)|\le C_A\sqrt{(2N+1)/H}\,\exp(4a_1 N/H)
 \le C'_A\sqrt{1+m/s}\,\exp(C'_A m/s).
$$
再用柯西系数界，得到
$$
 a_1/4\le |G_1(a_1)|\le o(1)+
 2^{-J} C'_A\sqrt{1+m/s}\,\exp(C'_A m/s).                    \tag{7}
$$
当 $J$ 大于仅依赖 $A$ 的常数，式 (7) 强迫 $m\gtrsim_A sJ$。当 $J$ 较小时，$L/D_0=O_A(1)$。此时旧多路径式 (5) 的 $R/d\gtrsim\min(K/n,r^2/m)$ 和 $u\le K$ 给出 $m\gtrsim_A s$，$m>K$ 时直接成立。若只在上文子模型控制风险，旧式证明把随机坐标限于 $E$ 即可，全部有效点仍有 $\|\theta\|_1\le r/8$。两种情况合并即 (1)。

## 三、附加条件下的匹配上界

记 $t^{(0)}$ 为 $T_0$ 的第一列。沿用 v11 第 4 节的滤波余项 $N_y$ 以及 $P_y$。以下额外假设
$$
 \|N_{t-t^{(0)}}\|_\infty\le C_0r,                              \tag{8}
$$
其中 $C_0$ 为固定常数。这包括上述仅扰动例外坐标且对角统一加 $r/2$ 的子模型。由 v11 滤波式，$\|P_{t-t^{(0)}}\|_\infty\le (3+C_0)r$。对 $z_j=(1-e_j/d)t_{e_j}$ 用频率引理 (F1)，并用 $1-e_j/d\ge1/4$。以 $I$ 表示 $|z_j|$ 前 $q$ 项的下标，则
$$
 \sum_{j\in I}|t_{e_j}|\le C r,\qquad
 \sum_{j\notin I}t_{e_j}^2\le C r^2/q.
$$
所以对 $s\le q$，
$$
 \sum_{h\in E}\min(t_h^2,r^2/s^2)\le C r^2/s .                   \tag{9}
$$
实际构造只需 (9)，常数可以依赖 $C_0$。

取 $s^2 L\le u\le K$，记 $v=u/s^2$、$D_0=\log(e+v/L)$。取 $p$ 为不小于 $4L/D_0$ 的最小奇数，$M$ 为不小于 $c s$ 的最小奇数，$c>0$ 为足够小的绝对常数。只需讨论 $s\ge s_0$，否则输出 $T_0$ 即可。特别地 $M\le2cs$，$p\le8L/D_0$。定义
$$
 \Phi_p(w)=\sum_{j=(p+1)/2}^p\binom{p}{j}w^j(1-w)^{p-j},
 \qquad P(y)=y\,\Phi_p\!\left(1-W_M(y/(2r))\right).
$$
在每个例外坐标，用样本乘积均值 $Y=\tilde t_h$ 代入 $P$。其他坐标仍用原均值。原始样本总次数至多 $2+4(M-1)p=O(sL/D_0)$。以下核实无界高斯数据不会使这个构造的方差失控。

在 $|x|\le1$ 上，$1-W_M(x)\le C M^2 x^2$。当 $M|x|\le1$ 时用 $\sin t/t\ge1-t^2/6$ 和 $|x|\le|\arcsin x|\le\pi |x|/2$ 即得，其余情形显然。又 $0\le w\le1$ 时，$\Phi_p(w)\le 2^p w^{(p+1)/2}$ 且 $1-\Phi_p(1-w)=\Phi_p(w)$。因此在 $|y|\le2r$，
$$
 |P(y)|\le |y|\min\{1,(C M|y|/r)^{p+1}\},\qquad
 |P(y)-y|\le C r/M .                                           \tag{10}
$$
第二式在 $|y|\le8r/M$ 直接成立，另一区间用 $4 W_M(y/(2r))\le16r^2/(M^2 y^2)\le1$ 代入即可。

固定例外滞后，记 $t=t_h$，$|t|\le r$，$\zeta=Y-t$。v11 式 (4) 的指数尾界积分给出
$\|\zeta\|_k\le C\sqrt{k/n}$，$1\le k\le n$。记 $\mathcal A=\{|Y|\le2r\}$。由 (10) 的第二式，$\mathbb E[\mathbf1_{\mathcal A}|P(Y)-t|^2]\lesssim r^2/s^2+1/n\lesssim r^2/s^2$。另外，$|\zeta|\le |t|$ 时 $|Y|\le2|t|$，否则 $|Y|\le2|\zeta|$。分开用 (10) 的第一式和 $2p+4$ 阶矩，可得
$$
 \mathbb E[\mathbf1_{\mathcal A}|P(Y)-t|^2]
 \le C t^2+\frac{C p}{n}\left(\frac{C M^2 p}{u}\right)^{p+1}.
$$
因为 $C M^2 p/u\le C' c^2 /[(v/L)D_0]$，可令 $c$ 充分小使其至多 $1/(e+v/L)=\exp(-D_0)$，故括号的幂至多 $\exp(-4L)$。两式取小即得到所需的截断平方损失和余项。

在 $\mathcal A^c$ 上，$|\zeta|>r$，$|Y|\le 2|\zeta|$。奇数 $M$ 给出多项式恒等式 $W_M(x)=T_M(x)^2/(Mx)^2$，其中 $T_M$ 是 Chebyshev 多项式。$|x|>1$ 时 $|T_M(x)|\le (2|x|)^M$。再用 $|\Phi_p(w)|\le(|w|+|1-w|)^p$，得到
$$
 |P(Y)|\le 2|\zeta|(C|\zeta|/r)^{2Mp}.
$$
因 $Mp/u\lesssim 1/s$，取 $s_0$ 足够大，使 $8Mp+4\le n$，并使下式括号不超过一。由柯西不等式、矩界及 $\Pr(\mathcal A^c)\le 2\exp(-c_1u)$，
$$
 \mathbb E[\mathbf1_{\mathcal A^c}|P(Y)|^2]
 \le\frac{C Mp}{n}\left(\frac{C Mp}{u}\right)^{4Mp}\exp(-c_1u/2)
 \le C r^2\exp(-c_1u/2).
$$
真值项也满足同样量级。因为 $u\ge s^2L$，$s\ge s_0$，这些余项在 $K$ 个例外坐标求和后仍为 $O(r^2/s)$。结合 (9)，并加上 v11 非例外项的 $O(dL/n)$，得到
$$
 R\lesssim_{C_0} d r^2/s,qquad D\lesssim sL/D_0 .              \tag{11}
$$
在上述仅扰动例外坐标的子模型，非例外项可直接输出已知真值，此时只需 $\sum_{h\in E}|t_h|\le r/8$ 即得 (9)。即使完全不用频率引理，该子模型的充分和必要次数也已匹配。取 $s=\min(q,\sqrt{u/L})$ 且 $s$ 充分大，在满足 (8) 的整个受限模型中，v11 的两组检验仍全部有效，因其中 $N_{t-t^{(0)}}=0$。故该受限模型的最优风险确实与 $dr^2/s$ 同阶。

## 四、原模型为什么不能直接使用式 (8)

以下只须在 v11 允许的构造中选一组频率。可同时要求 $b_i+b_j=b_k+b_l$ 仅在两边无序下标对相同的情况下成立。随机独立均匀选频率时，每个非平凡等式固定其余变量后至多决定一个取值，故排除它们至多额外损失 $O(K^4/W)=o(1)$ 的概率。原稿取频率成功的概率趋近于一，二者可兼得。

令 $c_j=1-e_j/d\in[1/4,1]$，$f(x)=\sum_j c_j\cos(e_j x)$。下文用圆周归一化积分。正交性给出 $\|f\|_2^2\asymp K$。频率 $e_j$ 全在同一个窄带，三个正频率的和不可能等于一个正频率。所以四次矩展开中，只有两正两负且无序对相同的项有贡献，$\|f\|_4^4=O(K^2)$。Hölder 不等式给出 $\|f\|_1\ge \|f\|_2^3/\|f\|_4^2\gtrsim\sqrt K$。

取 $g=\operatorname{sgn} f$，令 $y_h=\int g(x)\cos(hx)\,dx/(2\pi)$。因 $g$ 实偶且 $|g|\le1$，将 $T(y)$ 的二次型写成 $g$ 乘模平方的积分即得 $\|T(y)\|_{\rm op}\le1$。于是
$$
 T=T_0+rI/2+(r/4)T(y)
$$
是原模型可行真值。以 $t$ 表示其第一列，则
$$
 P_{t-t^{(0)}}(0)=\frac r4\sum_j c_j y_{e_j}
 =\frac r4\|f\|_1\gtrsim r\sqrt K .
$$
v11 滤波式只保证 $\|e^{3ix}P_{t-t^{(0)}}+N_{t-t^{(0)}}\|_\infty\le3r$，所以这个例子恰有 $\|N_{t-t^{(0)}}\|_\infty\gtrsim r\sqrt K$。甚至 (9) 在 $s=q$ 时也可失效。确实，例外坐标绝对值和至少 $c r\sqrt K$，而第一列平方和给出 $\sum_{h\in E} t_h^2\le r^2$。绝对值大于 $r/q$ 的坐标至多 $q^2$ 个，绝对值和至多 $qr=o(r\sqrt K)$。其余坐标由柯西不等式知平方和至少 $c'r^2$。所以不能以在原模型中直接成立的名义引用 (8) 或 (9)。

事实上，第三节构造的逐项多项式在这个例子上的风险至少为 $c d r^2$。取 $s=q$，固定充分小的 $\epsilon>0$，令 $J_*=\{h\in E: |t_h|\le\epsilon r/q\}$。如上，去掉的坐标绝对值和至多 $qr/\epsilon=o(r\sqrt K)$，所以 $\sum_{h\in J_*}t_h^2\gtrsim r^2$。对这些小坐标，在 $|\zeta|\le |t_h|$ 上由 (10) 可令 $|P(Y)|\le |t_h|/2$，只需让 $\epsilon$ 足够小。在 $|\zeta|>|t_h|$ 上，第三节原有的高阶矩和尾界直接给出 $\sum_{h\in J_*}\mathbb E[\mathbf1_{\{|\zeta|>|t_h|\}} |P(Y)|^2]=o(r^2)$。因此
$$
 \sum_{h\in J_*}\mathbb E|P(Y)-t_h|^2
 \ge \tfrac12\sum_{h\in J_*}t_h^2-\sum_{h\in J_*}\mathbb E|P(Y)|^2
 \gtrsim r^2 ,
$$
乘以最小权重 $d/2$ 即得。这说明构造本身也不能原样照搬。

## 五、每个距离只用少数标记时，即便任意非线性也会受损

回到原模型。给每个 $h\in E$ 预先指定 $U_h\subseteq S$，$|U_h|\le k$。假定投影后该坐标的估计只用 $n$ 次观测在 $U_h$ 上的条目和独立于数据及真值的随机数。各 $U_h$ 可以不同，彼此可以重叠。其他输出坐标不限。记
$$
 B_*=\max_{m\in\mathbb Z\setminus\{0\}}
 \#\{(i,j,\sigma,\sigma'): \sigma e_i+\sigma'e_j=m,\
  1\le i,j\le K,\ \sigma,\sigma'\in\{-1,1\}\}.
$$
对任一 v11 频率选择，$B_*\le 2K$。若按第四节选取两两和唯一的频率，则 $B_*\le2$。因为正正、负负与一正一负三个范围不相交，且非零差相等可化为两两和相等。以下证明
$$
 \boxed{\displaystyle R/d\ \gtrsim\
  \min\left\{r^2,\frac{K/n}{1+B_* k^2/K^2}\right\}.}             \tag{12}
$$
因此对全部 v11 频率选择，$2\le k\le\sqrt K$ 时，此类规则的最优风险与 $d\min(r^2,K/n)$ 同阶。第四节的选频则允许 $2\le k\le K$ 仍得同样结论。这里允许自行预选标记，上界可选输出中心或每个例外距离只用其唯一一对样本做乘积平均，非例外距离用原样本均值。在 $q^2L\le u\le K$ 上，这两种情形都损失整个对数因子。若要达到 $A d r^2/q$，必须有
$$
 k\gtrsim_A\frac K{\sqrt{B_*}}\sqrt{Kq/u}.
$$
特别在第四节选频且 $u\asymp q^2L$ 时，必须 $k\gtrsim_A q^{13/4}/\sqrt L$。这只约束每个输出所依赖的预先固定的标记数，不能据此限制事后按数据选择的标记或一般计算时间。

### 1. 同一先验下逐个翻转隐藏变量

取独立标准正态 $G_j$ 为辅助随机数，令
$$
 X(x)=K^{-1/2}\sum_jG_j\cos(e_j x),\quad g(x)=\sin X(x),\quad
 y_l=\int g(x)\cos(lx)\,\frac{dx}{2\pi}.
$$
积分取一周。由 $|g|\le1$ 和实偶性，$\|T(y)\|_{\rm op}\le1$。取
$$
 T(G)=T_*+\lambda T(y),\qquad
 \lambda=c\min\left(r,\sqrt{\frac{K/n}{1+B_* k^2/K^2}}\right),
$$
其中 $c>0$ 是充分小的绝对常数。扰动范数至多 $r/4$，故所有参数均可行，在观测子集上的特征值下界均为 $b_0$。给定 $h=e_j$，令 $G^{(j)}$ 只翻转 $G_j$ 的符号。记 $d_l=y_l(G)-y_l(G^{(j)})$，下文省去 $j$ 的依赖。目标是
$$
 \mathbb E d_h^2\gtrsim 1/K,\qquad \mathbb E d_h^4\lesssim 1/K^2,\qquad
 \mathbb E d_l^2\lesssim B_*/K^3\quad(l\ne h,\ l\ge0).            \tag{13}
$$
前两式直接得到。标准正态积分分部给出
$$
 \mathbb E[G_j d_h]
 =2\mathbb E[G_j y_h]
 =\frac2{\sqrt K}\int\exp[-\operatorname{Var}(X(x))/2]\cos^2(h x)\,\frac{dx}{2\pi}
 \ge\frac{e^{-1/2}}{\sqrt K}.
$$
用柯西不等式即得第一式。又 $|d_h|\le 2|G_j|/\sqrt K$，因正弦函数为 利普希茨常数为 1 的函数，故第二式成立。

### 2. 其他距离的变化很小

先对 $m\ge1$ 证明
$$
 C_m=\int\cos X(x)\cos(mx)\,\frac{dx}{2\pi},\qquad
 \mathbb E C_m^2\lesssim B_*/K^2.                              \tag{14}
$$
记
$$
 V(x)=\mathbb E X(x)^2=\frac12+\frac1{2K}\sum_j\cos(2e_jx),\qquad
 C(x,z)=\mathbb E X(x)X(z)=\frac1K\sum_j\cos(e_jx)\cos(e_jz).
$$
由高斯特征函数，
$$
 \mathbb E\cos X(x)\cos X(z)=\exp[-(V(x)+V(z))/2]\cosh C(x,z).
$$
先看 $\cosh$ 的常数项。对 $m\ge1$，$\exp(-V(x)/2)$ 的第 $m$ 个 Fourier 系数绝对值至多 $C/K$。确实，将 $\exp[-(V(x)-1/2)/2]$ 展开，$t\ge1$ 次项的系数绝对值至多
$$
 \frac{4^{-t}}{t!}\Pr\left(2\sum_{a=1}^t \sigma_a e_{j_a}=m\right)
 \le \frac{4^{-t}}{2K\,t!},
$$
这里 $j_a$ 独立均匀取自 $1,\ldots,K$，$\sigma_a$ 是独立公平正负号。末步固定除第一项外的所有变量。因常数项在 $x,z$ 上分离，其对 $\mathbb E C_m^2$ 的贡献至多 $C/K^2$。

再看 $\cosh$ 的各偶数次 $i\ge2$。固定 $z$，同时展开 $\exp[-(V(x)-1/2)/2]$。每一项对 $x$ 是三角多项式。取其频率 $m$ 的 Fourier 系数的绝对值，至多为
$$
 \frac{4^{-t}}{i!\,t!}\,
 \Pr\left\{\sum_{a=1}^{i}\sigma_a e_{j_a}
      +2\sum_{a=i+1}^{i+t}\sigma_a e_{j_a}=m\right\}.
$$
这里仍用独立均匀下标和正负号。确实，各个余弦的正负频率各占一半，与 $z$ 有关的余弦及总常数因子的模均不超过一。记除去前两项后的和为 $Z$。若 $Z\ne m$，由 $B_*$ 的定义，前两项补足缺口的条件概率至多 $B_*/(4K^2)$。若 $Z=m$，前两项相消的条件概率为 $1/(2K)$，但 $\Pr(Z=m)\le1/(2K)$，因为 $m>0$ 且 $Z$ 若非空，可固定其中除一个加项之外的所有变量。因此无条件概率至多 $(B_*+1)/(4K^2)$。乘上阶乘权求和，再对 $z$ 积分即得 (14)。所有展开在实圆周上绝对一致收敛。

若 $l\ne h$，则
$$
 \partial_{G_j}y_l=\frac{C_{|l-h|}+C_{l+h}}{2\sqrt K},
 \qquad\mathbb E|\partial_{G_j}y_l|^2\lesssim B_*/K^3 .
$$
两下标均为正，这也涵盖 $l=0$。取独立标准正态 $G'_j$，仅将第 $j$ 个分量替换为 $G_j\cos t+G'_j\sin t$，得到路径 $G(t)$，$0\le t\le\pi$。两端正是 $G$ 和 $G^{(j)}$。固定 $t$ 时，速度 $\dot G_j(t)$ 是独立于 $G(t)$ 的标准正态变量。沿路径积分并用柯西不等式，
$$
 \mathbb E d_l^2\le\pi\int_0^\pi
 \mathbb E\left|\partial_{G_j}y_l(G(t))\dot G_j(t)\right|^2dt
 =\pi^2\mathbb E|\partial_{G_j}y_l|^2 .
$$
这就证明了 (13) 的最后一式。

### 3. 检验并求和

对给定 $G$，以 $\Delta_h$ 表示 $n$ 个样本仅保留 $U_h$ 后，$T(G)$ 和 $T(G^{(j)})$ 两种分布的总变差。因 $m_h=1$，至多两个矩阵元有距离 $h$。由 Pinsker 不等式、v11 的高斯相对熵上界和 (13)，
$$
 \mathbb E_G\Delta_h^2
 \le C n\lambda^2\sum_{a,b\in U_h}\mathbb E_G d_{|a-b|}^2
 \le C n\lambda^2(1/K+B_* k^2/K^3)\le Cc^2 .
$$
对每个 $h$ 按两个真坐标值中较近的一个进行二点检验，平均错误率至少 $(1-\Delta_h)/2$，错误代价至少 $\lambda^2 d_h^2/4$。即便把这一对候选参数告诉解码者，此式仍成立。因 $G^{(j)}$ 与 $G$ 同分布，取 $G$ 的平均后，两个端点的平均风险就是同一个先验下该坐标的风险。由 (13) 和柯西不等式，
$$
 \mathbb E_G[d_h^2(1-\Delta_h)]
 \ge\frac1{eK}-(\mathbb E_G d_h^4)^{1/2}(\mathbb E_G\Delta_h^2)^{1/2}
 \ge \frac1{2eK}
$$
只须 $c$ 足够小。将 $K$ 个坐标按权 $\omega_h\ge d/2$ 相加得 (12)。此处没有把不同坐标的样本假作独立，也没有对估计器施加多项式限制。

**界限。** 本文第二节的下界适用于原模型，在平台左端排除了 $O(\log d)$ 次数。第三节的充分次数只对受限模型作了证明。第四节的例子排除了一条直接推广的理由，没有排除借助非例外坐标改进多项式估计量的可能。第五节限制每个例外坐标能用哪些数据。所有这些结论均未给出一般同差尺的最优风险比下界。
