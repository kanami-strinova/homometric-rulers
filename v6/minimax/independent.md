# 同差采样尺的有限样本极小极大风险复核与新推导

2026-12-16 独立数学复核稿。本文未作 Lean 形式化。原始笔记为 Toeplitz-minimax-20261216-7ef5074d.html，SHA-256 为 5e95b76da614444db6cb9c1ee715f98a3e25ed73cb0948413155b841ca6051e9。下文的 v5 指 [增补论文固定版本](https://github.com/kanami-strinova/homometric-rulers/blob/v5/v5/paper/addendum-review.tex)。

## 结论与依赖

原笔记定理 1、2 在给出的实高斯模型下成立。二者均可独立于 v5 证明。原笔记的大样本推论以 v5 联合信息比为输入，结论成立但样本门槛偏高。

本文第 4–6 节给出新结果。在谱端 $\delta+r\le Q^{-2/5}$，对每个整数 $n\ge1$，有

$$
\boxed{\displaystyle
R_{n,r}\asymp 1+\min\{Q^{3/5},nQr^2/d\}.}
$$

这里及下文的阶结论都要求 $Q$ 充分大、整数 $d\ge Q$。上界依赖 v5 的三滞后矩形不等式，下界依赖 v5 的具体构造性质。仅把 v5 最终信息比定理当成黑箱并不足够。下文列出需要的输入，方便单独复核。整个结果是数学推导，尚未经过外部同行审稿。本文不主张优先权。

## 1. 问题与记号

$d\ge2$，$S\subseteq\{0,\ldots,d-1\}$，$k=|S|$，$m_h=|\{x\in S:x+h\in S\}|\ge1$ 对 $0\le h<d$ 都成立。$T(t)_{ij}=t_{|i-j|}$。已知实对称正定 Toeplitz 中心 $T_0$，$\|T_0\|_{\rm op}\le2$，$0<r\le1$。观察 $n\ge1$ 个独立的 $N(0,T_S)$ 向量，$T_S$ 表示主子矩阵。参数与风险为

$$
\mathcal C_r=\{T=T(t)\succ0:\|T-T_0\|_{\rm op}\le r\},\quad H=T_0+rI,\quad
\mathcal M_S=\inf_{\widehat T}\sup_{T\in\mathcal C_r}\mathbb E_T\|\widehat T-T\|_F^2.
$$

取遍可测估计器。损失可先正交投影到实对称 Toeplitz 空间，化成 $\sum_h\omega_h(\hat t_h-t_h)^2$，$\omega_0=d$，$\omega_h=2(d-h)$ 对 $h>0$。所有坐标均为未知，包括方差。记 $\Omega=\operatorname{diag}(\omega_h)$，$D_h=T(e_h)_S$，$D(x)=\sum x_h D_h$，

$$
x^\top J_S(T)x=\tfrac12\|T_S^{-1/2}D(x)T_S^{-1/2}\|_F^2,\qquad
F_S(T)=\operatorname{tr}(\Omega J_S(T)^{-1}).
$$

实高斯对数似然的方向导数为 $\tfrac12(Y^\top T_S^{-1}D(x)T_S^{-1}Y-\operatorname{tr}(T_S^{-1}D(x)))$，对标准高斯对角化计算二阶矩即得此信息矩阵。完整性与 $D_h$ 正交确保它正定。若 $X\preceq Y$ 且二者半正定，$Y\otimes Y-X\otimes X=(Y-X)\otimes Y+X\otimes(Y-X)\succeq0$。因此 $T_S\succeq cH_S$ 蕴含 $J_S(T)\preceq c^{-2}J_S(H)$，$c>0$。

以下写 $L=d/(nr^2)$，$w_h=\omega_h/d^2$，$\lambda_S=n\mathcal M_S/d^2$。对给定 $d,Q$，预算为 $k^2\le Qd$。$R_{n,r}$ 为预算内完整有序同差对 $(A,B)$ 的 $\mathcal M_A/\mathcal M_B$ 最大值，同差指所有 $m_h$ 相同。允许相同设计，在非空时 $R_{n,r}\ge1$。$R_F(H)$ 对应 $F_A(H)/F_B(H)$。

## 2. 独立复证定理 1，并保留矩阵下界

设 $C=H_S$，$q_h(Y)=Y^\top C^{-1}D_hC^{-1}Y/2$。定义 $\hat t=J_S(H)^{-1}\overline q$，横线表示样本平均。对任意 $T\in\mathcal C_r$，$\mathbb E_T q=J_S(H)t$。置 $A=C^{-1}D(x)C^{-1}$，则

$$
\operatorname{Var}_T(x^\top q)=\tfrac12\operatorname{tr}(AT_SAT_S)\le
\tfrac12\operatorname{tr}(ACAC)=x^\top J_S(H)x.
$$

由 $T_S\preceq C$ 的张量积保序即得，$A$ 可不定。于是 $\mathcal M_S\le F_S(H)/n$。在 $H$ 处等号适用于上述估计器的风险，未断言其为有限样本极小极大估计器。若要求输出属于参数集合，可投影到其闭包，再与中心作趋零比例的凸组合，故风险下确界不变。

**余弦先验的一般形式。** 任意整数 $q\ge1$，$\theta_j=(j+1/2)\pi/q$，$B_{hj}=q^{-1}\cos(h\theta_j)$，$0\le h,j<q$。$P_j=(\cos((s-t)\theta_j))_{0\le s,t<q}$ 是余弦和正弦向量各自外积之和。由有限等比和实部，$\sum_j\cos(\ell\theta_j)=\sin(\ell\pi)/(2\sin(\ell\pi/(2q)))=0$ 对 $1\le\ell<2q$ 成立。因此 $q^{-1}\sum P_j=I_q$，且积化和差给出

$$
BB^\top=\operatorname{diag}(1/q,1/(2q),\ldots,1/(2q)),\qquad
-bI_q\preceq T_q(Bu)=q^{-1}\sum_j u_jP_j\preceq bI_q
$$

对 $|u_j|\le b$ 都成立。取 $0<b<r/2$，各 $u_j$ 独立，密度 $b^{-1}\cos^2(\pi u_j/(2b))$，区间 $[-b,b]$ 外为零。密度延拓后为 $C^1$，区间内得分 $-(\pi/b)\tan(\pi u_j/(2b))$ 的均方为 $\pi^2/b^2$。坐标 $Bu$ 平移后的先验信息为 $(\pi^2/b^2)(BB^\top)^{-1}\preceq 2\pi^2 q b^{-2}I$。

先取 $q=d$，$T=H-bI+T_d(Bu)$。于是 $T_0\preceq H-2bI\preceq T\preceq H$，$T\in\mathcal C_r$，且 $T\succeq(1-2b/r)H$。联合得分 $Z$ 指参数和全部样本的联合密度对参数坐标的对数梯度。记 $K=\mathbb E ZZ^\top=n\mathbb E J_S(T)+J_\pi$，数据得分条件均值为零使交叉项消失。紧支撑先验在边界为零，且支撑上最小特征值至少 $r-2b$，故可对有界估计器按参数坐标分部积分，得 $\mathbb E[(\hat t-t)Z^\top]=I$。有限先验平均风险时先逐坐标截断，再用 $L^2$ 收敛和 Cauchy–Schwarz 去截断。若先验平均风险为无穷大，下界显然。展开 $\hat t-t-K^{-1}Z$ 的二阶矩，得到

$$
\mathcal M_S\ge\operatorname{tr}(\Omega K^{-1}),\qquad
K\preceq n(1-2b/r)^{-2}J_S(H)+2\pi^2 d b^{-2}I.
\tag{1}
$$

这里不需要估计器无偏、可微，也不需要原集合 $\mathcal C_r$ 全体一致正定。由 $\|H\|_{\rm op}\le3$，

$$
J_S(H)\succeq \tfrac1{18}\operatorname{diag}(k,2m_1,\ldots,2m_{d-1})\succeq I/9.
$$

置 $z=2b/r$，式 (1) 的右端信息矩阵至多为 $[n/(1-z)^2+(72\pi^2d/r^2)/z^2]J_S(H)$。对 $A,B'>0$，$A/(1-z)^2+B'/z^2$ 严格凸，在 $z=B'^{1/3}/(A^{1/3}+B'^{1/3})$ 取最小值 $(A^{1/3}+B'^{1/3})^3$。于是

$$
c_L=[1+(72\pi^2L)^{1/3}]^{-3}\le n\mathcal M_S/F_S(H)\le1.
\tag{2}
$$

后面用较强的矩阵形式。取 $b=r/4$，令 $U_S=4J_S(H)+32\pi^2 L I$，则

$$
\lambda_S\ge\sum_h w_h(U_S^{-1})_{hh}.
\tag{3}
$$

## 3. 大样本推论及定理 2

以下 $T_0$ 对角为 1，一阶非对角为 $a$，其余项为零，$|a|\le1/2$。有限维特征值 $1+2a\cos(j\pi/(d+1))$，$1\le j\le d$，故两端仍正定。设 $\delta=1-2|a|$，$\eta=(\delta+r)/(1+r)$。$H/(1+r)$ 有标准化谱最小值 $\eta$。由式 (2)，$c_L R_F(H)\le R_{n,r}\le c_L^{-1}R_F(H)$，所以 $L\to0$ 时比值 $R_{n,r}/R_F(H)\to1$，此点无需 v5。若 $L\le1$，$F_S(sH)=s^2F_S(H)$ 与 v5 定理 1 的第二项给出 $R_{n,r}\asymp\min(Q^{3/5},\eta^{-3/2})$。因 $c_1$ 约为 $10^{-3}$，这是阶保证。在 $\delta=0$ 时，$r=Q^{-2/5}$ 和 $Q^{-1/5}$ 分别给出 $Q^{3/5}$ 和 $Q^{3/10}$，固定 $r>0$ 则风险比有界。

**定理 2 的直接证明。** $d\ge6$。输出 $T_0$ 得 $\mathcal M_S\le dr^2$。设 $\alpha=a/(1+r)$，对 $2\le h\le\lfloor d/2\rfloor$ 置 $v=e_h+\alpha(e_{h-1}+e_{h+1})$，$X_h=m_{h-1}+m_h+m_{h+1}$。三角多项式 $2\cos(h\theta)(1+2\alpha\cos\theta)$ 生成 $T(v)$。将点态上下界乘以任意测试向量对应三角多项式模平方后积分，可得 $-2H/(1+r)\preceq T(v)\preceq2H/(1+r)$。所以 $C^{-1/2}D(v)C^{-1/2}$ 的算子范数至多 2，秩至多 $2X_h$，后者由 $D(v)$ 非零元数量可知。故 $v^\top J_S(H)v\le4X_h$，$\|v\|^2\le3/2$。矩阵 Cauchy–Schwarz 给出

$$
(U_S^{-1})_{hh}\ge\frac{1}{v^\top U_Sv}\ge\frac1{16X_h+48\pi^2L}.
$$

共有 $u=\lfloor d/2\rfloor-1$ 个指标，$d/4\le u\le d/2$，$\omega_h\ge d$，$\sum X_h\le3k(k-1)/2\le3Qd/2$。调和平均不等式及式 (3) 给出

$$
\lambda_S\ge\frac{u^2}{d(24Qd+48\pi^2Lu)}
\ge \frac1{384(Q+\pi^2L)},\qquad
R_{n,r}\le384(\pi^2+Q/L).
\tag{4}
$$

此处未用同差结构。$d=6,7$ 均满足指标界，且 $h-1\ge1$ 排除了傅里叶常数项要重算的情形。以上证明不涉及 v5 的下界构造。

## 4. 新引理：把先验限制到同一模数的滞后

整数 $1\le p\le d$，$q=\lfloor(d-1)/p\rfloor+1=\lceil d/p\rceil$，$I_p=\{0,p,\ldots,(q-1)p\}$。任取 $E\subseteq I_p$，在第 1 节的一般模型下都有

$$
\boxed{\displaystyle
\mathcal M_S\ge\sum_{h\in E}
\frac{\omega_h}{4nJ_S(H)_{hh}+32\pi^2 q/r^2}.}
\tag{5}
$$

证明时把第 2 节 $q$ 维先验嵌入 $d$ 维。只在滞后 $jp$ 填入 $(Bu)_j$，其余滞后填零，记扰动为 $E_p(u)$。将矩阵的行和列按位置模 $p$ 的余数重排，$E_p(u)$ 是若干 $T_q(Bu)$ 或其左上角 $q-1$ 阶主子矩阵的直和。各块共享同一个 $u$，故 $\|E_p(u)\|_{\rm op}\le b$。这只说明扰动分块，中心与实际协方差可以跨块相关。

限制参数为 $T=H-bI+E_p(u)$，$b=r/4$，仍在原参数集合中。只对 $I_p$ 中的 $q$ 个坐标应用式 (1) 的积分论证，其余坐标在该子模型内固定。限制后的单样本 Fisher 信息为原矩阵的主子矩阵，不用 Schur 补。保留 $E$ 内的损失项，再用 $(K^{-1})_{jj}\ge1/K_{jj}$ 就得到式 (5)。即使估计器预先知道此子模型，式 (5) 仍成立。没有以互不相容的逐坐标先验相加。

## 5. 新上界：把三滞后测试用于带先验信息的逆矩阵

对 $d\ge\max(8,Q)$、$Q\ge1$ 和非空预算类，所有 $|a|\le1/2$、$0<r\le1$、整数 $n\ge1$，有绝对常数使

$$
R_{n,r}\lesssim 1+\min\{Q^{3/5},Q/L\}.
\tag{6}
$$

只需证明 $L\le t^2$ 且 $t=Q^{1/5}$ 时 $R_{n,r}\lesssim t^3$，因为 $L\ge t^2$ 时式 (4) 已足够。固定任一同差对，分母设计为 $B$。置 $W=\sum_h\omega_h/m_h$。第 2 节的谱界给出 $n\mathcal M_A\le F_A(H)\le18W$。因此只需控制公共的 $W$。交替翻转观测符号 $Y_x\mapsto(-1)^xY_x$ 可将 $a$ 变为非正数，整个参数集合与损失等距。记边界协方差为 $\Sigma_* = T(1,-1/2,0,\ldots,0)$，则

$$
H=(1+r)((1-\eta)\Sigma_*+\eta I)\succeq \tfrac12\Sigma_*,\qquad
J_B(H)\preceq4J_B(\Sigma_*).
$$

第一步利用 $\Sigma_*\preceq2I$。令 $v_h=(U_B^{-1})_{hh}$。将正滞后按 $D\le m_h<2D$ 分组，$D=1,2,4,\ldots$。对内部滞后 $h$，令 $g,j$ 为该组紧邻的前项、后项，$x=j-g$，$\gamma=(j-h)/x$，$u=e_h-\gamma e_g-(1-\gamma)e_j$。由 v5 第 2 节式 (3) 及附录 A.2 的同一测试方向，

$$
u^\top J_B(\Sigma_*)u\le C_0\min(D^3x,Dx^3),\qquad C_0=1728\cdot48
$$

可用更大绝对常数。这里需要二次型估计，若只引用 $(J^{-1})_{hh}$ 的下界则不够。具体地，正向三条对角的矩形质量总和小于 $6D$，在各矩形分别用 $48m^3x$ 和 $48mx^3$ 两界，加上转置用平方三角不等式。由 $\|u\|^2\le2$ 和式 (3) 中 $U_B$ 的定义，

$$
v_h\ge\frac1{u^\top U_Bu}
\ge\frac1{16C_0\min(D^3x,Dx^3)+64\pi^2L}.
$$

若 $\min(D^2x,x^3)\le t^3$，因 $L\le t^2\le Dt^3$，得 $1/m_h\le(16C_0+64\pi^2)t^3v_h$。否则 $x>t$ 且 $D^2x>t^3$，置 $b_t(D)=D/((t+D)(t+2D))$，则 $1/m_h\le6x b_t(D)/t$。分别对 $D\le t$ 和 $D>t$ 用 $(t+D)(t+2D)\le6\max(t^2,D^2)$ 即可核对。

每组内部跨度之和不超过 $2d$，$w_h\le2/d$。每组两端点的代价至多 $4/(dD)$，零滞后至多 $1/d$。$\sum_D b_t(D)=1/(t+1)$ 由望远镜求和得到。合并式 (3) 与上述估计得到

$$
W/d^2\le(16C_0+64\pi^2)t^3\lambda_B+9/d+24/t^2.
$$

式 (4) 和 $L\le t^2\le Q$ 给出 $\lambda_B\ge[384(1+\pi^2)Q]^{-1}$。因 $d\ge Q=t^5$，余项可吸收到常数倍 $t^3\lambda_B$。这就证明了式 (6)。

另外，v5 第 2 节末的路径格林函数估计给出 $J_B(H)_{hh}\le2m_h\eta^{-3/2}$。具体地，归一化精度矩阵的行和不超过 $1/\eta$，由闭合步数级数得对角和单个元素的上界 $\eta^{-1/2}$，再用 $D_h$ 每行至多两个 1。代回式 (3) 得

$$
\lambda_B\ge\sum_h \frac{w_h}{8m_h\eta^{-3/2}+32\pi^2L}
\ge\frac{W/d^2}{8\eta^{-3/2}+32\pi^2L},\qquad
R_{n,r}\lesssim \eta^{-3/2}+L.
\tag{7}
$$

## 6. 谱端的全部样本量相变

**从 v5 取用的构造引理。** 固定足够大的绝对常数 $C_*$，令 $M$ 为充分大的 10 的倍数，$p=100(6M+6)$，$N=pM^4$。这里 $N$ 是 v5 第 5 节用小写 $n$ 表示的低位模板长度，与样本量 $n$ 区分。若 $\eta M^2\le1$ 且 $d\ge C_*N$，v5 第 3、5、6 节提供完整同差对 $(A,B)$ 和绝对常数 $c_0,C_1>0$，使得

1. $k^2/d\le C_*N$。
2. 存在 $E\subseteq p\mathbb N\cap[1,d/2]$，$|E|\ge c_0d/p$。对 $h\in E$，在 $A$ 中恰有 $M-2$ 对，所有涉及的端点在 $A$ 中没有距离为 1 的邻居。
3. $F_B(H)\le C_1(1+r)^2d^2/N$。

第 2 条所需的整除性来自 v5 选中式的 $p\mid a_{\rm low}$，高位增量和周期均被 $N$ 整除，且 $p\mid N$。v5 第 3 节最后两段按 $p$ 的倍数扣除干扰区间，故 $c_0$ 与 $M$ 无关，即使 $d=Q$ 也不要求高位重复数趋于无穷。第 3 条先在 $H/(1+r)$ 上使用 v5 的三角窗二次估计，再恢复尺度。若 $a>0$ 先翻转符号。

由于 $H$ 只有主对角和一阶副对角非零，对于 $h\in E$，$D_h$ 的支撑只涉及 $H_A$ 中独立的孤立坐标，故

$$
J_A(H)_{hh}=\frac{\|D_h\|_F^2}{2(1+r)^2}
=\frac{M-2}{(1+r)^2}.
$$

这里并不需要 $J_A(H)$ 对全部坐标为对角矩阵。应用式 (5)，$q\le2d/p$ 且 $\omega_h\ge d$，即得

$$
\mathcal M_A\ge\frac{c_0d^2}{4npM+64\pi^2d/r^2},\qquad
\mathcal M_B\le\frac{4C_1d^2}{nN}.
$$

因此 $R_{n,r}\gtrsim N/(pM+L)$。取 $T=\min(Q^{1/5},\eta^{-1/2})$，$c=\min(1,(1200C_*)^{-1/5})$，$M=10\lfloor cT/10\rfloor$。若 $T$ 超过固定阈值，则 $M\asymp T$，$\eta M^2\le1$ 且 $C_*N\le Q$。较小的 $T$ 可由相同设计给出常数下界，预算类非空可用 v5 在固定大 $M$ 的尺保证，完整性与 $\eta$ 无关。所以原构造直接给出

$$
R_{n,r}\gtrsim 1+\min(T^3,T^5/L).
\tag{8}
$$

对 $\eta\le Q^{-2/5}$，特别是 $\delta+r\le Q^{-2/5}$，$T=Q^{1/5}$，式 (6)、(8) 匹配。于是存在绝对常数 $c',C',Q_0>0$，对所有实数 $Q\ge Q_0$、整数 $d\ge Q$、$n\ge1$、$|a|\le1/2$、$0<r\le1$ 满足该条件时，

$$
c'(1+\min(Q^{3/5},nQr^2/d))\le R_{n,r}\le C'(1+\min(Q^{3/5},nQr^2/d)).
\tag{9}
$$

在 $\delta=0,\ r=Q^{-2/5}$ 时，过渡下端为 $n\asymp dQ^{-1/5}$，达到最高阶的门槛为 $n\asymp dQ^{2/5}$。精确地，随 $Q\to\infty$，$n=o(dQ^{2/5})$ 时 $R_{n,r}=o(Q^{3/5})$，而 $n\ge c''dQ^{2/5}$ 对固定 $c''>0$ 就有 $R_{n,r}\asymp_{c''}Q^{3/5}$。这消除了原笔记在此线上的必要和充分样本量间距。证明不要求特殊滞后占全部滞后的固定比例。虽然比例只有 $1/p$ 的量级，先验信息代价也缩小了同样的倍数。
