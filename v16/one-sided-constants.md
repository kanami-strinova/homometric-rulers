# 单侧转移的常数与不可消去的指数误差

2026 年 12 月 17 日，v15 发布后。与[单侧转移稿](one-sided.md)使用相同模型，以下为独立补充推导，尚待复核。第 1 节只需一个复设计事件。第 2 节给出最简单的一维实例，说明要求同一规则逐点控制所有目标时，乘法常数超过一的部分可为指数小，且一般必须保留。这与固定线性目标的同差尺风险比是两个问题。

## 1. 一个复设计事件，两个逆热等距式

仍写 $C(x)=C_0+A(x)$，$\|C(x)\|\le\kappa$，$Y=x+\sigma g/\sqrt n$，$g$ 逐项标准实高斯。$U,W$ 为独立 $k\times n$ 标准实高斯矩阵。设
$$
 D=\{(U,W):\sup_{\|z\|_2=1,\ z\in\mathbb C^d}
                    \|A(z)(U+iW)\|_F\le K\sqrt n\},\qquad p_D=\Pr(D)>0 .
$$
将 [one-sided.md 式 (3)](one-sided.md) 的 $(u,w)$ 改为在同一事件 $D$ 上的条件分布。若
$$
                    2\kappa^2+\sigma^2 K^2<1,                       \tag{1}
$$
则该单一规则对所有真值及任意目标 $b$ 有
$$
 \mathbb E_x\|Q_f(Y)-b\|^2\le p_D^{-1}\mathbb E_X\|f(U,V)-b\|^2,
             \qquad X=C(x).                                       \tag{2}
$$
此处 $X$ 表示下左跨块，真实样本各列有恒等边缘协方差。将实设计好事件的直接积作为 $D$ 的子集，可取 $K=2b_0$、$p_D\ge q^2$，其中 $b_0,q$ 是实设计范数门槛和其达标概率。可直接利用复矩形设计时，无需取这个较松的门槛。

### 逆热等距式

实标准高斯向量 $a,a'$ 独立，$Z$ 为同维标准圆对称复高斯，满足 $\mathbb E ZZ^*=I$。若整函数 $P$ 取值于有限维复 Hilbert 空间，且
$$
               \|P(z)\|\le C e^{c\|z\|^2/2},\qquad c<1 ,
$$
就有
$$
          \mathbb E_a\|\mathbb E_{a'}P(a+i a')\|^2
                 =\mathbb E_Z\|P(Z)\|^2 .                          \tag{3}
$$
对单项式，左边内层均值将 $z^\alpha$ 变为概率论归一化的多元 Hermite 多项式 $\mathrm{He}_\alpha(a)$。实 Hermite 与圆高斯单项式都正交，平方范数同为 $\alpha!$，所以多项式成立。对整函数，取 $\rho>1$ 使 $c\rho^2<1$，对 $\zeta\mapsto P(\zeta z)$ 在 $|\zeta|=\rho$ 上用柯西系数界。任意 Taylor 部分和在 $z$ 处的范数至多 $C(1-1/\rho)^{-1}\exp(c\rho^2\|z\|^2/2)$。这个界在固定 $a$ 时对 $a'$ 可积，在 $Z$ 下平方可积。于是右端对应部分和在 $L^2$ 收敛，左端内层均值在每个 $a$ 点收敛，又由多项式等距在 $L^2(a)$ 中 Cauchy，其极限便是所写均值。注意只需内层积分的点态绝对收敛，没有要求 $P(a+i a')$ 在两变量联合律下平方可积。

### 两次使用等距

固定 $x$，简写 $X=C(x),\ R=I-XX^\top$。$F_u,H_u$ 仍是 [one-sided.md §2–3](one-sided.md) 的整函数，其中 $H_u$ 使用目标 $b$。特别有
$$
 F_u(Xu+t)-b=\mathbb E_B H_u(XB+t),\qquad
 \|H_u(z)\|\le C e^{\|R^{-1/2}\Im z\|_F^2/2}.
$$
$B$ 为独立的标准实高斯矩阵。令
$$
 M_{u,w}z=\frac{\sigma}{\sqrt n}A(z)(u+iw),\qquad \tau=\sigma K .
$$
给定 $(u,w)\in D$ 时，$\|M_{u,w}\|\le\tau$，且 $\tau^2<1-\kappa^2$。将 (3) 用于
$$
       P(z)=\mathbb E_B H_u(XB+iXw+M_{u,w}z).
$$
因 $XB$ 为实，不影响虚部，固定平移 $iXw$ 可利用严格余量吸收，故存在 $c<1$，允许外部常数依赖 $u,w$。先对 $u,w$ 用 Jensen（保留 $g'$ 的内层平均），得到
$$
\begin{aligned}
 \mathbb E\|Q_f(Y)-b\|^2
 &\le p_D^{-1}\mathbb E_{u,w}1_D\,
       \mathbb E_Z\|\mathbb E_B H_u(XB+iXw+M_{u,w}Z)\|^2 \\
 &\le p_D^{-1}\mathbb E_{u,w}1_D\,
       \mathbb E_G\|\mathbb E_B H_u(XB+iXw+\tau G)\|^2 .
\end{aligned}                                                       \tag{4}
$$
第二步将 $M_{u,w} Z$ 补足成与 $u,w$ 无关的 $\tau G$，其中 $G$ 为 $l\times n$ 标准圆高斯。这一步可直接对 $t\mapsto\mathbb E_B H_u(XB+iXw+t)$ 的各次 Taylor 系数用 Frobenius 收缩，或用独立圆高斯补足和 Jensen。

删掉非负积分中的 $1_D$，这时 $w$ 是与 $u$ 独立的标准实高斯。固定 $u,G$ 对 $P(z)=H_u(iXz+\tau G)$ 再用 (3)，取 $a=w,\ a'=-B$。因 $\kappa^2<1-\kappa^2$，增长条件仍成立。上式至多为
$$
           p_D^{-1}\mathbb E_{u,G,Z'}\|H_u(iXZ'+\tau G)\|^2 ,
$$
其中 $Z'$ 为独立标准圆高斯矩阵。每列的复协方差 $XX^\top+\tau^2 I$ 由 (1) 控制在 $R$ 以下。用[单侧转移稿式 (5)](one-sided.md) 便得 (2)。

**积分定义。** (4) 的末端有限，故前面所有平方积分都可先从右向左证明有限。实际规则对每个固定实 $y$ 也是绝对可积的。取任一可行 $x$，将 $F_u$ 输入的虚部分为
$$
       Xw+A(y-x)w+\sigma A(g')u/\sqrt n .
$$
因 $y-x$ 为实，$D$ 上 $\|A(y-x)w\|_F\le K\sqrt n\|y-x\|_2$，且 $\|\sigma A(g')u/\sqrt n\|_F\le\tau\|g'\|$。为这三项选择正的权重 $s_1,s_2,s_3$，使总和为一、$s_1>\kappa^2$、$s_3>\tau^2$，由 (1) 可行。用加权 Cauchy 不等式，$F_u$ 输入虚部的平方范数至多
$$
 \kappa^2\|w\|_F^2/s_1+K^2n\|y-x\|^2/s_2+\tau^2\|g'\|^2/s_3.
$$
该式的一半取指数可对 $(u,w,g')$ 积分。用 $F_u$ 的标准协方差增长界即可。此处的 $x$ 只作可积性证明，规则不需知道它。

## 2. 标量模型中超额的指数下界

设 $0<\theta<1$，$x\in[-1,1]$，跨块是相关系数 $C(x)=\theta x$，协方差试验给出 $n$ 对独立标准正态边缘观测，平移试验为 $Y=x+\sigma g/\sqrt n$。固定 $\sigma>0$。定义 $\Lambda_n$ 为下列乘法常数的下确界。每个有界实 Borel 规则 $f$ 都有一个 $Q_f$，对全部 $x$ 和全部 $b\in\mathbb R$ 满足
$$
               E_x(Q_f(Y)-b)^2\le \Lambda_n E_x(f-b)^2 .           \tag{5}
$$
严格地，下文对任何可用常数证明下界，取下确界仍成立。若固定 $\theta,\sigma$ 满足 $2\theta^2(1+\sigma^2)<1$，则存在只依赖它们的 $c,C>0$ 使充分大 $n$ 有
$$
                 e^{-Cn}\le \Lambda_n-1\le e^{-cn}.                \tag{6}
$$

**上界。** 取 $\sqrt2\,\theta<K<\sqrt{1-2\theta^2}/\sigma$，则 (1) 成立。事件 $D$ 是 $\chi^2_{2n}\le nK^2/\theta^2$，由指数矩界有 $p_D\ge1-e^{-c'n}$。代入 (2) 即得。

**下界。** 只选一个取值在 $[0,1]$ 的规则
$$
      f=\exp\{-(U_1-V_1)^2/4\},\qquad
      m(x)=E_x f=(2-\theta x)^{-1/2}.
$$
设可用常数为 $1+\epsilon$，只需考虑 $0\le\epsilon\le1$。记 $a(x)=E_x Q_f(Y)$。把 (5) 中 $b$ 写成 $m(x)+t$，对所有实 $t$ 使用平方不等式。若 $\epsilon>0$，对 $t$ 优化给出
$$
 (1+\epsilon^{-1})(a(x)-m(x))^2
 \le(1+\epsilon)\operatorname{Var}_x(f)-\operatorname{Var}_x(Q_f(Y)).
$$
因此 $\sup_{[-1,1]}|a-m|\le\sqrt{\epsilon}$，$\epsilon=0$ 时直接按一次项得到 $a=m$。又由 $x=b=0$ 有 $E_0 Q_f(Y)^2\le2$。

对函数 $h$ 记 $c_j(h)=\pi^{-1}\int_0^{2\pi}h(\cos t)\cos(jt)\,dt$，$j\ge1$。由 $\cos^l(t)$ 的 Fourier 展开，$c_j(x^l)$ 非负，$l<j$ 时为零，$l=j$ 时等于 $2^{1-j}$。因 $m(x)$ 的 Taylor 系数全为正，中央二项系数至少 $4^j/(2j+1)$，故
$$
 c_j(m)\ge \frac{\sqrt2}{2j+1}(\theta/4)^j .                       \tag{7}
$$
反之，$a(x)$ 为平移规则的均值，Hermite 展开在整个实区间绝对一致收敛，
$$
       a(x)=\sum_{l\ge0}a_l x^l,\qquad
       |a_l|\le\sqrt2(\sqrt n/\sigma)^l/\sqrt{l!}.
$$
选常数 $D\ge1$ 使 $\sqrt{e/D}/\sigma\le\theta/8$。当 $j=\lceil Dn\rceil$，由 $l!\ge(l/e)^l$ 及 $|c_j(x^l)|\le2$ 得
$$
     |c_j(a)|\le2\sqrt2\sum_{l\ge j}(\theta/8)^l .
$$
充分大 $n$ 时此界低于 (7) 的一半。因此 $2\sqrt\epsilon\ge |c_j(m)-c_j(a)|\ge c_j(m)/2$，整理得 (6) 的左侧。该下界本身只要求 $0<\theta<1,\ \sigma>0$。

**范围。** 对数缺口涉及预先给定的线性目标与极小极大风险。式 (6) 利用了对同一 $Q_f$ 任意改变目标 $b$，所以不会给出两把同差尺的非平凡分离。式 (6) 的指数常数也未优化。关于反演、无偏估计的整性条件及 Hermite 多项式的先例，见[查新稿](novelty.md)。
