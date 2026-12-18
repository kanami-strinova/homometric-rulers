# 复权重、观测噪声及行列式余项

2026 年 12 月 17 日。沿用 [kernel.md](kernel.md) 的 $p,d,V_h,D,\ell$。以下独立核对从协方差观测出发时用到的三个引理，不涉及反向风险比较的最后积分步骤。

令 $L=\log(4d)$，$1\le p\le d$，$V_h$ 为 $p\times p$ 实对称矩阵，在 Frobenius 内积下正交归一，$D(t)=\sum_h t_hV_h$，$\ell=\|\sum_h V_h^2\|_{\rm op}\ge1$。所有算子范数均为复欧氏空间上的范数。观测 $n\ge2$ 个独立 $N(0,\Sigma)$，$0\prec\Sigma\preceq2I_p$。置 $m=\lfloor n/2\rfloor$，$Y_i=(X_{2i-1}+\mathrm iX_{2i})/\sqrt2$，则各 $Y_i$ 独立且为正规复高斯，$\mathbb E Y_iY_i^*=\Sigma$，$\mathbb E Y_iY_i^\top=0$。

**结论。** 存在只依赖 $m$ 的复数 $w_1,\ldots,w_m$ 满足
$$
 \sum_i w_i=1,\qquad \sum_i w_i^k=0\quad(2\le k\le m),
 \qquad \max_i |w_i|\le 8/m.                                      \tag{1}
$$
记
$$
 Z_h=\sum_iw_i\operatorname{tr}\big[V_h(Y_iY_i^*-\Sigma)\big].
$$
给定固定 $0<\varepsilon\le1$，当
$$
 n\ge C_\varepsilon\ell L^3,\qquad
 n^2\ge C_\varepsilon p\ell L^3,                                  \tag{2}
$$
有
$$
 \Pr\left\{\|D(Z)\|_{\rm op}>
 \frac{\varepsilon}{L}\min(1,\sqrt{n/p})\right\}
 \le\min(d^{-4},1/n).                                             \tag{3}
$$
因此所问两条 $L^6$ 条件足够。第 4 节给出行列式余项的显式界，适用于复参数。证明中实部、虚部单独服从的高斯尾界只在解耦并条件化后使用。

## 1. 幂和抵消

令 $P_m(z)=\sum_{k=0}^m(-z)^k/k!$，按重数分解为 $\prod_{i=1}^m(1-w_i z)$。在 $|z|\le m/8$ 上，
$$
 |e^z(P_m(z)-e^{-z})|
 \le e^{2|z|}\frac{|z|^{m+1}}{(m+1)!}
 \le (e^{5/4}/8)^{m+1}<1 .
$$
故该圆盘无零点，倒根满足模长条件。原点附近取值为零的对数分支给出
$$
 -\log P_m(z)=z+O(z^{m+1})=\sum_{k\ge1}\frac{z^k}{k}\sum_i w_i^k,
$$
比较系数即得 (1)。该条件抵消的是纯幂，未抵消 $\sum_i|w_i|^2$。

## 2. 随机设计的所有阶矩

设 $G_0$ 为 $p\times m$ 标准复高斯矩阵，每个元素实部和虚部独立且方差各 $1/2$。$G=\Sigma^{1/2}G_0$。定义
$$
 F(G_0)=\sup_{\|t\|_2\le1}\|D(t)G\|_F
$$
其中 $t$ 可为复向量。当 $m\ge C\ell L^2$ 时，对每个实数 $s\ge1$，
$$
 \|F(G_0)\|_{L^s}\le C(\sqrt m+\sqrt s).                           \tag{4}
$$

**先证中位数界。** 单列 $g$ 对应矩阵 $A_g:t\mapsto D(t)\Sigma^{1/2}g$。由于 $\|D(t)\|_F=\|t\|_2$，
$$
 \mathbb E A_g^*A_g\preceq2I_d,\qquad
 \mathbb E A_gA_g^*=\sum_hV_h\Sigma V_h\preceq2\ell I_p .
$$
$A_g$ 是独立实高斯变量的矩形矩阵级数。由 [Tropp，推论 4.2](https://arxiv.org/pdf/1004.4389#page=15)，
$\Pr\{\|A_g\|^2>x\}\le 2(p+d)e^{-x/(4\ell)}$。以下矩阵未注明的范数均为算子范数。取 $R=C_0\ell L$，剪去 $\|A_g\|^2>R$ 的列所对应的 $A_g^*A_g$。保留项各自至多 $RI_d$，总期望至多 $2mI_d$。由 [矩阵 Chernoff 不等式，推论 5.2](https://arxiv.org/pdf/1004.4389#page=20)，保留项之和的范数超过 $6m$ 的概率至多 $d(e^2/27)^{2m/R}$，可令其小于 $1/8$。剪去项之和的范数期望至多
$$
 m\,\mathbb E[\|A_g\|^2\mathbf1_{\{\|A_g\|^2>R\}}]
 \le 2m(p+d)(R+4\ell)e^{-R/(4\ell)}\le m/8 ,
$$
其中先取 $C_0$ 足够大，用到 $\ell\le p\le d$。故剪去项超过 $m$ 的概率至多 $1/8$。因 $F^2=\|\sum_i A_{g_i}^*A_{g_i}\|$，有 $\Pr(F\le\sqrt{7m})\ge1/2$。此处不要求所有列同时满足截断条件。

**再控制坏集合。** 由 $\|D(t)\|\le\|t\|_2$ 和 $\|\Sigma^{1/2}\|\le\sqrt2$，把 $G_0=(U+\mathrm iV)/\sqrt2$ 展开为独立标准实高斯坐标后，$F$ 是一 Lipschitz 函数。对任一一 Lipschitz 函数 $f$ 及两个独立的标准实高斯向量 $X,Y$，有
$$
 \|f(X)-f(Y)\|_{L^s}\le(\pi/2)\|\mathcal N(0,1)\|_{L^s}\le C\sqrt s.
$$
事实上沿 $X_\theta=X\cos\theta+Y\sin\theta$ 积分导数，$\dot X_\theta$ 与 $X_\theta$ 独立且为标准实高斯，条件于 $X_\theta$ 后内积 $\nabla f(X_\theta)\cdot\dot X_\theta$ 的方差至多一。对积分使用 Minkowski 即可，非光滑时先平滑再取极限。取 $F'$ 为独立副本，由独立性及中位数界，
$$
 \mathbb E (F-\sqrt{7m})_+^s\le2\mathbb E |F-F'|^s .
$$
这给出 (4)，没有把中位数以上的取值直接丢掉。

## 3. 二次噪声的矩与尾界

下式只使用 $\max_i|w_i|\le A/m$，不使用幂和抵消。若 $m\ge C\ell L^2$，则对所有 $s\ge1$，
$$
 \boxed{\quad
 \big\|\,\|D(Z)\|\,\big\|_{L^s}
 \le C A\sqrt{\frac{\ell(L+s)}m}\left(1+\sqrt{\frac{s}{m}}\right).
 \quad}                                                          \tag{5}
$$

取独立副本 $Y'_i,Z'$。因 $\mathbb E Z'=0$，条件 Jensen 给出
$\mathbb E\|D(Z)\|^s\le\mathbb E\|D(Z-Z')\|^s$。记
$G_i=(Y_i+Y'_i)/\sqrt2$、$H_i=(Y_i-Y'_i)/\sqrt2$。两族独立，各自分布与原样本相同，且
$$
 Y_iY_i^*-Y'_iY_i'^*=G_iH_i^*+H_iG_i^* .
$$
令 $\xi_h(w)=\sum_i w_iH_i^*V_hG_i$，则
$Z-Z'=\xi(w)+\overline{\xi(\overline w)}$。因为 $V_h$ 为实矩阵，第二项的矩用同一个界即可。复权重时不能把右端写成 $2\Re\xi(w)$。

固定 $G=(G_1,\ldots,G_m)$，令 $\Gamma=\mathbb E[\xi(w)\xi(w)^*\mid G]$。对每个复向量 $a$，
$$
 a^*\Gamma a
 =\sum_i|w_i|^2\|\Sigma^{1/2}D(\overline a)G_i\|_2^2
 \le 2(A/m)^2 F(G_0)^2\|a\|_2^2 .
$$
其中 $G_0=\Sigma^{-1/2}G$。$M=D(\xi(w))$ 条件于 $G$ 为矩形高斯级数。对任意 $v\in\mathbb C^p$，设 $R_v$ 的各列为 $V_h v$。则
$$
 \mathbb E[\|Mv\|_2^2\mid G]
 =\operatorname{tr}(R_v\Gamma R_v^*)\le\|\Gamma\|\sum_h\|V_hv\|_2^2
 \le\ell\|\Gamma\|\|v\|_2^2 .
$$
$M^*v$ 对应 $\overline\Gamma$，同界。再用矩形高斯级数尾界，条件下
$$
 \Pr\{\|M\|>t\mid G\}
 \le 4p\exp\left[-t^2/(2\ell\|\Gamma\|)\right].
$$
若 $\Gamma=0$ 则 $M=0$ 几乎处处。由尾界积分，条件 $L^s$ 范数至多
$C(A/m) F(G_0)\sqrt{\ell(L+s)}$。对 $G_0$ 用 (4)，然后相加两项，即得 (5)。

**推出 (3)。** 取 $A=8$，$s=8L+\log n$。当 $n\le d^2$ 时 $s\le10L$，由 $m\ge n/3$ 和 (2) 得
$$
 e\big\|\,\|D(Z)\|\,\big\|_{L^s}
 \le C'\sqrt{\ell L/n}
 \le \varepsilon L^{-1}\min(1,\sqrt{n/p}) .
$$
当 $n>d^2$ 时 $n\ge p$。为保留 $1/n$ 的概率精度，须控制随 $n$ 增长的 $\log n$。令 $n_0=C_\varepsilon\ell L^3$，取 $C_\varepsilon$ 足够大。因 $(9L+\log n)/n$ 单调递减，
$$
 \frac{\ell(9L+\log n)}n
 \le\frac{9L+\log(C_\varepsilon\ell L^3)}{C_\varepsilon L^3}
 \le\frac{C(1+\log C_\varepsilon)}{C_\varepsilon L^2}.
$$
故 (5) 乘 $e$ 后仍在所需阈值内。两种情形用 Markov 不等式给出失败概率至多 $e^{-s}=(4d)^{-8}/n$，这强于 (3)。

## 4. 复行列式的线性项与余项

令 $t\in\mathbb C^d$，$B=\Sigma^{1/2}D(t)\Sigma^{1/2}$，$c\in\mathbb C$。设 $\|D(t)\|\le\varepsilon_0$，$a=16|c|\varepsilon_0<1$。对每个 $i$，$\|m w_i cB\|\le a$。下文 $\log\det(I-H)$ 表示 $\operatorname{tr}\log(I-H)$ 在 $H=0$ 附近取零并由幂级数延拓的分支。标量行列式的主值对数可能绕回，不应逐项改用该主值。

利用 (1)，各阶之和绝对收敛，且
$$
 \begin{aligned}
 R(t)&=\sum_{i=1}^{m}-\log\det(I-mw_i c B)-mc\,\operatorname{tr}B\\
 &=\sum_{k>m}\frac{(mc)^k}{k}\left(\sum_iw_i^k\right)\operatorname{tr}(B^k),\\
 |R(t)|&\le mp\sum_{k>m}\frac{a^k}{k}
 \le \frac{mp}{m+1}\frac{a^{m+1}}{1-a}.                          \tag{6}
 \end{aligned}
$$
特别在 $a\le1/2$ 时此界至多 $p\,2^{-m}$。在 (2) 下 $m\gtrsim \log(4d)$，且 $p\le d$，故可取绝对常数使之至多一。增大样本条件中的常数还可使之小于 $d^{-b}$，其中 $b>0$ 任意预先固定。

对标准复高斯 $g$，$\|H\|<1$ 时 $\mathbb E e^{g^*Hg}=\det(I-H)^{-1}$。先对 Hermitian 的 $H$ 对角化积分，再由全纯延拓得一般矩阵情形。也可将 $H$ 酉三角化后逐坐标积分，单边线性项的正次幂因复相位平均消失，绝对可积由 $\|H\|<1$ 保证。故本引理直接给出
$$
 \mathbb E\exp(mc\,t^\top Z)=\exp R(t),\qquad
 |\mathbb E\exp(mc\,t^\top Z)-1|\le |R(t)|\,e^{|R(t)|}.
$$
这是对**未截断的复指数期望**的控制。它不直接约束 $\mathbb E|\exp(mc\,t^\top Z)|$，也不能单凭 (3) 就把积分任意截断。若风险证明另需此类截断，须另给矩估计或正定核界。
