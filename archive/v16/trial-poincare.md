# 完整算子球的一条逆向结论，适用于所有对数凹先验

2026 年 12 月 17 日，限时推导。这里的比较适用于任意维数、任意样本数及任意重数表。限制在于用哪一种先验逼近高斯平移风险。不会据此把完全极小极大问题宣布解决。

## 1. 结果

沿用 [原模型](sharp.md)，$x_h=\sqrt{(2-\mathbf1_{h=0})m_h}\,\delta_h$，$E(x)$ 为完整实对称 Toeplitz 位移。记
$$
 \mathcal K=\{x:\|E(x)\|_{\rm op}\le r\},\qquad
 \beta=\left((1+r)/(1-2|a|+r)\right)^{3/2}.
$$
对任意支撑在 $\mathcal K$ 的先验 $\pi$，观察 $Y=X+\sigma g/\sqrt n$，记 $B_G(\pi)=E\|E(X)-E[E(X)\mid Y]\|_F^2$，其中外层 $E[\cdot]$ 表示数学期望。允许在这里取整个闭球。下面用于分母的真实协方差始终严格正定。$\mathcal M_S$ 是原模型的完整平方 Frobenius 极小极大风险。

设 $\mu_y$ 是给定 $Y=y$ 的后验，$C_P(\mu_y)$ 是以普通 $x$ 坐标计算的 Poincaré 常数，即使 $\operatorname{Var}_{\mu_y}g\le C_P\int\|\nabla g\|_2^2d\mu_y$ 对光滑标量函数成立的最小常数。则
$$
 \boxed{\quad
 B_G(\pi)\ \le\
 C\,\mathcal M_S\left[1+n\beta\, E C_P(\mu_Y)\right].
 \quad}                                                        \tag{1}
$$
特别对**任意对数凹先验**，包括均匀分布于任一凸子集的先验，
$$
           \boxed{ \quad B_G(\pi)\lesssim(1+\sigma^2\beta)\mathcal M_S.\quad}       \tag{2}
$$
更一般地对 $d\pi\propto e^{-V(x)}\,dx$，若在其仿射支撑内 $V(x)+(1-\epsilon)n\|x\|^2/(2\sigma^2)$ 为凸函数，$0<\epsilon\le1$，允许域外取无穷，则 (2) 中 $\sigma^2$ 可换成 $\sigma^2/\epsilon$。

## 2. 两个相位，控制信息矩阵的全部方向

用[双角辅助实验](novelty-addendum.md)第 5.2 节。给定 $x$，公开独立均匀角 $\varphi$，在 $\theta=\varphi,2\varphi$ 两个角上各生成 $n$ 份独立的 $S$ 尺观测，完整协方差为
$$
   T_\theta=T_0+3r I_d/4+\alpha E(C_\theta x),\qquad
     (C_\theta x)_h=x_h\cos(h\theta),\qquad \alpha=1/4 .
$$
两组条件独立。余弦调制是对角酉共轭及其共轭的平均，故 $T_\theta$ 在原球中，且 $T_\theta\succeq T_0+rI_d/2$。用原风险至多 $\mathcal M_S+\varepsilon$ 的有界规则分别估计两组，正交投影到 Toeplitz 空间，减去公共中心。对每一条滞后用绝对余弦较大的那组除回有符号比例，因 $\max(|\cos t|,|\cos 2t|)\ge1/2$，得到**同一条**有界估计规则 $f$，满足
$$
 \sup_{x\in\mathcal K} E_x\|f-E(x)\|_F^2
           \le 8\alpha^{-2}(\mathcal M_S+\varepsilon)=:R .
$$
两组数据用于构造下界通道，各自只用一条 $n$ 样本规则。未假定真实估计器多得数据。

记通道的参数 Fisher 信息矩阵为 $J(x)$。沿任意方向 $v$，由真实协方差支配 $(T_0+rI)/2$，用逆张量积次序，可先用固定矩阵 $T_0+rI$ 处的信息二次型上界再对相位取平均。不同滞后余弦正交，零滞后也正确，所以由 [v7 式 (6)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)及 $m_h$ 已含在 $x$ 的归一化中，
$$
                    J(x)\preceq C n\alpha^2\beta I .             \tag{3}
$$
不能仅用对角信息逐项有界代替 (3)。这里固定白化基准后才能平均去掉非对角项。

## 3. 对估计规则的均值用 Poincaré 不等式

令 $b(x)=E_x f$，将矩阵当作 Frobenius 正交坐标中的向量。它在闭球邻域光滑，因为模型在球上有一致严格正定余量且输出有界。对每个标量输出 $f_i$ 和每个单位方向 $v$，得分恒等式及 Cauchy 给
$$
 |\partial_v b_i(x)|^2\le
       \operatorname{Var}_x(f_i)\,v^\top J(x)v.
$$
**对每个输出先取方向上确界，再对输出求和**，不会产生参数维数因子。于是
$$
 \|\nabla b(x)\|_{\rm HS}^2\le C n\alpha^2\beta
                 E_x\|f-b(x)\|_F^2\le C n\alpha^2\beta R .
$$
对任一后验 $\mu_y$，用 $\int b\,d\mu_y$ 作为估计值，得到
$$
 \operatorname{Var}_{\mu_y}E(X)
 \le 2\int\|E(x)-b(x)\|_F^2d\mu_y+2\operatorname{Var}_{\mu_y} b
 \le 2R+ C n\alpha^2\beta\,R C_P(\mu_y).
$$
向量方差在此取迹。积分再令 $\varepsilon\downarrow0$ 得 (1)。

对数凹情形下，后验势函数为 $V(x)+n\|x-y\|^2/(2\sigma^2)$，强凸模量至少 $n/\sigma^2$。由 [Brascamp–Lieb 方差界](https://arxiv.org/abs/1106.0709)有 $C_P(\mu_y)\le\sigma^2/n$。具体而言可先在仿射支撑内用 Moreau 包络和光滑卷积逼近凸的那部分势函数，保留二次强凸项，使用光滑情形，再由高斯控制取极限。凸函数的一个全局仿射下界给近似中的统一可积控制，支撑边界为相对零测集，测试函数可先截为光滑紧支撑。点质量时常数为零。弱凸推广只需保留 $\epsilon n/\sigma^2$ 强凸量。以上只对平移后验应用方差界，完全没有要求真实协方差模型的后验是对数凹的。

## 4. 任意分量数与标签熵

设 $W$ 是离散标签，每个 $X\mid W$ 的分布都对数凹。设 $D\subseteq\{0,\ldots,d-1\}$，$w_h=(d-h)/m_h$，$w_D=\max_{h\in D}w_h$，空集时取零。$H(W)$ 以自然对数计算。则
$$
 \boxed{B_G(\pi)\ \le\
 C(1+\sigma^2\beta)\mathcal M_S+
 \frac{\sigma^2}{n}\left(4w_D H(W)+\sum_{h\notin D}w_h\right).}      \tag{4}
$$
特别可以自由挑高重数坐标承担标签熵的代价，剩余坐标逐项估计。若只要某些坐标，可仅对这些坐标做分割。这个结论允许标签未知，且不需要从数据恢复标签。

令 $Y_t=\sqrt t X+g$，$g$ 是独立标准正态，$t_0=n/\sigma^2$。记 $v_h(t)$ 为观测 $Y_t$ 时 $X_h$ 的最小均方误差，$v_h^+(t)$ 为额外知道 $W$ 的误差。令 $\Delta_h(t)=v_h(t)-v_h^+(t)\ge0$。由 [Guo–Shamai–Verdú 的向量 I-MMSE 恒等式](https://arxiv.org/abs/cs/0412108)及 $W-X-Y_t$ 的马尔可夫性，
$$
 \int_{t_0/2}^{t_0}\sum_h\Delta_h(t)\,dt
 =2\{I(W;Y_{t_0})-I(W;Y_{t_0/2})\}\le2H(W).
$$
这是两个互信息积分相减，条件项可先逐个分量积分再取平均，因 $X$ 有界各项有限。每个 $v_h(t)$ 随 $t$ 非增，这是因为低信噪比观测可由高信噪比观测加独立噪声得到。对 $t$ 取区间平均，得
$$
 \sum_{h\in D}w_h v_h(t_0)
 \le \frac{2}{t_0}\int_{t_0/2}^{t_0}\sum_{h\in D}w_h v_h^+(t)\,dt+
           \frac{4w_D}{t_0} H(W).
$$
积分内由 (2) 对各条件分量使用 $\sigma'^2=n/t\le2\sigma^2$ 即得第一项的控制。其余坐标直接用带噪观测。这里并未假设 $\Delta_h$ 随 $t$ 单调，也没有对混合分布套用强对数凹不等式。

这个证明有一个有用的变体。积分中的已知标签风险如果能单独给出更好的界，可直接替换第一项。[频带例](trial-mixture.md)用这一变体算出一个精确到常数的熵门槛。该例也说明仅依赖式 (2) 不足以解决原问题。

## 5. 直接对后验的必要条件

还有一条不要求先验本身有规则形状的推论。固定 $\epsilon>0$。在看到平移数据 $y$ 后，允许任取支撑在 $\mathcal K$ 中的可测参考分布 $\nu_y$，只要求它在自己的仿射支撑上强对数凹，模量至少 $\epsilon n/\sigma^2$。令
$$
 h_*=\mathbb E D_{\rm KL}(\mu_Y\Vert\nu_Y).
$$
则对第 4 节任意非空坐标集 $D$，有
$$
 B_G(\pi)\le C(1+\sigma^2\beta/\epsilon)\mathcal M_S
 +\frac{8w_D\sigma^2}{\epsilon n} h_*
 +\frac{\sigma^2}{n}\sum_{s\notin D}w_s .                              \tag{5}
$$
证明时固定 $y$，将真实后验和参考分布作最优平方距离耦合。真实后验在 $D$ 上的目标方差，至多为参考目标方差的两倍加 $2w_D W_2^2(\mu_y,\nu_y)$，因为可以用参考均值作为中心。前者用第 3 节对 $b$ 的证明逐个参考分布控制，近似目标的误差是全域一致的。后者用[运输界](trial-mixture-kl.md)式 (2)。在 $y$ 上积分，对余下坐标用原观测，得 (5)。

特别在 $d=j^8,\ n=\lceil j^{5/2}\rceil,\ p\le j^7,\ a=0,\ r=1$ 上，若固定 $\sigma,\epsilon$ 且某先验序列给出 $D_*:=B_G(\pi)/\mathcal M_S\to\infty$，则每种上述参考都必须满足
$$
 h_*\gtrsim_\epsilon n B_G(\pi)/(\sigma^2 d)
              \gtrsim_{\epsilon,\sigma} j^2 D_* .
$$
这里取所有坐标为 $D$，用 $w_D\le d$ 及 [v14 通用下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) $\mathcal M_S\gtrsim j^{15/2}$。这是对**逆向比较失效**的要求，不是对任意正向比较失效的要求。对离散多点后验，若参考限于单个强对数凹分布，相对熵可能本来就是无穷，故不排除离散反例。还可用原证明中 $W_2^2$ 本身代替相对熵，使这一必要条件对离散后验也有意义。
