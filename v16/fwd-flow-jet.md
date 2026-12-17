# 两组高斯变量的热流与有限阶导数判据

2026 年 12 月 17 日。v15 之后的独立推导。参见 [连续插值](flow.md)、[同列 Hessian 恒等式](hessian.md) 及 [v15 分拆筛选](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/shape.md)。本稿给出一个不含后验混合导数的逆向判据，并说明只取有限阶导数时，在一般凸参数集上为什么还缺一步。最后的反例不属于同差尺模型。

## 1. 记号和主不等式

令 $K\subseteq\mathbb R^D$ 有界，目标 $U:K\to\mathbb R^q$ 有界。取
$$
 B(x)=B_0+\mathcal A x,\qquad
 \|\mathcal A\|_{2\to F}\le1,\quad B(x)^\top=B(x),\quad
 \|B(x)\|_{\rm op}\le1\quad(x\in K).
$$
取 $0<a<1$。给定 $x$，$Z$ 有 $n$ 个相互独立的实高斯列，每列均值为零，协方差为 $\Sigma_x=I+aB(x)$。$f(Z)$ 是有界规则，$P(x)=E_x f(Z)$，$P$ 在 $\Sigma_x\succ0$ 的开集上实解析。记 $\mathcal P^x_j$ 为按真协方差白化后第 $j$ 阶实 Hermite 正交投影。取 $\sigma>0$，写
$$
 J_m(P;x)=\|P(x)-U(x)\|^2+
   \sum_{k=1}^m\frac{(\sigma^2/n)^k}{k!}\|D^kP(x)\|_F^2 .
$$
所有导数使用有序指标的 Hilbert 张量范数，包括输出坐标。令
$$
 b_0=1,\qquad
 b_k=\left(\frac{\sigma^2 a^2}{2(1-a)^2}\right)^k
               \prod_{j=0}^{k-1}(1+2j/n),\quad k\ge1.
$$
则对每个整数 $m\ge0$，
$$
 \boxed{\quad J_m(P;x)
 \le\sum_{k=0}^{m} b_k\,E_x\|\mathcal P^x_{2k}(f-U(x))\|^2 .\quad}       \tag{1}
$$
因而若 $m\le Cn$，并选充分小的固定 $a$ 使 $\sigma^2a^2(1+2C)\le2(1-a)^2$，则 $J_m(P;x)\le E_x\|f-U(x)\|^2$。结论不限制 $D$ 或矩阵边长。式 (1) 也可从协方差似然 Gram 的单阶算子上界推出。下面给出复热流证明，并保留高阶系数，说明精度损失出现在哪里。

## 2. 消去混合导数的精确热流

先设 $f$ 是多项式。在样本变量 $z=(z_{i\ell})$ 上记 $(H_z f)_{ij}=\sum_{\ell=1}^n\partial_{i\ell}\partial_{j\ell} f$，用冒号表示双线性 Frobenius 配对。对 $0\le t\le a$ 定义
$$
 f_t(y,z)=\exp\big((a-t)B(y):H_z/2\big)f(z).
$$
多项式情形指数为有限和。固定真值 $x$，引入两组形式变量 $u,v$，对 $v$ 的缩放在微分后执行，定义
$$
 F_t(u,v)=
 \left[\exp\big((I+tB(x)):H_z/2\big)f_t(y,z)\right]_
              {\,y=x+\sigma u/\sqrt n,\;z=\sqrt2\,v}-U(x).
$$
取标准圆对称复高斯下的全纯多项式范数，即单项式 $u^\alpha v^\nu$ 彼此正交，平方范数为 $\alpha!\nu!$。此处的复变量只用于计算实规则的系数。

由于两个热算子交换，$B(y)-B(x)=\sigma\mathcal A(u)/\sqrt n$，有
$$
 \partial_t F_t=-\mathscr T F_t,\qquad
 \mathscr T=\frac{\sigma}{4\sqrt n}\,\mathcal A(u):H_v,
 \qquad F_0=e^{a\mathscr T}F_a.                                       \tag{2}
$$
$u$ 次数为 $k$、$v$ 次数为 $l$ 时，$\mathscr T$ 只映到 $(k+1,l-2)$。因此 $2k+l$ 沿每一条链不变。在 $v=0$ 处，高斯卷积给
$$
 F_0(u,0)=P(x+\sigma u/\sqrt n)-U(x).
$$
只需在原点邻域解读这个恒等式。$F_a$ 与 $u$ 无关。故输出 $u$ 的 $k$ 次部分恰为 $(a\mathscr T)^k/k!$ 作用于 $F_a$ 的 $v$ 的 $2k$ 次部分。右侧没有别的阶数，混合不同样本次数的项完全消失。

## 3. 每一步的常数

对 $v$ 次数 $l\ge2$ 的全纯齐次多项式 $h$，
$$
                 \|H_v h\|^2\le l(n+l-2)\|h\|^2 .                  \tag{3}
$$
这里及下两式的范数是全纯多项式范数。把 $v^\nu$ 送到相应实 Hermite 多项式，导数对应导数且内积不变。由[同列恒等式](hessian.md)第 1 节式 (7) 舍去两个非正项，再用 $\|\nabla h\|^2=l\|h\|^2,\ \|\nabla^2 h\|^2=l(l-1)\|h\|^2$，即得 (3)。同样可直接用乘变量是偏微分的伴随重做该证明。

从矩阵多项式先取 $\mathcal A^*$ 不增范数。按 $u$ 的坐标求和乘以 $u_i$，在原 $u$ 次数为 $r$ 时算子范数至多 $\sqrt{r+1}$，因为其伴随是对 $u$ 的梯度。故
$$
 \|\mathscr T|_{(r,l)}\|
       \le\frac{\sigma}{4\sqrt n}\sqrt{(r+1)l(n+l-2)}.
$$
对固定 $k\ge1$，依次代 $r=0,\dots,k-1$ 及 $l=2(k-r)$。相乘、除以 $k!$ 并平方得
$$
 \left\|\frac{(a\mathscr T)^k}{k!}\bigg|_{(0,2k)}\right\|^2
     \le\left(\frac{\sigma^2 a^2}{8}\right)^k
                    \prod_{j=0}^{k-1}(1+2j/n).
$$
最后 $F_a$ 的第 $2k$ 阶部分是白化后实 Hermite 系数送入全纯空间，再将变量换成 $\sqrt2\,\Sigma_x^{-1/2}v$。其平方范数至多为 $(2/(1-a))^{2k}E_x\|\mathcal P^x_{2k} f\|^2$。乘入上式得到 $b_k$。常数项恒等，故 (1) 成立。

一般有界 Borel 规则在每个固定 $x$ 的高斯测度下按 Hermite 多项式逼近到 $L^2$。附近协方差相对真值的密度比在真值邻域内按 $L^2$ 解析，理由是白化后将复协方差与 $I$ 的算子距离限制到 $1/4$，密度比及固定阶导数由可积平方的指数乘多项式控制。于是固定真值上逼近规则的期望及其各固定阶导数均收敛，右侧的有限个投影也收敛。这个逐点证明用的逼近多项式可以依赖 $x$，最终函数 $P$ 始终是同一个原规则的期望。

## 4. 哪些比较已经成立

设 $\mathfrak J_m$ 为在 $K$ 邻域上实解析的所有 $P$ 中取 $\sup_{x\in K}J_m(P;x)$ 的下确界。高斯平移实验观察 $x+\sigma g/\sqrt n$，记其极小极大平方风险为 $G_\sigma$。若在式 (1) 后注明的常数范围内，协方差风险为 $M_a$，则
$$
                    \mathfrak J_m\le \min(M_a,G_\sigma).            \tag{4}
$$
第一项由式 (1) 得到，有界目标可先把规则投影到包含全部目标的闭球中。第二项由平移规则的高斯卷积及实 Hermite 展开得到，甚至可把有限和换成全级数。

两条充分条件如下。

* 若能在具体模型上证明 $G_\sigma\lesssim\mathfrak J_{\lfloor C n\rfloor}$，则选固定小 $a$ 后得到 $G_\sigma\lesssim M_a$。
* 若协方差估计已有总次数至多 $2\lfloor Cn\rfloor+1$ 的近最优多项式规则，则也得到同一比较。确实 $P$ 的次数至多 $\lfloor Cn\rfloor$，在平移输入处使用多项式 $\exp(-\sigma^2\Delta/(2n))P$。它的平方风险恰为 $J_{\lfloor Cn\rfloor}(P;x)$，因为其平移平均为 $P$，Hermite 系数由各阶导数给出。更一般地，对次数任意的单个多项式规则，若式 (1) 右侧全部偶次的加权和统一为 $O(M_a)$，同一构造足够。

上述两条用于[余数分组](rev-eta.md)时，应先固定组，再取该组的参数集合及完整矩阵目标。若每一组的比较常数统一，才可用乘积先验论证求和。直接在有限先验支撑点上取 $\mathfrak J_m$ 会得到零，因为只需多项式精确插值有限多个点的有限阶数据。这也是式 (4) 里在整个参数集上取上确界的原因。

## 5. 有界次数截断的一般障碍

下面证明即使保留整个凸参数集、目标取恒等映射，固定倍数的 $n$ 阶导数仍不足以在一般情形控制平移风险。该例子的维数是 $n$ 的固定幂。它没有否定 Toeplitz 参数集的可能特殊性质。

取 $\sigma=1,\ D=n^8,\ L=n,\ T=\sqrt n$。选出 $M=\lceil e^{2n^3}\rceil$ 个单位向量 $u_i\in\mathbb R^D$，任意两个不同向量内积的绝对值不超过 $1/n$。存在性可直接用独立均匀符号坐标除以 $\sqrt D$。固定一对的失败概率不超过 $2\exp(-D/(2n^2))$，对全部对求和仍小于一。令
$$
 K=\left\{L\sum_{i=1}^M c_i u_i:\sum_i|c_i|\le1\right\},\qquad U(x)=x .
$$
若还要满足第 1 节对 $B$ 的假设，可取 $B(x)=L^{-1}\operatorname{diag}(x)\otimes I_{L^2}$，则 Frobenius 映射是等距的且所有真值的算子范数至多一。矩阵阶数也是固定多项式。以下反例只比较 $G_1$ 与 $\mathfrak J_m$，不比较 $G_1$ 与此 $B$ 的协方差风险。

在 $L u_i$ 上取均匀先验。不同点距离至少 $L$，平移密度相对零均值参考的 KL 散度均为 $nL^2/2=n^3/2$。因此互信息至多 $n^3/2$。由 Fano 不等式，任意规则用最近顶点解码，其平均错误概率至少 $1-(n^3/2+\log2)/\log M\ge1/2$。解码错误时估计误差至少 $L/2$，故
$$
                         G_1\ge L^2/8=n^2/8 .                      \tag{5}
$$

现在固定 $C>0$，令 $m=\lfloor Cn\rfloor\ge1$，$K_0=m+2$。把标量软阈值 $s_0(z)=\operatorname{sgn}(z)(|z|-2T)_+$ 与 $K_0$ 份独立均匀分布 $[-T/(2K_0),T/(2K_0)]$ 的和作卷积，记为 $s$。对 $|z|\le3T/2$，$s$ 和直到 $m$ 阶的各导数均为零。由于原函数一 Lipschitz 且是奇函数，并且平移噪声均值为零，
$$
 |s(z)|\le |z|,\quad |s(z)-z|\le2T,\qquad
 \|s^{(k)}\|_\infty\le (2K_0/T)^{k-1}\qquad(1\le k\le m).
$$
最后一式先对软阈值取一次弱导数，再将其余每次微分分配给不同均匀密度，各自导数的总变差为 $2K_0/T$。保留的卷积使这些导数连续。

定义 $P(x)=\sum_i s(\langle x,u_i\rangle)u_i$。对 $x=L\sum c_i u_i\in K$，有 $|\langle x,u_i\rangle-Lc_i|\le1$，故能有非零项或非零导数的指标落在 $|c_i|\ge T/L$ 内，至多 $\sqrt n$ 个，此处 $n$ 充分大。令 $d_i=s(\langle x,u_i\rangle)-Lc_i$。则
$$
 \max_i |d_i|\le 2T+1,\qquad
 \sum_i|d_i|\le 2L+\sqrt n,
 \qquad
 \|P(x)-x\|^2\le\sum_i d_i^2+n^{-1}\Big(\sum_i|d_i|\Big)^2
                         \lesssim n^{3/2}.
$$
又 $\|D^kP(x)\|_F\le\sqrt n\,(2K_0/T)^{k-1}$，所以
$$
 \sum_{k=1}^{m}\frac{n^{-k}}{k!}\|D^kP(x)\|_F^2
       \le\sum_{k=1}^m \frac{(4K_0^2/n^2)^{k-1}}{k!}=O_C(1).
$$
固定 $n$ 后，先在 $[-L,L]$ 上用多项式一致逼近 $s^{(m)}$，再积分 $m$ 次并补齐零点数据，即可使直到 $m$ 阶的所有误差任意小。$M$ 虽大但固定，所以对应的多项式向量也能把 $K$ 上的代价逼近到任意精度。因此
$$
          \mathfrak J_{\lfloor Cn\rfloor}\lesssim_C n^{3/2},
  \qquad  \frac{\mathfrak J_{\lfloor Cn\rfloor}}{G_1}
                     \longrightarrow0 .                           \tag{6}
$$
这个障碍同时容许 $K$ 有内点。若需要，可在选取码字时额外加入标准坐标向量，仍满足同样的内积界，先验只用原有的 $M$ 个顶点。证明表明，单靠凸性、固定多项式维数和 $O(n)$ 阶局部导数约束，不能直接封闭一般比较。
