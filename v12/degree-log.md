# 低次多项式估计量的次数至少需要对数量级

2026 年 12 月 17 日，研究草案。下文加强 [最初的单路径下界](low-degree.md)。用 [v11 四段定理](../v11/four-regimes.tex) 的高斯协方差模型。当前加强要求在多个偏移后的中心上均有均值多项式条件，原始数据多项式自动满足。没有得到这个次数就足够的结论。

## 1. 结论

$T_0$ 为主对角一、副对角 $a$ 的三对角中心，$T_*=T_0+rI/2$，$b=\lambda_{\min}((T_*)_{SS})$。令 $H_h$ 为第 $h$ 个对称滞后指示矩阵，包括 $H_0=I$。$m_h$ 是完整尺 $S$ 的滞后计数，$\omega_h=(2-\mathbf1_{\{h=0\}})(d-h)$。估计器可先正交投影到实对称 Toeplitz 空间，再看每个坐标的期望。

**命题。** 若这些期望沿每一条自身坐标方向的可行线段都是次数至多 $m\ge1$ 的多项式，最坏平方 Frobenius 风险 $R$ 满足
$$
 R\ \gtrsim\ (1+b^{-1})^{-2}
 \max\left\{\sum_h\omega_h u_h:\quad
 0\le u_h\le\min\left(\frac1{nm_h},\frac{r^2}{m^2}\right),\quad
 \sum_hu_h\le\frac{r^2}{m}\right\}.                             \tag{1}
$$
次数至多 $2m+1$ 的原始样本多项式均满足假设。由实高斯配对公式，奇次单项式均值为零，$2j$ 次单项式的均值是协方差元的 $j$ 次多项式。估计量可含跨样本与跨滞后的混合项，也可有常数项。

与原证明相比，总预算由 $r^2/m^2$ 放宽为 $r^2/m$，单个坐标保留 $r^2/m^2$ 的上限。关键是将导数检验随机分散到许多坐标上。

## 2. 局部化的导数表示

任给 $s>0$，可取一个与多项式无关、支撑于 $[-s,s]$ 的离散分布 $\nu$，使得对 $Z\sim\nu$ 及任意次数不超过 $m$ 的实多项式 $f$，
$$
 \mathbb E|Z|\le s/m,\qquad
 |f'(0)|^2\le (4m/s)^2\mathbb E|f(Z)|^2 .                    \tag{2}
$$

构造如下。取不小于 $3m$ 的最小奇数 $N$，记 $x_j=\cos(\pi j/N)$，$0\le j\le N$。以 $L_j$ 表示这些点的 Lagrange 基函数，$\lambda_j=L'_j(0)$。有 $\sum_j|\lambda_j|=N$。事实上节点多项式 $P(x)=\prod_j(x-x_j)$ 为偶多项式，$\lambda_j=-P(0)/(x_j^2P'(x_j))$，符号交替。Chebyshev 多项式 $T_N(x_j)=(-1)^j$，所以总绝对值正好为 $|T_N'(0)|=N$。

取不小于 $m$ 的最小奇数 $M$，令
$$
 W(x)=\left(\frac{\sin(M\arcsin x)}{M x}\right)^2,\qquad W(0)=1.
$$
它是次数 $2(M-1)\le2m$ 的偶多项式，$0\le W\le\min(1,1/(M^2x^2))$，因 $|\sin(Mt)|\le M|\sin t|$。故 $|x|W(x)\le1/M$。对 $W(x)f(sx)$ 使用上述插值，
$$
 s f'(0)=\sum_j\lambda_j W(x_j) f(sx_j).
$$
在 $s x_j$ 处放概率 $|\lambda_j|W(x_j)/N$，余量放到零，即得 $\nu$。由柯西不等式和 $N\le4m$ 得 (2)。

## 3. 同一个随机中心同时支付偏差与方差

取任何满足 (1) 约束的向量 $u$。令 $s=r/16$，$Z_h$ 独立同分布为 (2) 的 $\nu$，另取相互独立且与 $Z$ 独立的 Bernoulli 变量 $\xi_h$，成功概率 $p_h=m^2u_h/(4r^2)$。注意
$$
 p_h\le1/4,\qquad \sum_h p_h\le m/4,\qquad
 \theta_h=\xi_h Z_h,\qquad \mathbb E\sum_h|\theta_h|\le s/4.
$$
定义 $E_h=\{\sum_{j\ne h}|\theta_j|\le s\}$，有 $\Pr(E_h)\ge3/4$。若 $E_h$ 成立，则固定其他坐标并令 $\theta_h$ 遍历 $[-s,s]$ 时，
$$
 V(\theta)=T_*+\sum_j\theta_j H_j
$$
始终为原模型的可行真值，因为 $\|\sum_j\theta_j H_j\|_{\rm op}\le4s=r/4$。这样的矩阵还满足 $V(\theta)\succeq T_0+rI/4\succeq T_*/2$。

记 $B_h(\theta)$ 为第 $h$ 个坐标的估计偏差，$\alpha_h(\theta)$ 是该坐标估计均值对自身坐标的偏导数。置 $\theta^{(-h)}$ 为将第 $h$ 项清零的向量。把 (2) 用于 $f(v)=B_h(\theta^{(-h)}+v e_h)$，有
$$
 \sum_h \omega_h p_h \mathbb E\big[
 \mathbf1_{E_h}(1-\alpha_h(\theta^{(-h)}))^2\big]
 \le (4m/s)^2\sum_h\omega_h
       \mathbb E[\mathbf1_{E_h}\xi_h B_h(\theta)^2]
 \le (4m/s)^2 R .
$$
最后一步对同一个 $\theta$ 的各项求和。只要有贡献就有 $\sum_j|\theta_j|\le2s$，此时总偏差平方不超过 $R$。不可行点上的带指示量表达式约定为零。代入 $p_h$ 便得
$$
 \sum_h\omega_h u_h\mathbb E[
 \mathbf1_{E_h}(1-\alpha_h(\theta^{(-h)}))^2]\le C R .       \tag{3}
$$

在 $\sum|\theta_j|\le s$ 上，单坐标方向的 $n$ 样本得分方差至多
$$
 \frac n2 \|(V(\theta)_{SS})^{-1/2}(H_h)_{SS}(V(\theta)_{SS})^{-1/2}\|_F^2
 \le 4n m_h/b^2 .
$$
假设 $R$ 有限，否则结论显然。高斯似然比在内部点可作 $L^2$ 求导，故 $\alpha_h$ 等于估计量与得分的协方差。按 [单路径证明](low-degree.md) 的柯西不等式逐项求和，$\sum_h\omega_h\alpha_h(\theta)^2/(nm_h)\le4R/b^2$。现在用 $\xi_h=0$ 的情形，
$$
\begin{aligned}
 &\sum_h\omega_hu_h\mathbb E[\mathbf1_{E_h}\alpha_h(\theta^{(-h)})^2]\\
 &=\sum_h\frac{\omega_hu_h}{1-p_h}
    \mathbb E[\mathbf1_{E_h}(1-\xi_h)\alpha_h(\theta)^2]
 \le \frac{16R}{3b^2}.                                      \tag{4}
\end{aligned}
$$
这里 $E_h$ 与 $\xi_h$ 独立，且 $E_h$ 同 $\xi_h=0$ 蕴含 $\|\theta\|_1\le s$。由于 $\Pr(E_h)\ge3/4$，合并 (3)、(4) 和 $1\le2(1-\alpha)^2+2\alpha^2$ 即得 (1)。此处无需在好事件上重新归一化。

## 4. 应用于四段风险平台

取 v11 的 $K=\lceil q^{5/2}\rceil$、$L=\log(2K)$，$\log d\asymp q$，每个实现的 $b\ge1-1/\sqrt2$。在 $K$ 个例外坐标上均取 $u_h=\min(1/n,r^2/(Km))$，其余取零。若 $m\le K$，这给出
$$
 \boxed{\displaystyle R/d\gtrsim\min(K/n,r^2/m).}               \tag{5}
$$
特别地，在 $q^2L\le nr^2\le K$ 的整个区间内，原始样本总次数至多 $D$ 的多项式估计器满足
$$
 \frac{R}{\mathcal M_S}\gtrsim
 \max\left(1,\frac{\log d}{1+D}\right).
$$
取 $m=\max(1,\lfloor D/2\rfloor)$ 即可，$m>K$ 时只需平凡的 $R/\mathcal M_S\ge1$。于是每个固定倍数的近最优多项式估计器都必须有 $D=\Omega(\log d)$。常数可依赖给定倍数。此结论将单坐标的必要次数 $\Omega(\sqrt{\log d})$ 提到对数量级。若 $K<nr^2\le Kq$，同理有 $R/\mathcal M_S\gtrsim\max(1,\min\{Kq/(nr^2),q/(1+D)\})$。

该结论没有断言所需的计算时间。投影、阈值等非多项式规则不受这个次数限制。它也没有证明一般同差尺之间的风险比增长。若 $m=1$ 且观测谱有常数下界，(1) 正是坐标预算 $G$ 的常数倍下界，配合 v11 的上界，得到 $G$ 与最优仿射样本协方差估计量的风险同阶。
