# 用随机矩阵表示高斯似然核，按各点涉及的重数比较实验

2026 年 12 月 17 日，v13 发布之后的证明草案。[v13 模型](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/sparse-lift.md) 中取中心 $I_d$，$0<r\le1$。完整尺 $S$ 有 $p$ 个点，$n$ 个样本。令 $V_h$ 为观测坐标中第 $h$ 滞后的对称指示阵除以 $\sqrt{c_h}$，$c_h=(2-\mathbf1_{h=0})m_h$。这些矩阵 Frobenius 正交归一。置 $x_h=\sqrt{c_h}(t_h-t_h^0)$，$D(x)=\sum_h x_h V_h$，$E(x)$ 为完整 Toeplitz 位移，$D(x)=E(x)_{SS}$。写
$$
 \ell=\left\|\sum_h V_h^2\right\|_{\rm op},\qquad
 \mathcal G_\sigma=\inf_{\widehat T}\sup_x
 \mathbb E\|\widehat T(x+\sigma g/\sqrt n)-(I_d+E(x))\|_F^2,\quad g\sim N(0,I_d).
$$
$x$ 在原参数集内，$\mathcal G_\sigma$ 对同差类相同。由迹、非负矩阵行和及每行每个正滞后至多两项，
$$
 d/p\le\ell\le\max_{i\in S}\sum_{k\in S}1/m_{|i-k|}\le p .
$$
**定理。** 对固定 $\sigma\ge1$，有绝对常数 $C$ 及只依赖 $\sigma$ 的 $C_\sigma$，当
$$
 n\ge C\ell\log^2(4d),\qquad
 \boxed{\mathcal G_\sigma\le C_\sigma\mathcal M_S .}                  \tag{1}
$$
该式保证用平移数据能达到协方差规则的风险量级。对 $d=j^8,p\asymp j^6,n=j^5$，若最大加权和为 $O(j^{5-\varepsilon})$，(1) 即适用。平均加权和为 $(2d-1)/p$，不能当作最大值。

## 1. 随机设计的好集合

设实对称矩阵 $B_h$ 满足 $B(z)=\sum z_h B_h$，$\|B(z)\|_F\le\|z\|_2$，$\|\sum B_h^2\|_{\rm op}\le\ell$，$1\le\ell\le p\le d$。置 $m=\lceil n/2\rceil$，$G$ 为 $p\times m$ 标准复高斯矩阵（实虚独立且方差各 $1/2$）。有
$$
 \mathcal D=\{G:\sup_{\|z\|_2\le1}\|B(z)G\|_F\le 2\sqrt m\},
 \qquad \Pr(G\in\mathcal D)\ge1/2 .                                  \tag{2}
$$
$z$ 可为复向量。写 $L_g z=B(z)g$。单列 $L_g$ 是矩形高斯级数，$\mathbb E L_g^* L_g\preceq I$，$\mathbb E L_g L_g^*=\sum B_h^2\preceq\ell I$。对矩形级数作 Hermitian 膨胀，矩阵高斯级数尾界给
$\Pr(\|L_g\|>s)\le 2(p+d)\exp[-s^2/(2\ell)]$。取 $R=C_1\ell\log(4d)$，截断到 $\|L_g\|^2\le R$。截断后的独立正半定矩阵 $L_g^*L_g$ 上界 $RI$，总期望至多 $m I$。矩阵 Chernoff 给和的最大特征值超过 $3m$ 的概率至多 $d(e^2/27)^{m/R}$。未计项的总迹期望至多 $dm\mathbb E[\|L_g\|^2\mathbf1_{\|L_g\|^2>R}]\le m/16$，用上述尾界积分并增大 $C_1$ 即可。Markov 不等式给 (2)。这里不要求所有列同时截断成功。

## 2. 似然核的截断积分界

用实对称基点 $I_p$，取 $2m$ 个实样本。不足偶数时补的那一个样本由原规则忽略。令 $\nu$ 为 $z=\tau(g+ig')/\sqrt n$ 的分布，$g,g'$ 是独立标准实高斯向量，$\tau>0$ 足够小。只在
$U=\{z:\|B(z)\|_{\rm op}\le1/4\}$ 上积分，测度 $\nu_0=\mathbf1_U\nu$ 不归一化。协方差为 $I_p+B(z)$ 的复高斯密度与标准密度之比写成 $l_z$（延拓实样本的密度，非复观测分布）。由高斯积分及解析延拓，
$$
 \mathbb E_I[l_z\overline{l_w}]
 =\det(I-B(w)^*B(z))^{-m}
 =\mathbb E_G\exp\{\langle B(w)G,B(z)G\rangle_F\}.                  \tag{3}
$$
内积第一项共轭。第一式的密度平方可积性来自 $\|(I+B(z))^{-1}-I\|_{\rm op}\le1/3$。第二式先在 Hermitian 矩阵 $A$ 上算 $\mathbb E_g e^{g^*Ag}=1/\det(I-A)$，再延拓到 $\|A\|_{\rm op}<1$，逐列相乘。这里两个位置的乘积模至多 $1/16$。

**断言。** 式 (3) 的核在 $L^2(\nu_0)$ 上的算子范数至多绝对常数。因此对任意平方可积的统计量 $f$（可为矩阵值），
$$
 \int_U\|\mathbb E_I[f\,l_z]\|^2\,d\nu(z)
 \le C_2\mathbb E_I\|f\|^2.                                         \tag{4}
$$
这一步使用积分算子与伴随的乘积，核原本就是似然比的 Gram 矩阵。各固定维数的核在所用区域有界，积分可交换。

固定 $G$，令 $G_0$ 为其到闭凸集合 $\mathcal D$ 的 Frobenius 投影，$R_G=G-G_0$。在正定核的偏序下
$$
 e^{\langle B(w)G,B(z)G\rangle}
 \ \preceq\ e^{8m\,w^* z}
                e^{2\langle B(w)R_G,B(z)R_G\rangle}.                \tag{5}
$$
先对线性映射用 $(A+B)^*(A+B)\preceq2A^*A+2B^*B$ 和 (2)。再对内积核逐点取指数，偏序保持由幂级数和 Schur 乘积定理得到。此处不是对复数值取大小顺序。

右边第一个核在整空间 $L^2(\nu)$ 上的范数为一，因复单项式彼此正交，按多重指标 $\lambda$ 的特征值为 $(16m\tau^2/n)^{|\lambda|}$，其余正交补上为零。压缩到 $U$ 不增范数。第二个核为正定核，其对角线不超过 $\exp(\|R_G\|_F^2/8)$。两个核的逐点乘积的算子范数至多这个数。具体地，把第二核写为特征向量映射的内积，先将标量函数逐点乘该向量，再对各坐标施加第一算子，最后用乘法映射的伴随即可。

到 $\mathcal D$ 的距离是标准复高斯空间中一 Lipschitz 函数，中位数为零，由高斯等周不等式有 $\Pr(\|R_G\|_F>t)\le e^{-t^2}$。故 $\mathbb E\exp(\|R_G\|_F^2/8)$ 有绝对上界。将 (5) 积分就得 (4)。若只在好集合上比较而直接舍弃坏集合，似然比二阶矩可能过大，不能代替这里的距离估计。

## 3. 实现平移规则

令 $T_*=(1+3r/4)I_d$，$\alpha=\tau/\sigma$，使 $\alpha\le1/32$。将近最优协方差规则投影到闭算子球，记为 $f$，平方风险至多 $2\mathcal M_S$。给定 $Y=x+\sigma g/\sqrt n$，另取独立标准 $g'$，置 $A=\alpha D(Y+i\sigma g'/\sqrt n)$。在 $\|A\|_{\rm op}\le1/8$ 时，输出 $f$ 在复协方差 $(1+3r/4)I_p+A$ 下积分均值的实部，否则输出 $T_*$。最后减 $T_*$、除以 $\alpha$ 再加 $I_d$。辅助随机化可取条件期望消除。

分析时，$T'=T_*+\alpha E(x)$ 合法，$V=T'_{SS}\succeq I_p$。取 $B_h=V^{-1/2}V_h V^{-1/2}$，则 $\|B(z)\|_F\le\|z\|$ 且 $\sum B_h^2\preceq V^{-1/2}(\sum V_h^2)V^{-1/2}\preceq\ell I$。接受事件蕴含 $\|V^{-1/2}(A-\alpha D(x))V^{-1/2}\|_{\rm op}\le1/4$。该复误差矩阵正为 $B(z)$。白化后在 (4) 使用 $f-T'$，接受部分的未归一化风险至多 $2C_2\mathcal M_S$。由实虚两部的矩阵高斯尾界，拒绝概率至多 $4p\exp[-c n/(\ell\tau^2)]\lesssim1/n$，这里用 $\ell\le d$ 与 (1) 的样本条件。拒绝损失至多 $dr^2$，可由 [v10 第 4 节](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v10/main.tex) 的 $\mathcal M_S\gtrsim d\min(r^2,1/n)$ 吸收。复积分的常数项精确为原常数，因为复高斯延拓仍归一。缩放后即得 (1)。

## 4. 对同差比较的直接含义

把 (1) 用在 B，若 A 端已经能由 [v12 的秩反演](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v12/rank.md) 转到固定强度的平移试验，便可得到常数比较。例如在 A 中有集合 $U$，$|U|\le n/4$，每个距离至少固定正比例的点对接触 $U$。只用接触点对的乘积平均，其归一化伴随映射算子范数有界，所有系数矩阵秩至多 $2|U|$。由该稿及 [v11 平移估计](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/transfer/full_rank.md) 得到 $\mathcal M_A\lesssim\mathcal G_\sigma$。零滞后也要满足覆盖比例，这个例子本身要求 $p=O(n)$。有实际改进的用法是先删去易估计的滞后，将 (1) 的似然核论证仅用于其余方向。详见后续讨论。不能以零点处局部存在无偏规则替代统一风险证明。
