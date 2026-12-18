# 复高斯指数积分的输出截断引理

2026 年 12 月 17 日，独立推导。记号沿用 [kernel.md](kernel.md) 开头。本引理仅比较同一算子在全空间和截断区域上的范数，不假定随机输入为高斯或各分量独立。

## 1. 结论

设 $V_h$ 是 $p\times p$ 实对称矩阵，$0\le h<d$，按 Frobenius 内积正交归一。设
$$
D(z)=\sum_h z_h V_h,\qquad
\ell=\left\|\sum_h V_h^2\right\|_{\rm op},\qquad
1\le p\le d,\qquad L=\log(4d).
$$
于是 $\|D(z)\|_F=\|z\|_2$ 对复向量也成立，$\ell\ge d/p\ge1$。令 $m>0$，$\mu_m(dt)=(m/\pi)^d e^{-m\|t\|_2^2}dt$ 是 $\mathbb C^d$ 上的概率测度，每个复坐标方差为 $1/m$，实部、虚部方差各为 $1/(2m)$。

在任意概率空间 $(\Omega,\mathbb P)$ 上给定 $Z\in\mathbb C^d$ 和事件 $G$，只要求 $G$ 上 $\|D(Z)\|_{\rm op}\le R$。对 $q\in L^2(\mathbb P)$ 及固定常数 $c$ 定义
$$
(T^*q)(t)=\mathbb E\left[\mathbf1_G q\,e^{cm t^*Z}\right],\qquad
N=\|T^*\|_{L^2(\mathbb P)\to L^2(\mu_m)}.
$$
$q$ 可以依赖全部输入随机性。事件 $G$ 在取期望前固定，不随 $t$ 变化。截断输出用未重新归一化的限制测度。

**引理。** 存在绝对常数 $C_1$，对每个 $u>0$，令
$$
B(u)= C_1\left(|c|RL+\sqrt{\frac{\ell L^3}{m}}+\sqrt{\frac{u}{m}}\right).
$$
则
$$
\boxed{\displaystyle
\big\|\mathbf1_{\{\|D(t)\|_{\rm op}> B(u)\}}T^*\big\|^2
\le e^{-u}N^2.} \tag{1}
$$

**所需推论。** 固定 $c_0>0$，$|c|\le c_1$，$a=\min\{1,\sqrt{m/p}\}$。若
$$
R\le\delta a/L,\qquad ma^2=\min(m,m^2/p)\ge C_2\ell L^3, \tag{2}
$$
其中 $\delta$ 足够小、$C_2$ 足够大，均只依赖 $c_0,c_1$，则
$$
N\le(1-e^{-\kappa ma^2})^{-1/2}
\big\|\mathbf1_{\{\|D(t)\|_{\rm op}\le c_0 a\}}T^*\big\|
\le 2\big\|\mathbf1_{\{\|D(t)\|_{\rm op}\le c_0 a\}}T^*\big\|. \tag{3}
$$
事实上分别令 $C_1 c_1\delta,C_1/\sqrt{C_2},C_1\sqrt\kappa$ 不超过 $c_0/3$，并增大 $C_2$ 令 $\kappa ma^2\ge\log 2$。在 (1) 取 $u=\kappa ma^2$，对每个输入把输出平方范数按内外区域相加，再取上确界即可。若 $m\asymp n$，则 $n\ge C\ell L^6$ 和 $n^2\ge Cp\ell L^6$ 蕴含 (2) 的样本条件。只为本引理，两个幂次均可降至三，也无须 $n\le p$。

## 2. 高斯平移后的单个方向

在 $G$ 上 $\|Z\|_2=\|D(Z)\|_F\le\sqrt p R$，所以核平方可积，$N<\infty$。若 $N=0$ 结论显然。对任意 $\|q\|_2=1$ 置 $F=T^*q$，引入质量至多一的测度
$$
d\nu_q(t)=|F(t)|^2\,d\mu_m(t)/N^2.
$$
统一用 $N$ 归一化能避开极大向量是否存在的问题，也给出对所有输入一致的外部算子范数界。

对 $s\in\mathbb C^d$，有
$$
F(t+s)=T^*\left(q\mathbf1_G e^{cm s^*Z}\right)(t).
$$
输入再乘一次 $\mathbf1_G$ 确保在 $G$ 外无需任何指数矩。对实部配方并平移高斯密度，
$$
\begin{aligned}
\int e^{2m\Re(s^*t)}\,d\nu_q(t)
&=e^{m\|s\|^2}\frac{\|F(\cdot+s)\|_{L^2(\mu_m)}^2}{N^2}\\
&\le\exp\left(m\|s\|^2+2m|c|\mathop{\rm ess\,sup}_{G}|s^*Z|\right).
\end{aligned}
$$
对实向量 $w\ne0$，记 $h(w)=|c|\mathop{\rm ess\,sup}_{G}|w^T Z|$。取 $s$ 为 $\pm w$ 或 $\pm iw$ 的正倍数，优化倍数，得对 $X=\Re t,\Im t$ 任一项及 $x>0$，
$$
\nu_q\{|w^TX|>h(w)+x\}\le 2\exp(-mx^2/\|w\|_2^2). \tag{4}
$$
其中优化倍数为 $x/\|w\|^2$。零向量的相应事件为空。

## 3. 实二次型指标集的覆盖数

定义
$$
\mathcal W=\{w(v)=(v^T V_hv)_h:v\in\mathbb R^p,\ \|v\|=1\}\cup\{0\}.
$$
由 Bessel 不等式，$\|w(v)\|_2\le\|vv^T\|_F=1$。对 $w,w'\in\mathcal W$，有
$$
h(w-w')\le 2|c|R. \tag{5}
$$
这来自 $w(v)^TZ=v^TD(Z)v$。因此选网时需要控制的是指标向量之间的欧氏距离。

若 $g\sim N(0,I_d)$，则
$$
\mathbb E\sup_{w\in\mathcal W} w^T g\le\mathbb E\|D(g)\|_{\rm op}
\le C\sqrt{\ell L}.
$$
给出后一界的矩证明。置 $Y=D(g)$，对标准正态分部积分，
$$
\mathbb E\operatorname{tr}Y^{2k}
=\sum_h\sum_{i=0}^{2k-2}\mathbb E\operatorname{tr}(V_hY^iV_hY^{2k-2-i})
\le (2k-1)\ell\,\mathbb E\operatorname{tr}|Y|^{2k-2}.
$$
对角化 $Y$ 后，用加权算术几何平均界住 $|\lambda_a|^i|\lambda_b|^{2k-2-i}$，再用 $(V_h)_{ab}^2=(V_h)_{ba}^2$ 即得上界。$k=1$ 直接用迹。迭代到 $k=\lceil L\rceil$，取 $2k$ 次根即可。

因而对 $0<r\le1$，$\mathcal W$ 有中心仍在集合内的 $r$ 网，其大小 $M(r)$ 满足
$$
\log M(r)\le C\ell L/r^2. \tag{6}
$$
为明确常数所依赖的量，取极大 $r$ 分离集 $w_1,\ldots,w_M$。若 $M\ge2$，比较 $X_i=w_i^Tg$ 与独立 $Y_i\sim N(0,r^2/2)$。前者两两增量方差至少为后者的 $r^2$，故 $\mathbb E\max X_i\ge\mathbb E\max Y_i\gtrsim r\sqrt{\log M}$。这一步可直接将最大值平滑为 $\beta^{-1}\log\sum_i e^{\beta z_i}$，对独立过程的 $\sqrt t X+\sqrt{1-t}Y$ 求期望并分部积分。导数为
$$
\frac\beta4\mathbb E\sum_{i,j}\pi_i\pi_j
\left(\mathbb E(X_i-X_j)^2-\mathbb E(Y_i-Y_j)^2\right)\ge0,
$$
其中 $\pi_i=e^{\beta z_i}/\sum_j e^{\beta z_j}$。令 $\beta$ 趋于无穷即得比较。独立正态最大值下界由一维尾积分给出，例如先用阈值 $r\sqrt{\log M}/2$，其超越概率随 $M$ 趋于一，最大值的负部期望至多 $O(r2^{-M})$，有界的 $M\ge2$ 用两项即可。结合上面的高斯宽度即得 (6)。

## 4. 有限层连接及剩余尺度

令 $J=\lceil\log_2(4d)\rceil$，$r_k=2^{-k}$，$\mathcal W_0=\{0\}$。对 $1\le k\le J$ 取满足 (6) 的 $r_k$ 网 $\mathcal W_k$，大小记为 $M_k$。每个 $w\in\mathcal W_k$ 选定一个 $\pi_k(w)\in\mathcal W_{k-1}$，使 $\|w-\pi_k(w)\|_2\le r_{k-1}$。第一级使用 $\|w\|_2\le1$。

对每条边分别在 $X=\Re t,\Im t$ 上用 (4)、(5)。除去 $\nu_q$ 质量至多 $e^{-u}/2$ 的集合，所有边同时满足
$$
|(w-\pi_k(w))^T X|\le 2|c|R+
r_{k-1}\sqrt{\frac{u+\log(8\cdot2^kM_k)}{m}}. \tag{7}
$$
确实第 $k$ 层两个实向量、所有边的并集代价至多 $4M_k e^{-u}/(8\cdot 2^k M_k)$。沿父节点连至零，用 (6)、$\sum_{k\ge1}2^{-k}\sqrt{k}<\infty$ 和 $r_{k-1}=2r_k$ 得
$$
\max_{w\in\mathcal W_J}|w^TX|
\le 2J|c|R+CJ\sqrt{\frac{\ell L}{m}}+C\sqrt{\frac{u+1}{m}}. \tag{8}
$$
这里 $\sqrt{u/m}$ 前没有层数因子。确定性偏移仅按层付一次，故需要在有限层停止。

余项用坐标方向 $e_h$。有 $h(e_h)\le |c|\sqrt p R$。再由 (4) 对 $d$ 个坐标及实、虚两项作并集，除去 $\nu_q$ 质量至多 $e^{-u}/2$ 的集合，得到
$$
\|X\|_2\le\sqrt d\left(|c|\sqrt p R+
\sqrt{\frac{u+\log(8d)}{m}}\right).
$$
每个 $w\in\mathcal W$ 都与某个末层网点相距至多 $1/(4d)$。因此将 (8) 推广至整个 $\mathcal W$ 时，附加项至多
$$
\frac{\|X\|_2}{4d}
\le\frac{|c|R}{4}+\frac14\sqrt{\frac{u+\log(8d)}{dm}},
$$
其中用到 $p\le d$。这一步不需要再为无穷多个方向取并集。

最后，实对称性保证
$$
\|D(t)\|_{\rm op}
\le\|D(\Re t)\|_{\rm op}+\|D(\Im t)\|_{\rm op}
=\sup_{w\in\mathcal W}|w^T\Re t|+\sup_{w\in\mathcal W}|w^T\Im t|.
$$
合并两个例外集合、(8) 及余项，利用 $J=O(L)$ 和 $\ell\ge1$，可得 $\nu_q\{\|D(t)\|_{\rm op}>B(u)\}\le e^{-u}$。代回 $\nu_q$ 的定义并对单位输入取上确界，即证 (1)。

**适用边界。** $G$ 必须仅由输入决定，才能在第 2 节平移时保留同一个算子。若另有依赖 $t$ 的筛选，可以先按本引理处理固定输入事件，再单独核对输出区域。式 (3) 提供输出局部范数到全范数的比较，局部范数本身仍须由应用中的分布计算控制。
