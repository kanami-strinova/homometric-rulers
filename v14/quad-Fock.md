# 二次全纯映射的高斯积分与奇异值压缩

2026 年 12 月 17 日。以下补全 [reverse.md 第 3 节](reverse.md) 的停止方法在跨块二次映射中的应用。第 2 节独立证明奇异值变换的密度界。第 3 节另给无附加权重时的积分推论。

## 1. 有界区域的 Fock 积分

令 $1\le k\le n$，$p\ge1$，$I_k/2\preceq C\preceq I_k$ 为实对称矩阵。$S,B$ 是独立实 $k\times n$ 随机矩阵，各列独立且服从 $N(0,C^{-1})$。取 $X\in\mathbb R^{k\times p}$，$\|X\|_{\rm op}\le1$，以及 $T=S+\mathrm iB$。写
$$
 Z(T)=\frac{c}{\sqrt n}TT^\top X,\qquad
 F(T)=\mathbb E_g|f(Z(T)+g/3)|^2 .
$$
此处 $T^\top$ 不取共轭。$g$ 是 $k\times p$ 标准复高斯矩阵，每个元素的实、虚部方差各为 $1/2$，与 $T$ 独立。全纯多项式 $f$ 满足 $\|f\|_{\mathcal F}^2=\mathbb E|f(g)|^2\le1$。下文没有下标的矩阵范数均为算子范数。

取
$$
 K\ge32,\quad R=K\sqrt n,\quad |c|\le(64K)^{-1},\qquad
 E=\{\|S\|\le R,\ \|B\|\le R\}.
$$
则对 $q=1,2,3,4$ 均有
$$
 \boxed{\displaystyle
 \mathbb E[\mathbf1_E F(T)^q]\le 2\|f\|_{\mathcal F}^{2q}\le2.}          \tag{1}
$$
特别 $q=2$ 给出所需界。以下令 $q$ 个独立复高斯副本分别进入 $q$ 个因子，避免对 $f$ 本身作高次矩假设。

### 1.1 联合映射的导数

令 $W$ 为标准复高斯 $k\times n$ 矩阵，$A=\sqrt2 C^{-1/2}$，则 $AW$ 与 $T$ 同分布，$\|A\|\le2$。设 $g_1,\ldots,g_q$ 为独立的标准复高斯，均与 $W$ 独立。定义
$$
 \Psi(W,g_1,\ldots,g_q)=\big(Z(AW)+g_j/3\big)_{j=1}^q,\qquad
 P(y_1,\ldots,y_q)=\prod_{j=1}^q f(y_j).
$$
左边积分就是 $\mathbb E[\mathbf1_E |P(\Psi)|^2]$。两映射均全纯，$\Psi(0)=0$。用各矩阵 Frobenius 范数的平方和定义直和空间的 Hilbert 范数。

在 $\|\Re AW\|,\|\Im AW\|\le2R$ 上有 $\|T\|\le4R$。沿复增量 $H$，
$$
 \left\|\frac{c}{\sqrt n}\big((AH)T^\top+T(AH)^\top\big)X\right\|_F
 \le16K|c|\,\|H\|_F .
$$
故 $\Psi$ 对 $W$ 的导数范数至多 $16\sqrt q K|c|$，对全部 $g_j$ 的联合导数恰为三分之一倍恒等。由 Cauchy–Schwarz，
$$
 \|\Psi'\|_{\rm op}^2\le q(16K|c|)^2+1/9\le1 .
$$
此处导数的算子范数使用上述 Hilbert 范数，与 $p$ 无关。

### 1.2 补足随机积分

把输入换成独立标准复布朗运动 $\mathcal W_t=(W_t,g_{1,t},\ldots,g_{q,t})$，时间一的分布与上述输入相同。令 $\tau$ 为 $\|\Re AW_t\|$ 或 $\|\Im AW_t\|$ 首次达到 $2R$ 的时间与一的较小值。置
$$
 M_t=\Psi(\mathcal W_{t\wedge\tau}),\qquad
 J_t=\mathbf1_{\{t\le\tau\}}\Psi'(\mathcal W_t).
$$
由全纯性和复布朗运动的纯二次协变差为零，Itô 公式给出 $dM_t=J_t\,d\mathcal W_t$。因 $J_tJ_t^*\preceq I$，取独立标准复布朗运动 $\widetilde W_t$，维数同输出，令
$$
 N_t=M_t+\int_0^t (I-J_sJ_s^*)^{1/2}\,d\widetilde W_s .
$$
有 $d[N,N^\top]_t=0$，$d[N,N^*]_t=I\,dt$，故实虚坐标合并后的实括号是 $I\,dt/2$。于是 $N_1$ 为标准复高斯。也可将 $N$ 实化为 $\widehat N$，对每个确定实向量 $v$，用 Itô 公式验证 $\exp(\mathrm i v^\top\widehat N_t+t\|v\|_2^2/4)$ 为有界鞅，直接读出末值特征函数。

条件于原输入的整个路径，补足项为中心圆对称复高斯，所有正次全纯矩为零。因此
$$
 P(M_1)=\mathbb E[P(N_1)\mid\mathcal W],\qquad
 \mathbb E|P(M_1)|^2\le\mathbb E|P(N_1)|^2=\|f\|_{\mathcal F}^{2q}.
$$
补足项的系数仅依赖原路径，这保证了所用的条件高斯性。

### 1.3 从停止回到末值

设 $U_t=\Re AW_t$，或 $U_t=\Im AW_t$。对固定实单位向量 $u,v$，$u^\top U_tv$ 是单位时间方差至多二的一维布朗运动。在两个单位球面上分别取大小至多 $9^k,9^n$ 的 $1/4$ 网，算子范数由网格双线性型最大绝对值的两倍控制。由一维指数鞅最大不等式，
$$
 \Pr\left(\sup_{t\le1}\|U_t\|\ge x\right)
 \le 2\cdot9^{k+n}\exp(-x^2/16).
$$
给定全部末值，$U_t$ 分布为 $tU_1$ 加独立布朗桥。桥与 $U'_t-tU'_1$ 同分布，后者最大范数至多 $2\sup_t\|U'_t\|$，其中撇号表示独立副本。因此两座桥中任一最大范数达到 $R$ 的条件概率至多
$$
 4\cdot 9^{2n}e^{-K^2 n/64}<1/2 .
$$
当末值在 $E$ 中且两座桥都严格小于 $R$ 时，$\tau=1$，所以 $M_1=\Psi(\mathcal W_1)$。在每个这样的末值上都有至少一半的条件概率保留原多项式取值。取期望即得 (1)。没有截断 $g_j$ 的末值，也没有对输入维数 $kp$ 作并集估计。

## 2. 压缩奇异值后的密度

令 $h=R/2$，定义严格递增函数
$$
 s(b)=
 \begin{cases}
 b,&0\le b\le h,\\
 2h-h^2/b,&b>h .
 \end{cases}
$$
它在 $h$ 处左右导数都为一，从 $[0,\infty)$ 双射到 $[0,R)$。对实 $k\times n$ 矩阵 $B$，记奇异值为 $b_1\ge\cdots\ge b_k\ge0$。保持左右奇异向量不变，将每个 $b_i$ 替换为 $s_i=s(b_i)$ 得 $B'=\mathcal C(B)$。设
$$
 H(B)=\sum_{i:b_i>h} b_i^2,\qquad \beta=\frac6{eK^2},
 \qquad \phi_C(B)=\frac{\det(C)^{n/2}}{(2\pi)^{kn/2}}
 e^{-\operatorname{tr}(CBB^\top)/2}.
$$
**密度比较。** 对 $D\ge 2\beta$，在 $\|B'\|<R$ 处以 $B=\mathcal C^{-1}(B')$ 计算 $H(B)$，有
$$
 \boxed{\displaystyle
 \frac{d\,\mathcal C_\#(e^{-D H(B)}\phi_C(B)\,dB)}{dB'}(B')
 \le e^{-D H(B)/2}\,\phi_C(B').}                                 \tag{2}
$$
外部推前密度为零。这里 $D$ 是标量。事实上未加权时的密度比也至多 $e^{\beta H(B)}$。

**Jacobian。** 先取满行秩且奇异值互异的矩阵。左右正交变换保持体积，可在 $[\operatorname{diag}(b),0]$ 处计算微分。对角线方向因子为 $s'(b_i)$。右奇异向量与其余 $n-k$ 个方向旋转时，每一维的因子为 $s_i/b_i$。对 $i<j$，左右两侧无穷小旋转参数 $a,b$ 对应的两个非对角增量为 $(a b_j-b b_i,-a b_i+b b_j)$，这个二乘二变换的行列式绝对值为 $b_i^2-b_j^2$。压缩后以 $s_i,s_j$ 替换即可。所有方向合计维数 $k+k(n-k)+k(k-1)=kn$，故正的 Jacobian 为
$$
 J(B)=\prod_i s'(b_i)
       \prod_i(s_i/b_i)^{n-k}
       \prod_{i<j}\frac{s_i^2-s_j^2}{b_i^2-b_j^2}.                \tag{3}
$$

置 $r_i=\max(1,b_i/h)$。则 $s'(b_i)=r_i^{-2}$，$s_i/b_i\ge r_i^{-1}$。对 $b_i>b_j$，因 $s'$ 非增，
$$
 \frac{s_i^2-s_j^2}{b_i^2-b_j^2}
 =\frac{s_i-s_j}{b_i-b_j}\frac{s_i+s_j}{b_i+b_j}
 \ge r_i^{-2}r_i^{-1}=r_i^{-3}.
$$
该下界不含奇异值间隙。两奇异值趋于同一正值 $b$ 时，比值趋于 $s'(b)s(b)/b$。若均趋于零，比值为一。跨越 $h$ 时同样成立，因为 $s'$ 连续。恰等于 $h$ 的项可归入未压缩组。奇异值重复或为零的矩阵组成零测集，变换及其逆均保持这些性质，因此在正则集上换元足以证明密度界。

从 (3) 得
$$
 \log J(B)^{-1}
 \le\sum_i[2+n-k+3(k-i)]\log r_i
 \le 3n\sum_i\log r_i
 \le\frac{3n}{2eh^2}\sum_{b_i>h} b_i^2=\beta H(B).
$$
最后一步用 $\sup_{r\ge1}\log(r)/r^2=1/(2e)$。同时 $BB^\top-B'B'^\top\succeq0$，故 $\phi_C(B)\le\phi_C(B')$，这里不需要 $C$ 与 $BB^\top$ 可交换。于是
$$
 e^{-D H(B)}\phi_C(B)J(B)^{-1}
 \le e^{-(D-\beta)H(B)}\phi_C(B'),
$$
得到 (2)。例如 $D=1$ 和 $K\ge32$ 已足够。

## 3. 额外推论，无附加权重的平滑压缩

本节取 $K\ge64$。记推前概率相对于原高斯概率的密度比为 $w$，在 $\|B'\|\ge R$ 时置零。由第 2 节，换元一次给出
$$
 \int w(B')^2\phi_C(B')\,dB'=\mathbb E_B w(\mathcal C(B))
 \le\mathbb E_B e^{\beta H(B)}.
$$
令 $\Delta(B)$ 为 $B$ 到算子范数球 $\{\|A\|\le h/2\}$ 的 Frobenius 距离。对任意该球内的 $A$，分别在 $B$ 的各对奇异向量上测试 $B-A$，得
$\|B-A\|_F^2\ge\sum_{b_i>h}(b_i-h/2)^2\ge H(B)/4$。第 1.3 节网格界取 $x=R/4$，得 $\Pr(\Delta=0)\ge1/2$。作为标准实高斯坐标的函数，$\Delta$ 的 Lipschitz 常数至多 $\sqrt2$。

简述所需尾界。取独立标准实高斯向量 $U,V$，沿 $U_t=U\cos t+V\sin t$，$0\le t\le\pi/2$，对 Lipschitz 常数至多 $\sqrt2$ 的函数 $a$ 积分其导数。因 $\dot U_t$ 与 $U_t$ 独立，对指数函数使用 Jensen 得
$$
 \mathbb E e^{\lambda(a(V)-a(U))}
 \le e^{\pi^2\lambda^2/4}.
$$
非光滑时先卷积平滑再取极限。取 $a$ 为上述距离函数，使用独立副本距离为零的概率至少一半，再优化 $\lambda$，得 $\Pr(\Delta>x)\le2e^{-x^2/\pi^2}$。因此
$$
 \|w\|_{L^2(\phi_C)}^2\le\mathbb E e^{4\beta\Delta^2}
 \le 1+\frac{8\beta}{1/\pi^2-4\beta}\le2 .
$$
同一推论对 $S$ 成立。由独立性、换元、Cauchy–Schwarz 和 (1) 中 $q=4$，
$$
 \mathbb E F\big(\mathcal C(S)+\mathrm i\mathcal C(B)\big)^2
 \le\|w\|_{L^2(\phi_C)}^2\big(\mathbb E[\mathbf1_E F(T)^4]\big)^{1/2}
 \le2\sqrt2 .
$$
若仅压缩 $B$ 并保留 $\mathbf1_{\{\|S\|\le R\}}$，右端可改为二。此推论只用于上述严格递增的平滑压缩，硬截断可能产生边界质量。
