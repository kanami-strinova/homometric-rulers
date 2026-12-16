# 全样本风险比上界的改进

无署名工作笔记，2026-12-16。以下推导以 [局部极小极大稿](https://github.com/kanami-strinova/homometric-rulers/blob/v6/v6/minimax/minimax.tex) 的观测模型为准。文中保留一个未解决区间。尚未形式化或送交外审。

## 1. 结果

$d\ge2$，每次观察实零均值高斯向量在完整尺 $S$ 上的限制，$n\ge1$ 次独立重复。实对称 Toeplitz 中心 $T_0$ 的主对角为 1，一阶副对角为 $a$，$|a|\le1/2$，其余项为零。未知矩阵 $T$ 遍历 $\|T-T_0\|_{\rm op}\le r$ 的所有正定 Toeplitz 矩阵，$0<r\le1$。$\mathcal M_S$ 是平方 Frobenius 损失下的极小极大风险。记

$$
H=T_0+rI,\quad \eta=\frac{1-2|a|+r}{1+r},\quad
\beta=\eta^{-3/2},\qquad L=\frac d{nr^2}.
$$

任意两个完整同差尺 $A,B$ 的 $m_h$ 相同。无须预算约束，存在绝对常数 $C$ 使

$$
\boxed{\displaystyle
\frac{\mathcal M_A}{\mathcal M_B}
 \le C\left(\beta+\log\left(1+\frac L{m_{\min}}\right)\right),\qquad
 m_{\min}=\min_h m_h.}
\tag{1}
$$

完整尺有 $m_{d-1}=1$，所以 (1) 的直接形式为 $\lesssim\beta+\log(1+L)$。下面的 (8) 可按实际分配的幅度收紧。与原稿的 $\beta+L$ 相比，样本不足造成的附加项降为对数。对任一固定常数 $c>0$，只要 $\log(1+L)\le c\beta$，就有 $\mathcal M_A/\mathcal M_B\lesssim_c\eta^{-3/2}$，覆盖所有多项式量级的 $L$ 及更大的范围。这个结果也适用于固定的具体同差对。无须 v5 的构造或三滞后测试。

## 2. 固定设计的预算问题

令 $\omega_0=d$，$\omega_h=2(d-h)$ 对 $h>0$。设 $c_h=(nm_h)^{-1}$，定义

$$
G=\max\left\{\sum_h\omega_h u_h:
       0\le u_h\le c_h,\quad\sum_h u_h\le r^2\right\}.
\tag{2}
$$

$u_h$ 是平方幅度。待证明的固定设计界为

$$
\frac{G}{C(\beta+\log(1+L))}\le\mathcal M_S\le18G.
\tag{3}
$$

对于上界，令 $\Delta_h=t_h-(t_0)_h$，由扰动矩阵第一列得 $\sum_h\Delta_h^2\le r^2$。逐坐标用全部样本中同一滞后的乘积平均估计 $t_h$，这是无偏估计且方差至多 $18c_h$。事实上 $\|T_S\|_{\rm op}\le3$，平均乘积的单样本对称二次型系数矩阵 $D$ 有 $\|D\|_F^2\le1/m_h$，方差为 $2\|T_S^{1/2}DT_S^{1/2}\|_F^2$。取任意 $s\ge0$。对于 $\omega_h\le s$ 只输出中心，对其余坐标把无偏估计与中心按 $1-s/\omega_h$ 和 $s/\omega_h$ 加权。每个偏差代价不超过 $s\Delta_h^2$，方差代价不超过 $18(\omega_h-s)_+ c_h$。于是

$$
\mathcal M_S\le18\inf_{s\ge0}
 \left(sr^2+\sum_h(\omega_h-s)_+ c_h\right)=18G.
$$

最后的等号可将坐标按权重递减排序，依次填满上限，令 $s$ 为预算刚好用完时的权重。若全部填满仍有余量，取 $s=0$。并列权重下任选顺序即可。

## 3. 自适应的截断高斯先验

取 (2) 的任一可行分配 $u\ne0$，只让 $I=\{h:u_h>0\}$ 中的扰动坐标变化。令 $B_0\ge1$，先从独立居中高斯分布出发，

$$
Z_h\sim N(0,v_h),\qquad v_h=\frac{u_h}{2048 B_0},\qquad h\in I.
$$

不在 $I$ 的坐标恒为零。对于 $0\le j<2d$，定义线性泛函

$$
\ell_j(z)=z_0+2\sum_{h=1}^{d-1}z_h\cos(\pi j h/d).
$$

这些是首行 $(z_0,z_1,\ldots,z_{d-1},0,z_{d-1},\ldots,z_1)$ 的 $2d$ 阶实对称循环矩阵的全部特征值。$T(z)$ 是其左上角主子矩阵。故 $\max_j|\ell_j(z)|\le b=r/4$ 蕴含 $\|T(z)\|_{\rm op}\le b$。

定义偶函数

$$
\psi(t)=
\begin{cases}
1,& |t|\le b/2,\\
\cos^2(\pi(|t|-b/2)/b),& b/2<|t|< b,\\
0,& |t|\ge b .
\end{cases}
$$

此函数为 $C^1$ 且对数凹，$\psi'$ 分段光滑且连续。在余弦过渡区，

$$
\psi(t)(-\log\psi(t))''=2\pi^2/b^2.
\tag{4}
$$

令 $\phi_v$ 为上述高斯密度，采用先验

$$
\pi(z)=Z_*^{-1}\phi_v(z)\prod_{j=0}^{2d-1}\psi(\ell_j(z)),\qquad
T=H-bI_d+T(z).
$$

先验归一化常数 $Z_*>0$，原点附近所有截断都等于 1。支撑紧，由循环嵌入及 $T(z)$ 第一列的范数界可见。所有参数都在原局部集合中，因为 $H-2bI_d\preceq T\preceq H$，并且 $T\succeq H/2$。固定其余坐标只会令下界适用于更小的子模型。

**截断代价引理。** 对每个 $h\in I$，先验 Fisher 信息对角满足

$$
(J_\pi)_{hh}\le v_h^{-1}+C_0\frac{d}{r^2}e^{-4B_0}
\tag{5}
$$

且 $C_0$ 是绝对常数。估计不要求 $Z_*$ 远离零。

证明时先去掉第 $j$ 个截断，保留高斯密度及其余所有截断，归一化后的概率记为 $\mu_{-j}$。若 $\ell_j$ 恒为零，原截断没有贡献。否则在高斯底测度下，对角白化再旋转，使 $\ell_j$ 成为一个标准高斯坐标乘以标准差 $\sigma_j$。其余截断乘积是整体中心对称的对数凹函数。对正交补坐标乘上其高斯密度再积分，用 [Saumard 与 Wellner 综述的定理 3.3](https://arxiv.org/pdf/1404.5886#page=13) 所述 Prékopa 边缘化定理，得到关于该标准坐标的偶对数凹权函数。仅有一个活动坐标时这一步直接成立。偶对数凹函数在正半轴上非增，因此重新加权后的绝对值尾概率不超过原高斯尾概率。这最后一步也可由非增权重与非减尾指示函数的协方差非正看出。于是

$$
\sigma_j^2\le4\sum_hv_h\le \frac{r^2}{512 B_0},\qquad
\mu_{-j}(|\ell_j|>b/2)\le 2e^{-b^2/(8\sigma_j^2)}\le2e^{-4B_0}.
$$

故 $\mathbb E_{\mu_{-j}}\psi(\ell_j)\ge1-2e^{-4B_0}\ge1/2$。由 (4) 得

$$
\mathbb E_{\pi}\left[(-\log\psi)''(\ell_j)\right]
\le \frac{8\pi^2}{b^2}e^{-4B_0}.
$$

在正密度区域对先验取负对数 Hessian 再求期望即为 Fisher 信息。为核对边界，沿每一坐标轴的截线，密度为紧支撑、连续可微、分段二次可微函数，一阶导数在支撑外为零，在各接合处连续。因此二阶导数的积分为零且无边界项。过渡区的对数奇性已被 (4) 控制，恒零的行直接忽略。每个 $\ell_j$ 的任一系数绝对值至多 2，故 (5) 可取 $C_0=1024\pi^2$。

## 4. 信息下界与风险比较

设 $D_h$ 是 $S$ 上第 $h$ 个滞后的 0–1 基矩阵。可先把 $a$ 变为非正数，交替符号共轭保留每个坐标的信息对角。归一化中心 $H_S/(1+r)$ 的逆矩阵 $K$ 是非负的最近邻路径级数，行和不超过 $1/\eta$。比较整数线上长度 $2j$ 的返回步数 $\binom{2j}{j}$ 得

$$
K_{ii}\le \sum_{j\ge0}\binom{2j}{j}\left(\frac{|a|}{1+r}\right)^{2j}
\le\eta^{-1/2}.
$$

由半正定性，每个元素至多 $\eta^{-1/2}$。$D_h$ 每行最多两个 1，所以 $(K D_h K)_{ij}\le2\eta^{-3/2}$。$D_h$ 的总质量不超过 $2m_h$，故单样本信息满足

$$
J_S(H)_{hh}=\frac{\operatorname{tr}(KD_hKD_h)}{2(1+r)^2}
\le2\beta m_h,\qquad J_S(T)_{hh}\le4J_S(H)_{hh}.
\tag{6}
$$

最后一步由 $T_S\succeq H_S/2$ 后使用逆矩阵张量积保序。对 $I$ 中每个参数沿对应坐标分部积分。对数联合密度的该坐标得分为 $S_h$，则 $\mathbb E[(\hat t_h-t_h)S_h]=1$，且 $\mathbb E S_h^2=n\mathbb E_\pi J_S(T)_{hh}+(J_\pi)_{hh}$。先验平移不影响此式。对一般矩阵估计器先作 Frobenius 正交投影至对称 Toeplitz 空间，有限风险时用截断及 $L^2$ 极限即可。由 Cauchy–Schwarz 及 (5)、(6)，

$$
\mathcal M_S\ge
\sum_{h\in I}\frac{\omega_h u_h}
 {8\beta+2048B_0+C_0(d/r^2)u_h e^{-4B_0}}.
\tag{7}
$$

所有坐标在同一先验下求和。此处用了 $nm_hu_h\le1$，无需信息矩阵整体满足同样的对角上界。

对 (2) 的最优解取 $B_0=1+\log(1+(d/r^2)\max_h u_h)$。则

$$
\frac{\mathcal M_A}{\mathcal M_B}
\lesssim\beta+\log\left(1+\frac d{r^2}\max_h u_h\right)
\le\beta+\log(1+L/m_{\min}).
\tag{8}
$$

这就证明了 (1) 和 (3)。还可在 (7) 中先去掉贡献很小的最大幅度坐标，只要保留原目标值的固定正比例。这样极少数末端滞后的重数为 1 时未必需要按最坏重数付费。

## 5. 依赖实际支撑的加强

式 (7) 的指数项可以保留实际能量 $s_u=\sum_hu_h/r^2\le1$，即将 $e^{-4B_0}$ 改成 $e^{-4B_0/s_u}$。特别地，当 $s_u\log(1+d\max_hu_h/r^2)\lesssim\beta$，且可行分配的目标值与 $G$ 同阶，就有风险比 $\lesssim\beta$，无需限制 $L$。下面还可以把 $d$ 换成容纳支撑的等差数列长度。公差可以任意，首项不要求为零，且各个幅度可不同。

**等差数列引理。** 令 $\rho=(\sum_h\omega_h u_h)/G>0$，假设 $I\subseteq\{a_0+pj:0\le j<q\}$，其中 $a_0\ge0$，$p,q\ge1$ 均为整数。则

$$
\frac{\mathcal M_A}{\mathcal M_B}\lesssim
\rho^{-1}\left(\beta+s_u\log(1+q\max_hu_h/r^2)\right).
\tag{9}
$$

因而只要 $\rho$ 有常数下界且 $q\max_hu_h\lesssim r^2$，谱项就适用于任意样本数，即使 $L$ 远大于 $\exp(\beta)$。这是一条针对给定重数分布的充分条件。

**证明。** 令 $z_h=0$ 对所有不在 $I$ 的下标成立。定义

$$
P(t)=\sum_{j=0}^{q-1}c_j z_{a_0+pj}\exp(ijt),\qquad
c_j=\begin{cases}1/2,&a_0+pj=0,\\1,&a_0+pj>0.\end{cases}
$$

于是 $T(z)$ 的符号为 $2\operatorname{Re}(e^{ia_0t}P(pt))$，将该符号乘测试向量对应三角多项式的模平方再积分即得 $\|T(z)\|_{\rm op}\le2\|P\|_\infty$。使用 $4q$ 个等距点 $t_j=2\pi j/(4q)$。对任意这样的解析三角多项式，有

$$
\|P\|_\infty\le3\max_j|P(t_j)|.
$$

事实上令 $F_m(t)=m^{-1}|\sum_{l=0}^{m-1}e^{ilt}|^2$，$K=2F_{2q}-F_q$。核 $K$ 在 $|l|<q$ 的 Fourier 系数为 1，频率支持在 $|l|<2q$ 内。离散正交性给出 $P(t)=(4q)^{-1}\sum_jP(t_j)K(t-t_j)$，因为频差绝对值小于 $4q$，没有混叠。$F_m$ 非负，对 $m=q,2q$ 而言其平移在该网格均值为 1，故 $|K|$ 的平移均值至多 3。

在第 3 节的证明中，将 $2d$ 个截断行替换为 $8q$ 个行，分别是 $12\operatorname{Re}P(t_j)$、$12\operatorname{Im}P(t_j)$。任意一行都在 $[-b,b]$ 时，$2\|P\|_\infty\le6\sqrt2 b/12\le b$。系数绝对值至多 12。令 $v_h=u_h/(2^{17}B_0)$，每行在底测度下的方差至多 $144r^2s_u/(2^{17}B_0)\le r^2 s_u/(512B_0)$。逐行去除截断的论证不变，包括相关或重复的行。先验信息上界变为

$$
(J_\pi)_{hh}\le 2^{17}B_0/u_h+C q e^{-4B_0/s_u}/r^2 .
$$

在式 (7) 的同一推导中取 $B_0=1+s_u\log(1+q\max_hu_h/r^2)$，就得到式 (9)。取 $a_0=0,p=1,q=d$ 可恢复本节开头的实际能量界。

## 6. 仍未解决的范围

在 $d\ge Q\gg1$ 的预算模型下，结合局部极小极大稿的上界，可得

$$
\mathcal R\lesssim\min\{1+Q/L,\ Q^{3/5},\ \eta^{-3/2}+\log(1+L)\}.
$$

若 $\beta\to\infty$ 且 $L$ 对 $1/\eta$ 至多为固定次多项式，或 $\log(1+L)=O(\beta)$，谱项已经达到目标。若 $Q/L=O(\beta)$，小样本上界也足够。未决的是 $\log(1+L)/\beta$ 与 $Q/(L\beta)$ 都可无界的区域，包括 $\eta$ 固定且 $1\ll L\ll Q$。这里的对数来自为限制先验支撑而付出的代价。尚无证据说明它是风险比的必要项，不能把这个上界视为反例。

仅凭信息对角比较不能推出两个统计实验的 Blackwell 支配。也不能将测量距离为 $\sum m_h x_h^2$ 的局部熵结论直接用于损失距离 $\sum\omega_hx_h^2$。[Neykov 的凸约束 Gaussian sequence 定理](https://arxiv.org/abs/2201.07329) 采用各向同性高斯序列和同一欧氏损失，尚不足以完成此处的比较。
