# 有界三次维数下的一步随机中心

2026 年 12 月 17 日。v15 后新推导，尚需独立复核。模型和风险见 [v15 总体比较](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md)。本篇替换 [有限次移动中心](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global-A-iterated.md) 第 1–3 节的预备估计和迭代，其第 4–6 节的行数筛选与似然反演继续使用。低行矩形设计用[互异槽长乘积](fwd-rectangular.md)。

**正向命题。** 对每个固定 $K<\infty$，存在有限 $C_K,\sigma_K$，对 $d\le K n^3$ 的所有完整尺和原模型允许的 $a,r$ 有
$$
 \mathcal M_S(n)\le C_K\big(\mathcal G_{\sigma_K}(n)+dr^2/n\big).       \tag{1}
$$
常数可以随 $K$ 变化。没有得到 $d/n^3$ 无界时的一致结论。此式只处理用协方差样本估计高斯平移规则的方向。

## 1. 量级和主思路

沿用总体稿 $w_i,H,L,J,I$。低行分割常数取为 $\delta_0>0$，足够小。高块阶数记为 $p_0$，$p_0\le 2d/(\delta_0 n)\le C_K n^2$。记 $Z=E(x)_{HH}$，$C=(T_0)_{HH}$。则 $\|Z\|\le1,\ \|C+Z\|\le3$，无下标的矩阵范数为算子范数。低行设计保留 $2\lfloor n/6\rfloor$ 份样本。高块独立使用 $N_0=\lfloor n/8\rfloor$ 份预备样本、$2m$ 份中心样本（$m=\lfloor n/12\rfloor$）和 $N_*=\lfloor n/3\rfloor$ 份末组样本，总数不超过 $n$。以下取 $n$ 充分大，小 $n$ 用估计 $T_0$ 的风险 $\le dr^2$ 增大 (1) 的常数即可。

用阈值 $\tau n$（$\tau$ 固定且充分大）选出局部重数 $m_h(H)>\tau n$ 的距离。对这些距离用高块内的标准化滞后矩阵 $B_h$，共有 $D\le d$ 个。令 $Bz=\sum z_h B_h$，$\Pi=BB^*$。这是 Frobenius 等距嵌入及对应正交投影，允许复化。若 $D=0$，直接用 [v15 小矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 式 (1)。否则
$$
 \|(I-\Pi)Z\|_F^2\le 2\tau n,\qquad
 b=\max(1,\|\textstyle\sum_h B_h^2\|)\le \max(1,p_0/(\tau n)).
                                                                    \tag{2}
$$
前式由完整 Toeplitz 位移第一列平方和至多一，后式由非负矩阵行和。只需 $b/m$ 不超过某个充分小的绝对常数，增大 $\tau$ 即可。$\tau$ 不随 $n$ 变化。

旧的固定次迭代要让 $b/m$ 按幂次趋零。这里直接反演辅助高斯设计在 $B$ 的值域上的 Gram 矩阵。难处在于截断逆与输入使用同一个高斯矩阵，平均后有系统偏差。用**平均算子本身**做预备估计，并在设计中加入相应的已知修正，使真实点的平均中心有界。另需同时控制中心的算子误差和该误差乘设计后重新投到滞后方向的大小。

## 2. 辅助高斯矩阵与平均算子

令 $G$ 为 $p_0\times m$ 标准圆对称复高斯矩阵，$\mathcal L_G z=(Bz)G$。取
$$
 R=GG^*/m,\qquad \Gamma=\mathcal L_G^*\mathcal L_G/m,\qquad
 \mathcal D=\{\|\Gamma-I\|\le1/2\}.
$$
用一个固定正值 $C^1$ 函数 $\phi$，在 $[1/2,3/2]$ 上等于倒数，在 $[0,\infty)$ 上有绝对正下界和绝对有限上界，导数有界。令
$$
 H_G=\phi(\Gamma),\qquad
 U(M)=\mathbb E_G H_G B^*(M R),\qquad
 \Lambda=(\mathbb E_G H_G)^{-1}U .                                \tag{3}
$$
$H_G$ 不是尺分割中的点集 $H$。所有辅助平均都在已知设计下进行。$U,\Lambda$ 是从全矩阵到 $\mathbb C^D$ 的复线性算子，且把实矩阵送到实向量，因为 $G$ 的分布共轭不变。

以下令 $q=\lceil 10^4\log(4dn)\rceil$，并记 $\alpha=(\sqrt b+q)/\sqrt m$。在需要时先把 $b/m$ 的允许上界取得小，后令 $n$ 充分大，可使 $\alpha$ 小于任意预设正数。以下使用
$$
 \Pr(\mathcal D^c)\le n^{-1000},\qquad
 \|\|\mathcal L_G\|\|_{2q}\le C_1\sqrt m,\qquad
 \|\|Bg\|\|_{2q}\le C_1(\sqrt b+q),                                \tag{4}
$$
其中 $\|\cdot\|_{2q}$ 表示标量随机变量的矩范数，$g$ 为标准实或复高斯。前两式用 [v14 Hermite 矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md) §4 或 [互异槽长乘积](fwd-rectangular.md) 式 (1)，第三式用 Hermite 矩界 §4。实标准矩阵及与 $m$ 成固定比例的列数也同样成立。若 $T$ 为固定矩阵，$\|\|\mathcal L_{TG}\|\|_{2q}\le C_1\sqrt m\|T\|$，因为可给 $TG$ 补独立高斯至 $\|T\|G'$ 的分布，再用凸性。对任意固定复矩阵 $V$，逐坐标的复高斯二次型方差给
$$
 \mathbb E\|B^*(V R)\|_2^2
 =\|B^*V\|_2^2+m^{-1}\sum_h\|B_h V\|_F^2
 \le(1+b/m)\|V\|_F^2 .                                         \tag{5}
$$
故 $U,\Lambda$ 的 Frobenius 到欧氏算子范数均为 $O(1)$。

### 2.1 平均算子的两侧平方和

写 $U(M)_h=\operatorname{tr}(U_h^*M)$。则
$$
 \boxed{\ \|\textstyle\sum_h U_h^*U_h\|+
           \|\textstyle\sum_h U_h U_h^*\|\le C_2 b.\ }           \tag{6}
$$
直接用 $\|R\|$ 会多出量级 $p_0/m$，这里改用分部积分。令 $C_h=B H_G e_h$，它是复对称矩阵，$U_h=\mathbb E C_h R$。记 $g_\ell$ 为 $G$ 的第 $\ell$ 列，$\partial_{i\ell}$ 为对 $G_{i\ell}$ 的 Wirtinger 导数。标准复高斯有 $\mathbb E\bar G_{i\ell}f=\mathbb E\partial_{i\ell}f$。故
$$
 (U_h)_{ai}=\mathbb E(C_h)_{ai}
  +m^{-1}\sum_{\ell,t}\mathbb E G_{t\ell}\partial_{i\ell}(C_h)_{at}.
$$
在 $\mathcal D$ 上，$\partial H_G=-H_G(\partial\Gamma)H_G$，而 $\Gamma_{jk}=\operatorname{tr}(B_j B_k R)$。逐项得到
$$
 \partial_{i\ell} C_h
  =-m^{-1}\sum_j C_j(g_\ell^* B_j C_h e_i).
$$
因而
$$
 U_h=\mathbb E D_G C_h + E_h,\qquad
 D_G=I-\mathbf 1_{\mathcal D} m^{-1}\sum_j C_j R B_j ,            \tag{7}
$$
其中 $E_h$ 只来自 $\mathcal D^c$ 上的导数，$\sum_h\|E_h\|_F^2=o(1)$。没有对事件指示函数求导，分部积分前使用光滑延拓 $\phi$。在 $\mathcal D$ 上
$$
 0\preceq \sum_j C_j R B_j
     =\sum_{l,j}(H_G)_{lj} B_l R B_j
 \preceq 2 \sum_j B_j R B_j,\qquad
 \left\|\sum_j B_j R B_j\right\|\le\|\mathcal L_G\|^2.
$$
最后一步将 $B_j G$ 按 $m$ 列分开。每一列与其伴随在 $j$ 上求和的范数至多 $\|\mathcal L_G\|^2$，再对列平均。于是 $\|D_G\|\le 4$。$C_h$ 的两种平方和均至多 $\|\phi\|_\infty^2 b$，因为 $C_h$ 是 $B_j$ 以 $H_G$ 的列作系数的组合。左乘 $D_G$ 后仍为 $O(b)$。对 (7) 用 Jensen，即得 (6)。

**导数余项的控制。** Hermitian 矩阵函数 $\phi$ 的微分在本征基中逐项乘一阶差商，对 Frobenius 范数至多 $\|\phi'\|_\infty$。这可先对多项式求导，再在含谱的紧区间上连同一阶导数作多项式一致逼近。复化后 Wirtinger 导数也有该界的绝对常数倍。由 $\|\mathcal L_G\|\le\|G\|_F$，$\|\partial_{i\ell} H_G\|_F\le C\sqrt D(1+\|G\|_F)/m$，同样控制 $\|\partial_{i\ell} C_h\|_F$。每个坏事件余项至多
$$
 C m^{-2}\sqrt{m p_0D}\,\mathbb E[\mathbf1_{\mathcal D^c}\|G\|_F(1+\|G\|_F)].
$$
$p_0\le C_K n^2$，$D\le K n^3$，固定 $s$ 时 $\|\|G\|_F\|_s=O_{K,s}(n^{3/2})$。故 (4) 和 Cauchy 足以吸收全部 $D p_0^2$ 个分量。以上界也保证分部积分合法。

## 3. 从真实样本确定修正

取 $N_0$ 份高块样本的二阶矩减去 $C$，记为 $\widehat Z$。置
$$
 Y=BU(\widehat Z),\qquad Y'=\operatorname{proj}_{\|M\|\le2}Y,
 \qquad A=Y'-Y
$$
其中投影按实对称矩阵的 Frobenius 距离。则
$$
 \Pr\{\|Y-BU(Z)\|>1\}\le 1/n.                                   \tag{8}
$$
证明对 $U_h$ 取实对称部分，因样本为实对称矩阵，不改变估计，且 (6) 保持常数倍。以 $D_0=(C+Z)^{1/2}$，$\|D_0\|\le\sqrt3$。对二阶矩用独立副本和 Jensen，再把两份标准实高斯作正交旋转，差变成 $D_0(G_1 G_2^\top+G_2G_1^\top)D_0/N_0$。条件于 $G_1$，第一项的 $U$ 坐标为实高斯，协方差范数至多
$$
 \frac{\|D_0\|^2}{N_0^2}
 \left\|z\mapsto\big(\textstyle\sum_h z_h\operatorname{sym} U_h\big)D_0 G_1\right\|^2.
$$
映射 $z\mapsto\sum z_h\operatorname{sym}U_h$ 的 Frobenius 范数有界，左右平方和由 (6) 控制。归一化后用 (4) 同一矩估计，上式平方根的 $2q$ 阶矩范数为 $O(1/\sqrt n)$。给条件高斯补独立噪声至各向同性，再用 (4) 的 $Bg$ 界，得到 $\|\|Y-BU(Z)\|\|_{2q}\le C\alpha$。选 $\alpha$ 足够小由 Markov 得 (8)。

在辅助设计的 $\mathcal D$ 上对所有 $z$ 有 $H_G B^*((Bz)R)=z$。故
$$
 \|U B-I_D\|\le \mathbb E[\mathbf1_{\mathcal D^c}(1+\|\phi\|_\infty\|\Gamma\|)]\le n^{-100}.
$$
结合 (2)、(5)、$\|Z\|_F\le\sqrt{p_0}$，得 $\|Z-BU(Z)\|_F\le C_{K,\tau}\sqrt n$。以下条件于 (8) 的成功样本。因 $Y+Z-BU(Z)$ 落在投影球，
$$
 \|A\|_F\le C_{K,\tau}\sqrt n,\qquad
 \|A+BU(Z)\|\le3 .                                               \tag{9}
$$
修正 $A$ 可由真实预备输入计算，后续实际规则不需判断 (8) 是否成功。

## 4. 反演中心及其导数

对第一组独立变化的环境协方差 $M$ 定义
$$
 W_G(M)=A+B H_G\{ B^*[(M-C-A)R]+\Lambda(A)\}.                     \tag{10}
$$
这里冒号内的输入按复线性代数计算，$W_G$ 对 $M$ 仿射。取真值 $M=C+Z$ 时简写为 $W$，令 $S=Z-W$。由 (3)
$$
 \mathbb EW=A+BU(Z),\qquad
 \|Z-\mathbb EW\|\le4.                                          \tag{11}
$$
此处取全部设计的平均。对 $\mathcal D$ 上设计有
$$
 B^*(S R)=-\Lambda(A),\qquad
 \|\partial_M W_G[V]\|_F\le C m^{-1/2}\|V G\|_F .                \tag{12}
$$
第一式是 Gram 逆的正规方程，第二式由 $B^*(V G G^*)=\mathcal L_G^*(V G)$ 且 $\|\mathcal L_G\|\le\sqrt{3m/2}$。分解 $Z=\Pi Z+(I-\Pi)Z$，在 $\mathcal D$ 上 $W$ 中来自 $\Pi Z$ 的线性项正好等于 $\Pi Z$，故 (2)、(5)、(9) 给
$$
 \mathbb E\mathbf1_{\mathcal D}\|S\|_F^2\le C_{K,\tau} n.           \tag{13}
$$

目标是同时证明 $\|S\|$ 和 $\|\mathcal L_{SG}\|/\sqrt m$ 在概率有固定正下界的集合内有界。它们都可能依赖 $G$，不能把 $S$ 看作独立矩阵再用高斯矩界。记
$$
 a(G)=\|S\|,\qquad t(G)=\|\mathcal L_{SG}\|/\sqrt m,\qquad
 u=\mathbb E a(G),\quad v=\mathbb E t(G).
$$
令 $Q$ 为另一独立标准圆对称复高斯矩阵，点表示在 $G$ 处沿实参数 $G+\epsilon Q$ 的导数。在 $\mathcal D$ 上微分 (12) 有
$$
 \dot W=B H_G B^*\!\left[S\frac{QG^*+GQ^*}{m}\right].             \tag{14}
$$
条件于 $G$，$\dot W=B y$，$y$ 是实线性复高斯。其作为 $2D$ 个实坐标的协方差范数至多 $C(a+t)^2/m$。确实，第一项任意线性形式由 $\|S\|\|\mathcal L_G\|/m$ 控制，第二项由 $\|\mathcal L_{S G}\|/m$ 控制。$H_G$ 的范数至多二。复高斯未必圆对称，给其实坐标补各向同性噪声、用 Jensen，仍可以标准圆对称 $g$ 的相应范数控制，常数吸收 $\sqrt2$。故
$$
 \begin{aligned}
 \mathbb E_Q\|\dot W\|&\le C\alpha(a+t),\\
 m^{-1/2}\mathbb E_Q\|\mathcal L_{\dot W G}\|
   &\le C (a+t)\,J(G),\qquad
 J(G)=m^{-1}\mathbb E_g\|\mathcal L_{(Bg) G}\| .
 \end{aligned}                                                     \tag{15}
$$
第二式的 $g$ 与 $G$ 独立，且在左边的 $G$ 固定后只对 $g$ 作比较。先固定 $g$ 对 $G$ 用 (4) 的乘矩阵版本，再对 $g$ 用 (4)，得 $\|J\|_{2q}\le C\alpha$。对于固定的充分小 $\kappa>0$，把 $\alpha$ 取得更小，可令
$$
 \Pr\{\mathcal D^c\ \text{或}\ J(G)>\kappa\}\le2 n^{-1000}.       \tag{16}
$$
这个事件仅用于误差分析。

对任意可微且本身和一阶导数均有多项式增长的有限维赋范空间值函数 $f$，
$$
 \mathbb E\|f(G)-\mathbb Ef(G)\|\le(\pi/2)\mathbb E\|\dot f(G;Q)\|.
$$
这是先用独立副本 $f(Q)$ 与 Jensen，再沿 $G\cos\theta+Q\sin\theta$ 从零积分到 $\pi/2$ 的结果。每一角度的位置与速度仍是两个独立同分布高斯。对 $W$ 和 $\mathcal L_{S G}$ 应用该式。后者在 $G\mapsto-G$ 下为奇函数，期望为零，且其导数为 $\mathcal L_{S Q}-\mathcal L_{\dot W G}$。由 (4)，$\mathbb E_Q\|\mathcal L_{S Q}\|\le C\sqrt m\,a$。代入 (11)、(15)、(16)，得到绝对常数 $C_3$ 使
$$
 u\le 4+C_3\alpha(u+v)+o(1),\qquad
 v\le C_3 u+C_3\kappa(u+v)+o(1).                                 \tag{17}
$$
$C_3$ 不依赖 $\tau$，因为 $\tau$ 仅在 (9) 的 Frobenius 界和坏事件积分中出现。先取 $\kappa$ 使 $C_3\kappa<1/4$，再取 $\alpha$ 使 $C_3(1+C_3)\alpha<1/4$，于是 $u+v=O(1)$。

式 (17) 的 $o(1)$ 来自 (16) 的坏集。明确地，以 $R_0=1+\|G\|_F+\|Q\|_F$，从 (3)、(9)、(10) 直接有
$$
 \|W\|_F+\|S\|_F\le C_{K,\tau}n(1+R_0^2),\quad
 \|\dot H_G\|\le C\sqrt D\,R_0^2,\quad
 \|\dot W\|_F\le C_{K,\tau} n^3 R_0^4 .
$$
又 $\|\mathcal L_T\|\le\|T\|_F$，$R_0$ 任一固定阶矩范数为 $O_K(n^{3/2})$。故所有被积分量的二阶矩平方根为 $O_{K,\tau}(n^{12})$，用 Cauchy 至多损失 $O_{K,\tau}(n^{12-500})$。不需要 $\phi$ 在坏集上仍满足反演式。

## 5. 从成功集合扩展到所有被用设计

由 (4)、(13)、(17) 和 Markov，存在常数 $C_4=C_4(K,\tau)$，使
$$
 \mathcal B=\big\{G\in\mathcal D:
   \|S\|\le C_4,\quad\|\mathcal L_{S G}\|\le C_4\sqrt m,
         \quad\|S\|_F^2\le C_4 n\big\}
$$
的概率至少 $1/2$。它依赖真值，只用于证明。对任意 $G\in\mathcal D,G^0\in\mathcal B$，用 (12) 的正规方程相减。写 $W^0=W_{G^0}(C+Z)$，$S^0=Z-W^0$，$R^0=G^0(G^0)^*/m$。因 $W-W^0$ 在 $B$ 的值域，得到
$$
 W-W^0=B H_G B^*\!\big[S^0(R-R^0)\big].
$$
把 $m(R-R^0)$ 分解为 $(G-G^0)G^*+G^0(G-G^0)^*$，两项分别用 $\|S^0\|\|\mathcal L_G\|$ 和 $\|\mathcal L_{S^0 G^0}\|$ 控制。故
$$
 \|W-W^0\|_F\le C_5 n^{-1/2}\|G-G^0\|_F .
$$
定义全复矩阵球的交 $K_0=\{V:\|V\|\le C_4,\ \|V\|_F^2\le C_4 n\}$。标准复高斯等周不等式给 $\Pr\{\operatorname{dist}_F(G,\mathcal B)>t\}\le e^{-t^2}$。于是某个 $\beta>0$ 满足
$$
 \mathbb E_{G\mid\mathcal D}
      e^{\beta n\operatorname{dist}_F(Z-W,K_0)^2}\le C_6 .          \tag{18}
$$
例如 $\beta C_5^2\le1/2$ 时，积分尾概率再除以 $\Pr(\mathcal D)\ge1/2$ 即可。此处理保留了 $\mathcal D\setminus\mathcal B$ 上的贡献。

## 6. 构造同一个估计规则并合并两组距离

高块先取 $U_J$ 为读取 $J$ 中标准化滞后坐标、按 $\sqrt{m_h/m_h(H)}$ 放大后再除以 $\sqrt2$ 的映射。$U_J$ 是 Frobenius 收缩且 $U_J Z=x_J/\sqrt2$。令 $f$ 为待替换的有界高斯平移规则，
$$
 F(V)=\mathbb E f(U_J(\operatorname{sym}V)+\sigma g/\sqrt n).
$$
采用 [v15 移动中心筛选](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/shape-mixed.md) (M1) 的 $P(W,Z)$，保留行数至多 $\lfloor n/64\rfloor$ 的分拆。先在原点把 $F$ 截为统一有限次数再筛选，记为 $P^{[N]}$。实际使用的协方差多项式是
$$
 Q(M,M_*)=\mathbb E_{G\mid\mathcal D} P^{[N]}(W_G(M),M_*-C).
$$
这依赖真实预备样本 $A$。设计积分只在 $\mathcal D$ 上进行，正定锥的两个变量独立变化，不使用真值 $Z$ 来选设计。按 [v15 有限次移动中心](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global-A-iterated.md) 第 4–6 节作如下代换：

* (12) 的导数分解为 $V\mapsto V G$ 后接 $B H_G\mathcal L_G^*/m$，后者范数至多 $C/\sqrt n$。故原文 (13)–(14) 的辅助组只需一组 $2m$ 份样本。末组 $N_*$ 独立样本及其行数限制相同。
* (18) 替换原文 (10)。把原文 (11) 中的 $K_0$ 改为本稿的 $K_0$，仅需在 (M7) 中取相应固定半径。导数都在真实的 $Z$ 处估计。写 $Z-W=X_0+R'$，$X_0\in K_0,\ \|R'\|_F=\operatorname{dist}_F(Z-W,K_0)$。在固定槽中只对 $X_0$ 取分拆，其余 $l$ 个 $R'$ 槽用 $(\sqrt n\|R'\|_F)^l/\sqrt{l!}\le\beta^{-l/2}e^{\beta n\|R'\|_F^2/2}$。选择足够大的平移噪声可吸收每阶常数，误差平方对设计积分后仍为原风险乘 $O(e^{-c n})$。
* $R_0=\max(\|W\|_F,\|Z-W\|_F)\le\sqrt{p_0}+\sqrt{C_4n}+\operatorname{dist}_F(Z-W,K_0)$。借 (18) 选 $L>4/\beta$ 并增大 $\sigma$，可按 (M8) 一致截断到误差小于 $e^{-n}\|f\|_\infty$。这一步的上界可以依赖固定维数，只用于选择与真实参数无关的近似次数。实际估计量从单位点反演 $Q$，由整个锥直积上的无偏性和散布矩阵的完备性，和任一真值处构造的规则几乎处处一致。

取输出目标 $E(x)$，对每个截断投影到半径 $r\sqrt d$ 的球。条件于成功预备样本，上述步骤给出真实平方风险至多原平移规则风险的常数倍加 $O(e^{-cn}dr^2)$。坏预备样本按 (8) 付 $O(dr^2/n)$，实际无需判断成败。$U_J$ 的额外缩放只使允许的平移噪声乘 $\sqrt2$。

低行设计按 [总体稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md) 第 2.2 节取 $A(z)=\sum z_h(V_h)_{L,S}$。行平方和至多 $\delta_0 n$，输入平方和至多 $d$，Frobenius 为收缩，$I$ 方向保留至少 $1/4$ 的平方范数。用[互异槽长乘积](fwd-rectangular.md) 式 (1) 的 $k=4$ 得概率至少一半的设计事件，Gram 偏差至多列数的 $1/16$。故全体方向有上界，$I$ 有左逆下界。第 2.3 节用高块已提供的平移输入消掉 $J$ 的干扰，在这里原样适用。两步都可对独立的剩余输入条件化，统一截断的上界只用投影后的共同有界性。辅助随机性最后取条件均值。得到 (1)。

**常数顺序。** 先定低行的 $\delta_0$，固定 $K$。按 (4)、(6)、(8)、(15) 的绝对常数先定 $\kappa$ 和 $\alpha$ 的允许上界，再取 $\tau$ 使 (2) 满足要求，最后增大 $n$。这时 $C_4,C_5,\beta,L$ 均可固定，依次选择高块和总平移噪声。无一步要求把 $K$ 或 $\tau$ 取成 $n$ 的函数。

## 7. 半径与稀疏高行的推广

固定 $K,L_0,K'>0$。若 $d\le K n^{L_0}$，将第 1 节高块的大小条件改为
$$
 p_0 r^2\le K'n^2,                                                \tag{19}
$$
则 (1) 仍成立，常数允许依赖 $K,L_0,K'$。特别在 $dr^2\le K n^3$ 时自动满足 (19)。需同时做四处修改。

1. 低行先取 [互异槽长乘积](fwd-rectangular.md) 式 (1) 中固定整数 $k>L_0$，$k\ge2$，再按该式选 $\delta_0$ 决定高行集合。这个条件用的是 $w_i>\delta_0 n$ 的高行数，不可直接用 $w_i>n$ 的点数代替。$dr^2\le K n^3$ 时 $p_0\le 2d/(\delta_0 n)$，可取 $K'=2K/\delta_0$。
2. 采用局部阈值 $m_h(H)>\tau n/r^2$。式 (2) 的第一项仍为 $2\tau n$，第二项的上界变为 $\max(1,p_0r^2/(\tau n))$。$r$ 不进入后续各算子小常数的要求，且 $\|Z\|_F\le r\sqrt{p_0}\le\sqrt{K'}n$。
3. 保持 $q=\lceil 10^4\log(4dn)\rceil$，在 (4)、(16) 将 $n^{-1000}$ 加强为 $(4dn)^{-1000}$。原矩界直接给出这条估计，因为 $\log(4dn)=O_{K,L_0}(\log n)$。坏集积分只需 $D,p_0\le d$ 及固定矩阶下 $\|\|G\|_F\|_s\le C_s\sqrt{dn}$。具体地，(17) 后的粗糙导数上界把 $n^3$ 放宽为 $(dn)^3$，其所有二阶矩平方根至多 $O_{K',\tau}((dn)^{12})$，仍被 $(4dn)^{-500}$ 吸收。第 2.1 节同理。
4. 末端筛选 (M8) 中取 $\sqrt{p_0}$ 或改用 $r\sqrt{p_0}$ 均可。所有近似均先固定模型并统一于真值。坏预备样本损失仍以目标半径 $r\sqrt d$ 的平方计，故余项保持 $O(dr^2/n)$。

由此与[逆向稿](reverse-cubic.md)可在 $d\le K n^{L_0},\ dr^2\le K n^3$ 的共同范围内拼接。此处 $\eta$ 趋零的最优依赖及固定正半径下 $d/n^3$ 无界的一般设计仍待研究。
