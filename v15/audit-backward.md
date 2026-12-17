# v14 逆向风险比较独立复核

2026 年 12 月 17 日。审查范围为 [主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) §2.3 及其需要的 §2.1、§3，连同 [跨块](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/cross.md)、[积分形变](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/contour.md) §1–5、[二次全纯映射](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/quad-Fock.md) §1–2、[似然核](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) §2。上述五份文件的 SHA256 前 12 位依次为 F77434784D08、DE1C3CA4D664、BBE4A084EF73、36354859CCBC、1EF35F0FC4DB。这里只从证明文本重建推导，未以已有核查意见作前提。

**结论。** 认可逆向不等式
$$
 n\ge C_0\{u_S+\log^2(4d)\}
 \quad\Longrightarrow\quad
 \mathcal G_{128}(n)\le C_1\eta^{-2}\mathcal M_S(n).
$$
没有找到推翻它的反例。关键在于跨块时把长边作为高斯积分变量，短边的截断和换元则必须同时追踪。下文给出一组可同时使用的常数、两个会使简化论证失效的例子，以及两处建议补写的细节。此记录不认证正向延拓、前期相图、优先权或计算效率，也没有做端到端形式化。

## 1. 先确定需要的局部结论

对每个固定真值，若决策 $f$ 和目标 $v$ 都落在半径 $R_0$ 的有限维实 Hilbert 球内，则需要一个只读取该块平移数据的规则 $Q_f$，使
$$
 \mathbb E\|Q_f-v\|^2
 \le C\mathbb E\|f-v\|^2+C R_0^2/n. \tag{A}
$$
构造可以知道模型和 $f$，不能读取真值或目标。若有辅助随机化，最后按平移数据作条件平均。每次替换都可投影回球。下文中实样本的复化仍使用双线性转置 $\top$，只有范数、正定比较和 Hilbert 内积使用共轭转置 $*$。

为避免混淆，跨块的截断比例记为 $\epsilon$，与主稿的 $\eta$ 无关。写 $C_\varphi=2\log(1+4\|\varphi'\|_\infty)$，其中 $\varphi$ 取自积分形变稿。以下是充分取值，常数很保守。
$$
 \epsilon=1/128,\quad K\ge\max(2^{14},64\sqrt{C_\varphi}),
 \quad \kappa=1/32,\quad \lambda=1/(64K),\quad
 \sigma=128\sqrt3,\quad \alpha=\lambda/(6\sigma).                \tag{B}
$$

## 2. 跨块的积分和形变

令 $1\le k\le n$，长边 $p_2$ 任意。上块 $U\in\mathbb R^{k\times n}$、下块 $V\in\mathbb R^{p_2\times n}$ 的列独立，对角协方差块均为单位阵，跨块为 $\|X\|\le\kappa$。无下标矩阵范数为算子范数。置 $R=K\sqrt n$，$\mathcal A=\{\|U\|\le\epsilon R/8\}$。对任意有界可测函数，沿用下式定义整函数
$$
 F_f(M)=\int dP(V)\int_{\mathcal A}dU\, f(U,V)
 \int_{\|S\|\le R}\frac{dS}{(2\pi)^{kn}}\,
 \exp\left\{-i\langle S,U-MV\rangle
          -\tfrac12\operatorname{tr}S^\top(I-MM^\top)S\right\}.
$$
$P(V)$ 是标准实高斯律。紧的 $M$ 范围内，$U,S$ 有界，所以任意固定阶导数都被 $V$ 的多项式乘上线性指数控制，可在积分内取系数。对 $Y=X+\lambda g_1/\sqrt{2n}$，先考察 $\Re F_f(Y+i\lambda g_2/\sqrt{2n})$，$g_1,g_2$ 为独立标准实高斯。这里的规则完全不含真值。

### 2.1 硬边界为何没有通量

分析时才取
$$
 C=I-XX^\top,\quad B=C^{-1}(U-XV),\quad
 B'=U_B\operatorname{diag}(s(b_j))V_B^\top,
$$
其中 $b_j$ 为 $B$ 的奇异值，$s(b)=b$ 对 $b\le h=R/2$，否则 $s(b)=2h-h^2/b$。固定每个 $U,V$ 后将积分形变稿的输入矩阵取为 $-B'$。它已在半径 $R$ 球内，形变稿的硬压缩不会再改变它。写
$$
 L=\varphi(SS^\top/R^2),\quad P=\varphi(S^\top S/R^2),\quad
 T_t=S-itLB'P,\quad T=T_1,\quad J_t=D_ST_t .
$$
对 $\|S\|=R$ 的任一最大奇异向量对 $u,v$，$u^\top L=0$ 且 $Pv=0$。令行泛函 $\xi(H)=u^\top Hv$，则 $\xi\dot T_t=0$ 且 $\xi J_t=\xi$，因为微分 $LB'P$ 的两项分别被右端、左端消去。若 $a$ 为整函数，
$$
 \partial_t\{a(T_t)\det J_t\}
 =\operatorname{div}_S\{a(T_t)\operatorname{adj}(J_t)\dot T_t\}.
$$
余子式按列展开，含二阶混合偏导的项两两抵消，其余两项分别给复链式法则和行列式微分。边界上右侧花括号向量被 $\xi$ 消去，因为 $\xi\operatorname{adj}(J_t)=\det(J_t)\xi$。这里不用逆矩阵。算子范数在几乎处处可微，可微处的梯度就是任一达到最大值的 $\xi$。将半径 $R-\zeta$ 和 $R$ 之间作线性截断，沿射线投影到边界，距离至多 $\sqrt k\,\zeta$。光滑性给出法向通量为 $O(\zeta)$，与截断导数相消后，薄层体积趋零。故形变前后积分相等，即使最大奇异值重合也无额外边界项。

令 $q=\#\{j:\sigma_j(S)>R/2\}$。谱函数微分在特征基中逐元乘一阶差商，模至多 $\|\varphi'\|_\infty$，两个指标都在小奇异值子空间时差商为零。谱函数光滑性也可由光滑紧支撑延拓后的 Fourier 反演逐阶微分得到。故 $DL,DP$ 的像维数分别至多 $kq,nq$。在 $\|S\|\le R$ 上 $D(LB'P)$ 的 Frobenius 算子范数至多 $4\|\varphi'\|_\infty$。从可能非零的特征值个数即得
$$
 |\det J_1|\le e^{C_\varphi n q}.
$$
对任意 $k\times n$ 矩阵 $A$，在 $S$ 的左右奇异基中，$A-LAP$ 仅前 $q$ 行或前 $q$ 列非零，对应元素的模不增。由每行、列平方和界
$$
 \|A-LAP\|_F^2\le 2q\|A\|^2.                                   \tag{C}
$$

### 2.2 重新配方与概率测度

令 $D=B-LB'P$，$A_*=S-iB'$。$M=X$ 时指数为
$$
 -\tfrac12\operatorname{tr} B^\top CB
 -\tfrac12\operatorname{tr}(S+iD)^\top C(S+iD).
$$
这里 $T+iB=S+iD$ 决定了平移符号。$M=X+\Delta$ 时另加
$$
 i\langle T,\Delta V\rangle+\langle TT^\top X,\Delta\rangle
      +\tfrac12\operatorname{tr} T^\top\Delta\Delta^\top T .      \tag{D}
$$
$U=CB+XV$，故 $dU=\det(C)^n dB$。把 $S,B$ 的两个实高斯因子提出来，密度常数相乘正是 $\det(C)^n/(2\pi)^{kn}$。结果为独立的 $S,B,V$ 上的期望，其中 $S,B$ 每列均为 $N(0,C^{-1})$。除 (D) 的指数、原有截断和 $f$ 外，只需保留
$$
 \det J_1\exp\left\{-i\langle S,CD\rangle+
                 \tfrac12\|C^{1/2}D\|_F^2\right\}.
$$
形变只在每个固定 $U,V$ 上进行，先对整函数取有限个 Taylor 系数亦可。将 (D) 的有限阶多项式换元后，外层 $U$ 有界、$T$ 有界，原 $V$ 的高斯衰减足够。此处不必在证明之前假定对所有复噪声绝对可积。

## 3. 跨块转成全纯多项式的平方范数

给标准复高斯 $z=(g_1+ig_2)/\sqrt2$，取 $\Delta=\lambda z/\sqrt n$。用任意向量全纯多项式 $h$ 测试 $F_f$ 的 Taylor 系数，先把测试系数共轭，再把结果仍记为 $h$，且 $\mathbb E\|h(z)\|^2\le1$。由于 $\mathbb E z^a\bar z^b=\mathbf1_{a=b}a!$，(D) 的指数对测试的贡献是
$$
 \mathbb E_G h\!\left(Z_T+\lambda T(G+iV)^\top/\sqrt n\right),
 \qquad Z_A=\lambda AA^\top X/\sqrt n .
$$
其中 $G$ 与 $V$ 同形，为独立实标准高斯。对 $G$ 积分线性指数正好给 (D) 中最后一项，且这里只需比较有限阶系数。

固定 $S,B$，在 $V$ 上用 Cauchy–Schwarz，在 $G$ 上用 Jensen。第一个因子为
$$
 F_0(B)=\left(\mathbb E_V\mathbf 1_{\mathcal A}
                  \|f(CB+XV,V)\|^2\right)^{1/2}.
$$
第二个因子中 $G+iV$ 为圆对称复高斯，经过线性映射后的协方差至多 $2\lambda^2\|T\|^2/n\le8\lambda^2K^2<1/36$ 倍单位阵。补独立圆高斯到方差 $1/36$，全纯多项式的条件均值不变，二阶矩只增。故第二个因子至多 $(\mathbb E_g\|h(Z_T+g/6)\|^2)^{1/2}$。

**建议补写平移的一行证明。** 取独立 $w\sim CN(0,I/12)$，$\Delta_Z=Z_T-Z_{A_*}$，$\ell_{\Delta_Z}$ 为 $w+\Delta_Z$ 相对于 $w$ 的密度比。对每个固定 $g$ 有
$$
 h(Z_T+g/6)=\mathbb E_w[h(Z_{A_*}+g/6+w)\ell_{\Delta_Z}(w)].
$$
先对上式用 Cauchy–Schwarz，再对 $g$ 平方积分，得到
$$
 \big(\mathbb E_g\|h(Z_T+g/6)\|^2\big)^{1/2}
 \le H(S,B')\,e^{12\|\Delta_Z\|_F^2},\quad
 H(S,B')=\big(\mathbb E_g\|h(Z_{A_*}+g/3)\|^2\big)^{1/2}.
$$
指数来自 $\|\ell_{\Delta_Z}\|_2=e^{12\|\Delta_Z\|_F^2}$。直接拿密度比去乘已经平方的多项式会多要一次高阶矩。由 (C) 及 $\|T\|,\|A_*\|\le2R$，
$$
 \|\Delta_Z\|_F^2\le32\lambda^2\kappa^2 K^4 n q.                 \tag{E}
$$

## 4. 二次映射、换元与边缘指数

### 4.1 只用一次联合平方积分

这里实际只需 [二次全纯映射](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/quad-Fock.md) 的单副本情形
$$
 \mathbb E[\mathbf1_{\{\|S\|,\|B\|\le R\}}H(S,B)^2]\le2.          \tag{F}
$$
设 $W$ 为标准复高斯矩阵，$A=\sqrt2 C^{-1/2}$，则 $AW$ 与 $S-iB$ 同分布。对联合输入映射
$$
 \Psi(W,g)=\lambda (AW)(AW)^\top X/\sqrt n+g/3
$$
在 $\|\Re AW\|,\|\Im AW\|\le2R$ 的区域内，$\|\Psi'\|^2\le(16K\lambda)^2+1/9\le1$，因为 $\|A\|\le2,\|AW\|\le4R$。所有导数范数用直和 Frobenius 范数。这个界与 $p_2$ 无关。

将输入变为标准复布朗运动 $\mathcal W_t$，在上述区域的边界或时刻一停止。记停止时间为 $\tau$，$M_t=\Psi(\mathcal W_{t\wedge\tau})$，$J_t=\mathbf1_{t\le\tau}\Psi'(\mathcal W_t)$。全纯性给 $dM_t=J_t\,d\mathcal W_t$，没有漂移。取独立标准复布朗运动 $\widetilde W_t$，置
$$
 N_t=M_t+\int_0^t(I-J_sJ_s^*)^{1/2}\,d\widetilde W_s.
$$
实化后括号为 $tI/2$，且起点为零。用指数鞅或特征函数得 $N_1$ 为标准复高斯。条件于原输入整条路径，补足项是中心圆高斯，故 $h(M_1)=\mathbb E[h(N_1)\mid\mathcal W]$。于是 $\mathbb E\|h(M_1)\|^2\le1$。

还要从停止值返回指定末值。对 $\Re AW_t$ 或 $\Im AW_t$，固定左右单位向量的双线性型是单位时间方差至多二的一维布朗运动。两个 $1/4$ 网加最大不等式给
$$
 \Pr\left\{\sup_{t\le1}\|\Re AW_t\|\ge x\right\}
 \le 2\cdot 9^{k+n}e^{-x^2/16}.
$$
条件于全部末值后，两个桥与末值独立，桥可由独立副本减去其末值的线性插值得到。任一个桥越过 $R$ 的概率至多 $4\cdot 9^{2n}e^{-K^2n/64}<1/2$。当两个末值均在半径 $R$ 球内时，至少有一半条件概率不会提前停止，由此得 (F)。这个论证也适用于向量输出。在原引理的 $j=2,3,4$ 副本情形，导数平方界换成 $j(16K\lambda)^2+1/9\le1$，配合独立的 $g_j$ 可得同样结论，但这里用不到。

### 4.2 压缩奇异值的代价

在满行秩、奇异值互异的开集，$B\mapsto B'$ 双射到对应的 $\|B'\|<R$ 正则集。对角方向、右核旋转、成对左右旋转给出的实 Jacobian 分别相乘，得到
$$
 J_{\rm sv}=\prod_i s'(b_i)
 \prod_i(s(b_i)/b_i)^{n-k}
 \prod_{i<j}\frac{s(b_i)^2-s(b_j)^2}{b_i^2-b_j^2}.
$$
成对旋转的两个变量对应非对角坐标变换的行列式模恰为 $b_i^2-b_j^2$，故只有一次方。重根、零根在变换前后均为零测集。设 $r_i=\max(1,b_i/h)$，$b_i$ 降序。$s'(b_i)=r_i^{-2}$，$s(b_i)/b_i\ge r_i^{-1}$，差商下界来自 $s'$ 单调不增，每对因子至少 $r_i^{-3}$，对接近重根也有效。故
$$
 \log J_{\rm sv}^{-1}\le3n\sum_i\log r_i
 \le\frac{6}{eK^2}\sum_{b_i>R/2}b_i^2.
$$
此外 $BB^\top\succeq B'B'^\top$，旧高斯密度不超过新点的密度，$C$ 无须与 $BB^\top$ 交换。因此写 $E=\sum_{b_j>\epsilon R} b_j^2$，有
$$
 \mathbb E\left[\mathbf1_{\{\|S\|\le R\}} H(S,B')^2e^{-32E}\right]\le2  \tag{G}
$$
由 (F) 直接换元即得。这里的 $E$ 包含所有真正被压缩的奇异值。

### 4.3 逐项核对指数预算

对 $S$ 的前 $j$ 个奇异值的平方和开根，可写成 $\sup_{U^\top U=I_j}\|U^\top S\|_F$。正交标架在算子范数下的 $1/2$ 网大小至多 $5^{kj}$，用任意标架差的列空间补成标架，可知网格至少取到上确界的一半。固定网点的投影平方和受控于 $2\chi^2_{nj}$。当 $q\ge j$ 时某网点的平方和至少 $K^2nj/16$，故由矩母函数
$$
 \Pr(q\ge j)\le 5^{kj}2^{nj/2}e^{-K^2nj/128}
             \le e^{-K^2nj/256}.                               \tag{H}
$$
把 $B$ 依奇异值是否大于 $\epsilon R$ 分为两部分。小部分不被 $s$ 改变，(C) 给其残差平方至多 $2\epsilon^2R^2q$。大部分及其压缩后左右截断的 Frobenius 范数各至多 $\sqrt E$，所以
$$
 \tfrac12\|C^{1/2}D\|_F^2\le 2\epsilon^2 K^2nq+4E.
$$
对 $b_j>\epsilon R$ 的奇异向量，$u_j^\top CBv_j\ge b_j/2$，而 $\mathcal A$ 强迫 $u_j^\top XVv_j\le -3b_j/8$。固定 $B$ 后，这些实高斯因 $v_j$ 正交而相互独立，方差至多 $\kappa^2$，零方差时相应事件不可能。故
$$
 F_0(B)\le\|f\|_\infty e^{-9E/(256\kappa^2)}.
$$
在 $q=0,E=0$ 区域，$D=0$、$J_1=I$、$B'=B$，用 (F) 和 $\mathbb EF_0(B)^2\le\mathbb E_X\|f\|^2$，测试积分至多 $\sqrt2\|f\|_{L^2(X)}$。

其余区域合并 Jacobian、残差、(E) 和 $F_0$。由 (B)，乘 $H(S,B')\|f\|_\infty$ 的额外指数至多
$$
 \left(\frac{C_\varphi}{K^2}+2\epsilon^2+
                         384\lambda^2\kappa^2 K^2\right)K^2nq
 +\left(4-\frac{9}{256\kappa^2}\right)E
 \le K^2nq/2048-32E .                                         \tag{I}
$$
第一括号至多 $15/32768<1/2048$。用 Cauchy–Schwarz，第一项平方积分按 (G) 至多二。第二项平方积分按 (H) 至多
$$
 \sum_{j\ge1}e^{-3K^2nj/1024}+e^{-32\epsilon^2K^2 n}
 \le 3e^{-K^2 n/512}.
$$
第二个指数来自 $q=0,E>0$ 时 $E\ge\epsilon^2 K^2 n$，未假定 $H$ 与这两个事件独立。对所有有限阶测试取上确界得
$$
 \|F_f(X+\lambda z/\sqrt n)\|_{L^2(z)}
 \le \sqrt2\,\|f\|_{L^2(X)}
             +\sqrt6\,e^{-K^2n/1024}\|f\|_\infty.              \tag{J}
$$
从系数回到整个函数时，可先对每个固定半径向量积分各变量的相位。整函数的级数在该环面上一致收敛，相位正交留下非负的系数平方和，再对半径用单调收敛得到 Gaussian 平方范数。因此 (J) 没有循环使用待证的平方可积性。

### 4.4 常数目标可精确保留

$f\equiv1$ 时在原积分中先积分 $V$，即使 $M$ 复值，特征函数的整延拓也精确消掉 $MM^\top$，故 $F_1$ 是已知实常数。取 $X=0$，则 $B=U$，$\mathcal A$ 内 $E=0$。主区域贡献为 $\Pr(\mathcal A)\Pr(q=0)$。在 (H) 中分别用 $K'=\epsilon K/4\ge32$ 和 $K$，又以 (I) 的 $q$ 项上界控制边缘，得
$$
 |F_1-1|\le e^{-(K')^2n/256}+e^{-K^2n/256}
             +2e^{-7K^2n/2048}<1/32 .
$$
故可以直接取 $\Re F_f(Y+i\lambda g_2/\sqrt{2n})/F_1$。在 (J) 用 $f-v$ 再取条件期望，得到一条具体的跨块界
$$
 \mathbb E_X\|Q_f-v\|^2
 \le 5\mathbb E_X\|f-v\|^2+13e^{-K^2n/512}\|f-v\|_\infty^2.    \tag{K}
$$
因为 $4(32/31)^2<5$，$12(32/31)^2<13$。既然目标与规则的范数均不超过 $R_0$，(K) 蕴含 (A)。

## 5. 两个对角块的似然核

记任一非空对角块的线性映射为 $A(z)$，块边长为 $a_0$。其系数实对称、Frobenius 收缩，$\|\sum_h A_h^2\|\le b$。真值处 $V=I+3\alpha A(x)$，$\|A(x)\|\le r\le1$。规则接收 $Y=x+\sigma g/\sqrt n$，另抽独立实标准高斯 $g'$。仅在
$$
 \|3\alpha A(Y+i\sigma g'/\sqrt n)\|\le1/8
$$
时用 $f$ 在相应复协方差下的积分均值取实部，拒绝时输出零。用解析分支延拓实高斯密度，积分常数仍为一。

令 $B_h=V^{-1/2}A_hV^{-1/2}/2$，$z=6\alpha\sigma(g+ig')/\sqrt n$。$B(z)$ 恰为相对于 $V$ 白化后的复协方差误差，接受时
$$
 \|B(z)\|\le(1/8+3\alpha)/(1-3\alpha)\le1/4 .
$$
$V^{-1/2}/\sqrt2$ 为收缩，所以 $B$ 的 Frobenius 收缩性与平方和界保留。**建议补写维数条件。** 若原 $b>a_0$，可改取 $\min(b,a_0)$。对每个单位向量 $v$，线性映射 $z\mapsto B(z)v$ 是秩至多 $a_0$ 的收缩，其 Hilbert–Schmidt 范数平方即 $\sum_h\|B_hv\|^2\le a_0$。这同样适用于 $A$。因而即使只剩很小的低块，也满足似然核稿 §1 的边长约束。真正使用的是 §2 的条件性结论，加上主稿式 (4) 提供的好设计概率。

### 5.1 核恒等式与范数

取 $m=\lceil n/2\rceil$，奇数样本时把规则看作忽略最后一列的 $2m$ 列函数。设 $\nu$ 是 $z$ 的分布，$U=\{\|B(z)\|\le1/4\}$，$\nu_0=\mathbf1_U\nu$ 为不归一化限制。写 $D=B(z),H=B(w)^*$。对称复矩阵有
$$
 (I+H)\big((I+D)^{-1}+(I+H)^{-1}-I\big)(I+D)=I-HD .
$$
中间括号的实部至少 $I/3$，因各逆矩阵距 $I$ 至多 $1/3$。两两密度比乘积的高斯积分存在，$2m$ 列消去平方根分支。于是
$$
 \mathbb E_I l_z\overline{l_w}
 =\det(I-HD)^{-m}
 =\mathbb E_G e^{\langle B(w)G,B(z)G\rangle_F}.
$$
最后一步可先对 Hermitian 的 $HD$ 积分，再沿这个实维数等于复矩阵空间复维数的实子空间解析延拓，$\|HD\|\le1/16$ 保证绝对收敛。即使 $D,H$ 不交换也成立。

设 $\mathcal D=\{G:\|z\mapsto B(z)G\|\le2\sqrt m\}$，主稿式 (4) 蕴含 $\Pr(\mathcal D)\ge1/2$。$G$ 为 $a_0\times m$ 标准复高斯矩阵。取到该闭凸集的 Frobenius 投影 $G_0$，$R_G=G-G_0$。线性映射的 Gram 矩阵满足平方三角界，逐点取指数借助 Schur 乘积及幂级数保持正定核偏序，给出
$$
 e^{\langle B(w)G,B(z)G\rangle_F}\preceq
 e^{8m w^*z}\,e^{2\langle B(w)R_G,B(z)R_G\rangle_F}.
$$
这里没有逐点实数序的含义。第一核在 $L^2(\nu)$ 上的单项式特征值为 $(16m\lambda^2/n)^{|a|}$，因为 $6\alpha\sigma=\lambda$ 且每个复坐标的二阶矩是 $2\lambda^2/n$。故范数为一，压缩到 $\nu_0$ 后至多一。第二核为正定核，对角线至多 $e^{\|R_G\|_F^2/8}$。将第二核写成特征映射的内积，则逐点乘积算子是“先乘特征向量、逐坐标作用第一核、再乘伴随”的复合，故范数至多同一对角上界。

这里甚至无需最优等周常数。把距离函数写成标准实高斯坐标的函数 $a$，Lipschitz 常数至多 $1/\sqrt2$，且 $\Pr(a=0)\ge1/2$。两个独立标准实高斯 $U_1,U_2$ 沿 $U_t=U_1\cos t+U_2\sin t$ 旋转，$0\le t\le\pi/2$。$\dot U_t$ 和 $U_t$ 独立。对导数积分用 Jensen，得到
$$
 \mathbb E e^{s(a(U_2)-a(U_1))}\le e^{\pi^2s^2/16}.
$$
非光滑时可平滑后取极限。限制到 $a(U_1)=0$ 后优化 $s$，得到
$$
 \Pr(\|R_G\|_F>t)\le2e^{-4t^2/\pi^2},\qquad
 \mathbb E e^{\|R_G\|_F^2/8}
 \le1+\frac{2}{32/\pi^2-1}<2.
$$
故似然比 Gram 核在 $L^2(\nu_0)$ 的算子范数小于二，积分映射的范数平方也小于二。用在白化后的 $f-v$，接受集合包含于 $U$，于是接受部分的未归一化平方风险至多 $2\mathbb E_V\|f-v\|^2$。奇数样本的最后一列只为分析添加，其密度积分为一。

### 5.2 拒绝概率及对上游估计的依赖

这里依赖主稿 (4) 和实高斯乘法的矩界，所用前提见 [Hermite 估计](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) §2–4。对于第一条，$m\ge C(b+\log^2(4d))$、系数 Gram 矩阵 $\preceq I$，取固定误差一即可保证 $\Pr(\mathcal D)\ge1/2$。对第二条，取整数 $j=\lceil\log(4dn)\rceil$，从常数层反复乘 $A(g)$ 共 $j$ 次，进入每次乘法前次数至多 $j-1$。因此该稿 §3 末尾的乘法界给
$$
 \mathbb E\operatorname{tr}A(g)^{2j}
 \le a_0[2\sqrt{2b+j\sqrt b}]^{2j}.
$$
若 $b\le n,\log^2(4d)\le n$，则 $j\le3\sqrt n$。对实部和虚部分别用 Markov，再合并，除概率 $2d e^{-2j}\le1/(8dn^2)$ 外，
$$
 \|A(g+ig')\|\le4e\sqrt{5n}.
$$
(B) 使 $3\alpha+3\alpha\sigma\,4e\sqrt5<1/8$，所以拒绝概率至多 $1/n$，包括 $n\gg d$ 的情形。于是两个主块都得 (A)。本节检验的是上述矩估计如何进入逆向证明，Hermite 算子本身的完整审查另计。

## 6. 接回整把尺

1. **白化与谱分割。** $s=1-2|a|+3r/4$ 满足 $3\eta/4\le s\le2\eta$ 且 $s\le7/4$。$T_*=T_0+3rI/4$，$T'=T_*+\alpha s E(x)$，则 $\|T'-T_0\|\le r$ 且 $T'\succeq T_0+rI/2$。对 $C_*=(T_*)_{SS}$，$W=\sqrt s C_*^{-1/2}$ 是收缩。白化后为 $I+\alpha WD(x)W$。其系数平方和 $\preceq WN_SW$，后者的第 $j$ 个特征值等于 $N_S^{1/2}W^2N_S^{1/2}$ 的第 $j$ 个特征值，至多 $\lambda_j(N_S)$。取 $k=\min(p,\lfloor c_0n\rfloor)$。若低块非空，主稿门槛常数够大即有 $k+1>u_S$，从定义得 $\lambda_{k+1}\le u_S$。压缩再平方只会减小低块平方和。高块则可用第 5 节的秩证明取 $b=k$。先令 $c_0$ 充分小，再取 $C_0$ 充分大，就同时满足两主块的设计和拒绝概率要求。

2. **三组实验。** 设白化位移的高、低和跨块映射为 $P,Q,M$。对角块单独让协方差为 $I+3\alpha P(x)$、$I+3\alpha Q(x)$，缺行补独立标准高斯。第三组对角块为 $I$、跨块为 $X=3\alpha M(x)$。三组独立，相加除以 $\sqrt3$，再逆白化，协方差恰为 $T'_{SS}$。对近最优的原规则减 $T_*$，投影到半径 $R_0=2r\sqrt d$ 的球，目标 $v=\alpha s E(x)$ 在球中。积分掉补入的标准行，风险仍至多 $2\mathcal M_S$。

3. **从一份平移观测得到三份。** 复制后的噪声协方差为 $(128^2/n)\mathbf1\mathbf1^\top\otimes I$，另加独立噪声的协方差为 $(128^2/n)(3I-\mathbf1\mathbf1^\top)\otimes I$，合并恰得三份独立的 $x+\sigma g/\sqrt n$。第三份经过 $3\alpha M$ 后的噪声协方差至多 $(3\alpha\sigma)^2 I/n=\lambda^2 I/(4n)$，因为 $M$ 是 Frobenius 收缩。补独立高斯到 $\lambda^2 I/(2n)$ 即可用 (K)，同时 $\|X\|\le3\alpha\le\kappa$ 且 $k\le n$。质量界不含长边维数。

4. **迭代与余项。** 对给定真值，各份数据独立，逐次固定其他输入调用 (A) 后积分，并每次投影回球。所有接受准则和实际积分均不含真值，$B,C,V$ 等真值相关量只出现在风险分析。空块积分已知噪声即可。三次后风险为 $O(\mathcal M_S+dr^2/n)$。主稿 §3 下界给 $\mathcal M_S\gtrsim d\min(r^2,d^2/(np^2))\ge dr^2/n$，最后一步用 $p\le d,r\le1$。下界中的频率选择满足 $\sum_iP_i\preceq2T_0$，故权重和至多 $2p$，保留至少 $d/16$ 个小权重方向后翻一位的白化差至多 $64\epsilon_0/\sqrt n$，其中 $\epsilon_0$ 是下界使用的独立小常数。相对熵和判错率论证一致。$d=1,2$ 取 $I_d$ 也满足投影条件。最后除以 $\alpha s$ 再加回 $T_0$，平方风险至多 $C\eta^{-2}\mathcal M_S$。

## 7. 尝试破坏证明的例子与数值复查

**删去二次映射的末值截断会失败。** 取 $k=n=p_2=1$，固定 $0<|x|<\kappa$，$C=1-x^2$，测试多项式 $h_j(z)=z^j/\sqrt{j!}$ 的标准复高斯范数为一。若在 (F) 中去掉区域限制，由 Jensen 和圆高斯矩，
$$
 \mathbb E H(S,B)^2\ge
 \frac{|\lambda x|^{2j}}{j!}\mathbb E|S-iB|^{4j}
 =\left(\frac{4|\lambda x|^2}{C^2}\right)^j\frac{(2j)!}{j!}
 \longrightarrow\infty .
$$
单靠任意小的固定 $\lambda$ 不能把该复合算子变成全空间有界算子。

**删去上块数据截断后，直接对形变权重取二阶矩会失败。** 取 $k=n=1$，$X=0$，$q=0$，此时 $B$ 为标准实高斯，$D=B-B'$。当 $B=b\to+\infty$ 时，$D=b-R+O(1/b)$。于是 $\mathbb E e^{D^2}=\infty$。这解释了为什么 (I) 必须保留 $\mathcal A$ 给出的负指数。此例只排除该简化论证，不排除其他方法。

**数值复查。** 用 NumPy 2.4.4、随机种子 20261217，对 360 组小矩阵做独立代入，$1\le k\le4$，$k\le n\le k+2$，$1\le p_2\le5$。将 $\|X\|$ 取为 0.65 以放大代数残差，只检验恒等式。配方与 (D) 展开最大残差除以 $1+|\text{原指数}|$ 为 $5.53\times10^{-16}$。非交换复对称矩阵的似然行列式恒等式最大绝对误差为 $1.34\times10^{-15}$。对 $h=1$ 的奇异值压缩，步长 $2\times10^{-5}$ 的中心差分 Jacobian 与解析式的最大相对误差为 $1.42\times10^{-9}$ 以内。另对单位球边界的左右奇异向量检查形变后仍固定，最大误差为 $1.65\times10^{-15}$。这些检查辅助排查符号、转置和维数错误，全部风险不等式依靠上文推导。
