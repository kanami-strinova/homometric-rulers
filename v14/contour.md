# 矩阵算子球上的复积分变形

2026 年 12 月 17 日，独立推导。以下先证明积分恒等式，再估计行列式、平移残差及高斯尾部。最后说明在何种条件下可把这些界合用。

## 1. 记号和结论

取 $1\le k\le n$，$N=kn$，$R=K\sqrt n>0$，
$$
\Omega=\{S\in\mathbb R^{k\times n}:\|S\|_{\rm op}\le R\}.
$$
将矩阵按固定顺序看作长度 $N$ 的向量。给定实矩阵 $B$，把每个奇异值 $\beta_j$ 换成 $\min(\beta_j,R)$、保留左右奇异向量，得到 $B_0$。$\varphi$ 为固定光滑实函数，取值在 $[0,1]$，在 $[0,1/4]$ 等于一，在 $[1,\infty)$ 等于零。写
$$
L=\varphi(SS^\top/R^2),\quad P=\varphi(S^\top S/R^2),\quad
Q(S)=LB_0P,\quad T_b(S)=S+\mathrm i b Q(S),\quad 0\le b\le1 .
$$
记 $T=T_1$，$q=q(S)=\#\{j:\sigma_j(S)\ge R/2\}$。对每个整函数 $f:\mathbb C^N\to\mathbb C$，
$$
\boxed{\displaystyle
\int_\Omega f(S)\,dS=\int_\Omega f(T(S))\det DT(S)\,dS.} \tag{1}
$$
这里 $DT$ 是对 $N$ 个实变量求导后按列排出的 $N\times N$ 复矩阵。式 (1) 使用复行列式本身。行列式无需处处非零。

对 $0\le b\le1$，有
$$
\boxed{\displaystyle
|\det DT_b(S)|\le
\big(1+4\|\varphi'\|_\infty\, b\|B_0\|_{\rm op}/R\big)^{(k+n)q}
\le \exp(C_\varphi n q).} \tag{2}
$$
常数 $C_\varphi$ 与 $k,n,K,B$ 无关。若 $S$ 有独立 $N(0,C^{-1})$ 列，$I_k/2\preceq C\preceq I_k$，则对 $K\ge32$ 和 $t\ge0$，
$$
\boxed{\displaystyle \Pr(q\ge t)\le e^{-K^2nt/256}.} \tag{3}
$$
概率在未截断的高斯分布下计算，因而也控制 $\Omega$ 内的坏集合质量。

## 2. 积分不变，含边界重奇异值

对边界上任一点 $S$，取任意一对对应最大奇异值 $R$ 的实单位向量 $u,v$。由 $Sv=Ru,S^\top u=Rv$ 及 $\varphi(1)=0$，
$$
u^\top L=0,\quad Pv=0,\quad
T_bv=Ru,\quad T_b^\top u=Rv.
$$
故整个边界同伦都在 $\det(T_bT_b^\top-R^2I_k)=0$ 上。这里必须用普通转置。为避免该复超曲面奇点处的切空间问题，直接使用固定的线性泛函 $\eta(H)=u^\top H v$。对任意增量 $H$，
$$
u^\top DQ(S)[H]v
=u^\top DL(S)[H] B_0 P v
+u^\top L B_0 DP(S)[H]v=0 .
$$
所以将 $\eta$ 视为行向量，记 $J=DT_b$、$\dot T_b=\partial_b T_b$，有
$$
\eta J=\eta,\qquad \eta\dot T_b=0. \tag{4}
$$
若沿边界作光滑参数化，每个实切方向都被 $\eta$ 消去，因为 $u^\top S'v\le R$ 在 $S'=S$ 取到最大值。由 (4)，所有边界同伦方向的像均在同一复超平面内，故全纯顶形式的拉回为零。这个论证无需对奇异向量求导。

以下用散度把边界论证写成不依赖分片选择的积分证明。$Q$ 在实矩阵空间光滑，证明见第 3 节。令
$$
W_b(S)=f(T_b(S))\operatorname{adj}(J)\dot T_b(S).
$$
对实变量求导，全纯性和混合偏导可交换给出
$$
\partial_b\big(f(T_b)\det J\big)=\operatorname{div}_S W_b. \tag{5}
$$
具体地，$\sum_j\partial_{S_j}\operatorname{adj}(J)_{ji}=0$，将余子式按排列展开后，含相同二阶偏导的项交换两列即两两抵消。对 $f$ 求导的项用 $J\operatorname{adj}(J)=(\det J)I$，对 $\dot T_b$ 求导的项用行列式微分公式。整个计算不涉及 $J^{-1}$。由 (4)，在边界有
$$
\eta W_b=f(T_b)\eta J\operatorname{adj}(J)\dot T_b
=f(T_b)(\det J)\eta\dot T_b=0. \tag{6}
$$

为直接核对散度积分，令 $r(S)=\|S\|_{\rm op}$，取函数 $\chi_\varepsilon$ 在 $r\le R-\varepsilon$ 为一，在 $r\ge R$ 为零，中间线性插值，其中 $0<\varepsilon<R/2$。$r$ 对每个实坐标均为 Lipschitz 函数，逐坐标分部积分给
$$
\int\chi_\varepsilon(r)\operatorname{div}W_b\,dS
=-\int\chi_\varepsilon'(r)\,\nabla r\cdot W_b\,dS .
$$
在环带内几乎处处所有偏导都存在。固定此处的任意最大奇异向量对 $u,v$，由 $r(S')\ge u^\top S'v$ 且在 $S$ 取等，必有 $\nabla r=\eta$。径向投影 $\bar S=RS/r(S)$ 保留同一对奇异向量。因此 (6) 给 $\eta W_b(\bar S)=0$，且
$$
|\nabla r\cdot W_b(S)|
\le \|W_b(S)-W_b(\bar S)\|_2
\le C\|S-\bar S\|_F\le C\sqrt{k}\,\varepsilon .
$$
这里只取固定维数和固定紧集的光滑界。右端分部积分中 $\varepsilon^{-1}$ 被抵消，环带体积随 $\varepsilon$ 趋零，由球体积按 $R^N$ 缩放即知。令 $\varepsilon\downarrow0$ 得 $\int_\Omega \operatorname{div}W_b=0$。由 (5) 在 $b$ 从零至一积分即得 (1)。同样的证明对包含整个同伦像的开集上全纯的 $f$ 也适用。

## 3. 行列式只支付大奇异值对应的维数

把 $\varphi$ 从非负半轴光滑延拓为实轴上紧支撑的函数。在实对称矩阵 $A$ 的正交特征基中，
$$
\big(D\varphi(A)[H]\big)_{ij}=
\varphi^{[1]}(\lambda_i,\lambda_j)H_{ij},\qquad
\varphi^{[1]}(x,y)=
\begin{cases}
(\varphi(x)-\varphi(y))/(x-y),&x\ne y,\\
\varphi'(x),&x=y.
\end{cases}
$$
可由 Fourier 反演直接得到。对 $e^{\mathrm itA}$ 微分，导数是 $\mathrm it\int_0^1 e^{\mathrm it(1-s)A} H e^{\mathrm itsA}\,ds$。在特征基中逐项积分即为上式。更高阶微分至多引入 $|t|$ 的相应幂，因 Fourier 变换快速衰减，所有阶均可在积分内计算。特别地，谱重合时仍光滑。对半正定 $A$，微分的 Frobenius 算子范数至多为 $M=\sup_{x\ge0}|\varphi'(x)|$。

若 $A$ 为 $d'\times d'$，有 $q$ 个特征值至少为 $1/4$，则微分输出在两个指标均属于其余 $d'-q$ 维子空间时恒为零。对实对称增量，其像空间维数至多
$$
\frac{d'(d'+1)-(d'-q)(d'-q+1)}{2}
=\frac{q(2d'-q+1)}{2}\le d'q
$$
（$q=0$ 时按零计）。$SS^\top/R^2$ 和 $S^\top S/R^2$ 的此类特征值数目相同，均为 $q(S)$。因此作为实矩阵空间上的线性映射，
$$
\operatorname{rank}(DQ)\le\operatorname{rank}(DL)+\operatorname{rank}(DP)\le(k+n)q.
$$
这里估计的是微分的像空间维数。由 $\|S\|_{\rm op}\le R$，两个二次映射的微分在 Frobenius 范数下均至多为 $2/R$。又 $\|L\|_{\rm op},\|P\|_{\rm op}\le1$，故
$$
\|DQ\|_{F\to F}\le4M\|B_0\|_{\rm op}/R.
$$
实矩阵 $DQ$ 复化后算子范数不变。非零特征值按代数重数计至多 $(k+n)q$ 个，各自的模不超过上界。对 $J=I+\mathrm i b DQ$ 取行列式即得 (2)，可取 $C_\varphi=2\log(1+4M)$。

## 4. 平移残差的秩与范数

令 $b_0=\|B_0\|_{\rm op}$、$\Delta_0=B_0-Q$、$\Delta=B-Q$、$r_B=\#\{j:\beta_j>R\}$。有
$$
\|Q\|_{\rm op}\le b_0,\quad
\operatorname{rank}\Delta_0\le2q,\quad
\|\Delta_0\|_{\rm op}\le2b_0,\quad
\|\Delta_0\|_F^2\le2q b_0^2,\quad
\|\Delta_0\|_*\le 2q b_0 . \tag{7}
$$
秩界来自 $\Delta_0=(I-L)B_0+LB_0(I-P)$。Frobenius 界可直接看 $S$ 的左右奇异基。若 $L,P$ 在这两组基的对角元为 $l_i,p_j$，则 $\Delta_0$ 的对应矩阵元为 $(1-l_i p_j)(B_0)_{ij}$。系数在 $[0,1]$ 内，非零位置只落在前 $q$ 行或前 $q$ 列。每行、每列的平方和均至多 $b_0^2$。最后用秩及 Frobenius 范数得核范数界。

由截断定义进一步得到
$$
\begin{aligned}
\operatorname{rank}\Delta&\le r_B+2q,\\
\|\Delta\|_{\rm op}&\le(\|B\|_{\rm op}-R)_++2b_0,\\
\|\Delta\|_F&\le\left(\sum_j(\beta_j-R)_+^2\right)^{1/2}+\sqrt{2q}\,b_0,\\
\|\Delta\|_*&\le\sum_j(\beta_j-R)_++2q b_0.
\end{aligned} \tag{8}
$$
特别地，$q=0$ 时 $Q=B_0$ 且 $DT=I$。若 $B$ 本身超过截断阈值，$B-Q$ 的秩仍可能为正。比较完整平移 $S+\mathrm iB$ 时不能省略 $B-B_0$。另有 $\|T_b(S)\|_{\rm op}\le R+b b_0\le2R$。

## 5. 大奇异值个数的尾界

只需证明整数 $1\le t\le k$ 的情形，实数取上整即可。令
$$
F_t(S)=\sup_{U\in\mathbb R^{k\times t},\ U^\top U=I_t}\|U^\top S\|_F
=\left(\sum_{j=1}^t\sigma_j(S)^2\right)^{1/2}.
$$
最后一步由投影迹的最大值或直接在奇异基中求得。对任意 $k\times t$ 矩阵 $A$，将列空间补为 $t$ 维正交标架，得 $\|A^\top S\|_F\le\|A\|_{\rm op} F_t(S)$。

在这些正交标架上取**算子范数**的 $1/2$ 网，大小至多 $5^{kt}$。事实上极大 $1/2$ 分离集中心的半径 $1/4$ 开球不交，且同处于半径 $5/4$ 的球内，在 $kt$ 维实矩阵空间中比较体积即得。由上一个不等式，某个网点满足 $\|U^\top S\|_F\ge F_t(S)/2$。因此 $q\ge t$ 时至少一个网点满足
$$
\|U^\top S\|_F^2\ge R^2t/16=K^2nt/16 .
$$
对固定网点，列协方差 $U^\top C^{-1}U\preceq2I_t$，故平方范数随机受控于 $2\chi^2_{nt}$。在 $\chi^2$ 的矩母函数中取参数 $1/4$，再用并集界得到
$$
\Pr(q\ge t)\le
5^{kt}2^{nt/2}\exp(-K^2nt/128)\le \exp(-K^2nt/256)
$$
对 $K\ge32$ 成立，其中用到 $k\le n$。证毕。

## 6. 与高斯积分合用时的常数

例如固定 $A\ge0$ 和 $0\le\gamma<1/256$，由 (3)
$$
\mathbb E[\mathbf1_{\{q\ge1\}}e^{A n q+\gamma K^2nq}]
\le\sum_{j=1}^k e^{-[(1/256-\gamma)K^2-A]nj}.
$$
所以 $K$ 足够大时，(2) 的行列式代价可由尾界吸收。若 $\|B\|_{\rm op}\le\delta R$、$\delta\le1$，则 (7) 给
$$
\tfrac12\|C^{1/2}(B-Q)\|_F^2\le\delta^2 K^2nq .
$$
当 $\delta^2<1/256$，这个指数也能和行列式一起吸收。若 $\|B\|_{\rm op}$ 不受此小常数约束，仍可用 (7)、(8)，但需要单独检查实际指数前的系数和 $B$ 的分布。

**不可直接推出的结论。** 单凭 $\|B_0\|_{\rm op}\le R$ 不能保证任意高斯平移后的绝对积分一致有界。取 $k=n=1,C=1,B=R$，$f(z)=\exp(-(z-\mathrm i R)^2/2)$。对 $S=xR$，$0<x<1$，有
$$
|f(T(S))|=\exp\!\left(\frac{R^2}{2}\big[(1-\varphi(x^2)^2)^2-x^2\big]\right),\qquad
|DT(S)|\ge1.
$$
当 $x$ 从左趋于一，$\varphi(x^2)=O(1-x)$，故方括号在某个固定的闭子区间上有严格正下界。于是绝对积分随 $R$ 指数增长。该例与 (1) 不矛盾，恰好说明复积分中的抵消和绝对积分的控制需要区分。

## 7. 若平移量是小方差高斯矩阵

还有一种可用于随机 $B$ 的估计。先对每个确定的 $B$ 作积分变形，再在外部对 $B$ 积分。沿用第 5 节的 $F_t$，置 $F_0=0$。第 4 节的行列求和可加强为
$$
\|\Delta_0\|_F^2\le 2F_q(B_0)^2\le 2F_q(B)^2,\qquad
\|\Delta\|_F^2\le 2F_{r_B}(B)^2+4F_q(B)^2
\le 6F_{\min(k,r_B+q)}(B)^2. \tag{9}
$$
因为任意 $q$ 个正交行或列方向的投影平方和均不超过前 $q$ 个奇异值的平方和。这样可以避免把整个 $\|B\|_{\rm op}^2$ 的尾部乘上随机的 $q$。

具体而言，假设 $B$ 向量化后为中心实高斯，协方差 $\preceq\sigma^2 I_{kn}$，$0<\sigma^2\le1$。固定 $A,\gamma\ge0$，若 $192\gamma\sigma^2\le1$，$K$ 足够大（只依赖 $A$），则
$$
\mathbb E\left[\mathbf1_{\{q+r_B\ge1\}}
\exp\{A n q+\gamma\|\Delta\|_F^2\}\right]\le C e^{-cK^2 n}. \tag{10}
$$
式 (10) 作为概率界只用 $S,B$ 各自的边际分布。若在 (1) 中把 $B$ 当作外部参数，则必须另行确保积分变量 $S$ 变化时 $B$ 固定。

证明时对 $F_j(B)$ 用相同的 $1/2$ 网，平方至多为网点最大投影平方的四倍。每个投影向量的协方差 $\preceq\sigma^2 I_{nj}$，无需列独立。于是
$$
\mathbb E e^{12\gamma F_j(B)^2}
\le 5^{kj}\mathbb E e^{48\gamma\sigma^2\chi^2_{nj}}
\le5^{kj}2^{nj/2}.
$$
同理第 5 节的尾界给 $\Pr(r_B\ge l)\le e^{-K^2nl/256}$。对 $q=t,r_B=l$，令 $j=\min(k,t+l)$。两尾界取小给联合概率至多 $e^{-K^2n(t+l)/512}$。用 (9) 和柯西不等式，对应的期望贡献至多
$$
e^{Ant-K^2n(t+l)/1024}\left(5^{kj}2^{nj/2}\right)^{1/2}.
$$
对 $t+l\ge1$ 求和得到 (10)。因此在小方差条件下，即使 $B$ 有无界支撑，也可同时吸收截断平移残差和行列式的代价。
