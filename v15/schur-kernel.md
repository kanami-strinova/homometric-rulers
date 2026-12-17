# 矩阵行列式核的 Schur 块、对称限制和无偏估计

2026 年 12 月 17 日。这里处理 [v12 秩引理](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v12/rank.md) 所需的谱估计。只访问有限阶多项式，未对任何无穷阶截断的误差作假设。$n$ 是全矩阵核的指数，$N$ 是实高斯样本数，两者不能直接混用。

**结论。** 对全矩阵空间的 $q$ 次系数张量，核 $\det(I-Y^*X)^{-n}$ 在分拆 $\lambda$ 的 Schur 块上的特征值是
$$
 g_{\lambda}(n)=\frac{1}{q!}\prod_{(i,j)\in\lambda}(n+j-i).
$$
行数至多 $m$ 的多项式限制到对称矩阵后只含行数至多 $2m$ 的对称块。若再有宽度至多 $w$，则限制后的宽度仍至多 $w$。平移、取任意点的齐次系数、可逆或奇异的左右乘及对称合同均保留相应限制。在 $N\ge \min(p,2m)$ 时可在整个正定锥上做同一个无偏估计，方差见式 (8)。**一般的 Frobenius 收缩未必保留这些条件**，末节给出反例。

## 1. 约定和出处

取 $E=M_{r,s}(\mathbb C)$，$r\le s$，或 $E=S_p(\mathbb C)=\{X=X^\top\}$。方形全矩阵是 $r=s=p$ 的特例。用 $\langle Y,X\rangle=\operatorname{Tr}(Y^*X)$，在第二变量线性。$\operatorname{Sym}^q(E)$ 取环境张量积的范数，系数 $v$ 表示 $P_v(X)=\langle v,X^{\otimes q}\rangle$，普通 Fischer 范数平方为 $q!\|v\|^2$。定义
$$
 \langle Y^{\otimes q},G_q X^{\otimes q}\rangle
 =[t^q]\det(I-tY^*X)^{-\nu}. \tag{1}
$$
全矩阵取 $\nu=n$，记 $G_q^F(n)$。对称矩阵取 $\nu=N/2$，记 $G_q^S(N)$。这里 $n,N$ 均为正整数。对称空间是实对称矩阵的复化，实样本的 Hermite 计算用这个空间。在式 (1) 中只提取多项式系数，允许固定 $X,Y$ 在矩阵球的边界。

将分拆 $\lambda\vdash q$ 的行数记作 $\ell(\lambda)$，宽度记作 $\lambda_1$，方格行列从 1 开始。以 $\Delta_j$ 表示左上 $j$ 阶子式，置
$$
 \Delta_\lambda(X)=\prod_{j\ge1}\Delta_j(X)^{\lambda_j-\lambda_{j+1}} .
$$
全矩阵的 $\lambda$ 块由 $\Delta_\lambda(UXV^*)$ 张成，对称矩阵的 $\mu$ 块由 $\Delta_\mu(UXU^\top)$ 张成，$U,V$ 为相应大小的酉矩阵。只保留行数至多 $r$ 或 $p$ 的分拆。这些块两两正交、不可约、无重数。在通常的表示记号下，全矩阵的两侧 Schur 因子都对应 $\lambda$，对称矩阵只用一个 Schur 因子，对应 $2\mu=(2\mu_1,2\mu_2,\ldots)$，其中是否写对偶取决于多项式作用约定。**下文对称块宽度始终指 $\mu_1$**。

- [Arazy 与 Upmeier，§1 式 (1.11)–(1.17)，PDF 第 5 页](https://www.esi.ac.at/preprints/esi762.pdf#page=5) 写出上述子式乘积、不可约分解、Fischer 核与 Faraut–Korányi 展开。[式 (1.18)–(1.21)](https://www.esi.ac.at/preprints/esi762.pdf#page=6) 给出离散参数下的行数限制和范数。
- [Roos，§§3.1–3.3，PDF 第 9–10 页](https://arxiv.org/pdf/math/0410109#page=9) 给出矩形全矩阵球与复对称矩阵球的行列式和参数。前者为 I 型，根重数参数 $a=2$，后者为 III 型，$a=1$。因而上面展开中的广义阶乘为 $\prod_i(\nu-(i-1)a/2)^{\uparrow\lambda_i}$。换成这里的张量范数须除以 $q!$。
- [Zinn-Justin，§2 命题 1 的式 (2.1) 和命题 2 前的谱分解](https://arxiv.org/pdf/0907.2719#page=3) 用 Jucys–Murphy 元素得到全矩阵的格子乘积。[§3 命题 4 与命题 5 之间](https://arxiv.org/pdf/0907.2719#page=7) 出现对称情形的 $N+2j-1-i$。该文计算置换和配对的 Gram 矩阵。转到 (1) 要另核 $q!$ 和 $2^q$，下面直接计算这两个常数。

## 2. 两个核的特征值与归一化

核对相应酉群不变，故 $G_q$ 在各块为标量。取 $J=[I_r\ 0]$，或在对称情形取 $J=I_p$。因 $\Delta_\lambda(J)=1$，只需在 $G_q J^{\otimes q}$ 上求 $\Delta_\lambda$ 的系数张量内积。

**全矩阵。** 写 $X=[X_0\ X_1]$，$X_0$ 为 $r$ 阶方阵。取 $r\times n$ 的独立标准复高斯矩阵 $Z$，每个实部、虚部方差 $1/2$，令 $W=ZZ^*$。对充分小的 $t$，
$$
 \det(I_s-tJ^*X)^{-n}=\det(I_r-tX_0)^{-n}
 =\mathbb E\exp(t\operatorname{Tr}WX_0)
 =\mathbb E\exp(t\langle WJ,X\rangle).
$$
中间的高斯积分先对 Hermitian 的 $X_0$ 由酉对角化算出，再按实基复化逐阶延拓。提取系数给 $G_q^F(n)J^{\otimes q}=\mathbb E[(WJ)^{\otimes q}]/q!$。所以标量为 $\mathbb E\Delta_\lambda(WJ)/q!$。

依次把 $Z$ 的第 $i$ 行投影到前 $i-1$ 行的正交补，记残差平方长度为 $R_i$。在 $i\le\min(r,n)$ 时，给定前面各行，$R_i$ 的分布为形状 $n-i+1$、尺度 1 的 Gamma 分布，与前面各行无关。因此各 $R_i$ 独立，$\Delta_j(W)=\prod_{i\le j}R_i$，$\Delta_\lambda(WJ)=\prod_{i=1}^{\ell(\lambda)}R_i^{\lambda_i}$。若 $\ell(\lambda)>n$，末个正幂子式因秩不足为零。两情形统一为
$$
 \boxed{\displaystyle
 G_q^F(n)\big|_\lambda
  =g_\lambda(n)I,\qquad
 g_\lambda(n)=\frac{1}{q!}\prod_{(i,j)\in\lambda}(n+j-i).} \tag{2}
$$

**对称矩阵。** 取 $p\times N$ 标准实高斯矩阵 $Z$，这次令 $W=ZZ^\top/2$。对实对称 $X$，
$$
 \det(I-tX)^{-N/2}=\mathbb E\exp(t\operatorname{Tr}WX).
$$
取系数后复化。此处高斯积分只在 $Y=I_p$ 使用，一般的 $Y^*X$ 未必对称。行投影后的 $R_i$ 改为实卡方平方长度除以二，形状 $(N-i+1)/2$、尺度 1。对实 Bartlett 分解可核对 [Rouault，命题 2.1(1)](https://arxiv.org/pdf/math/0607767#page=7)。由相同的子式乘积，得到
$$
 \boxed{\displaystyle
 G_q^S(N)\big|_\mu
 =s_\mu(N)I,\qquad s_\mu(N)=\frac{1}{2^q q!}
                 \prod_{(i,j)\in\mu}(N+2j-i-1).} \tag{3}
$$
$\ell(\mu)>N$ 时因 $(N+1,1)$ 一格，乘积为零。一次项分别为 $n$ 和 $N/2$。二次项的两个块分别为 $n(n+1)/2,\ n(n-1)/2$ 与 $N(N+2)/8,\ N(N-1)/8$，仅保留所在维数允许的块。特别地，令 $N=2n$ 时两个空间的列形分拆取值不同。限制核对应算子压缩，不能视为直接保留分拆标签。

## 3. 长度和宽度分别怎样传到对称空间

令 $\mathcal L_{m,q}$ 为行数至多 $m$ 的块的直和，$\mathcal W_{w,q}$ 为宽度至多 $w$ 的块的直和。上标 $F,S$ 区分两个空间。先在给定次数 $q$ 上讨论。

**行数与低秩纯幂。** 在各自空间都有
$$
 \mathcal L_{m,q}
 =\operatorname{span}\{B^{\otimes q}:\operatorname{rank}B\le m,\ B\in E\}. \tag{4}
$$
右侧的正交补是所有在秩至多 $m$ 的矩阵上恒为零的齐次多项式。这是酉群不变子空间，因无重数必是整块的直和。若 $\ell(\lambda)>m$，则 $\Delta_\lambda$ 含正幂的 $\ell(\lambda)$ 阶子式，所有酉变换也在该集合上消失。若 $\ell(\lambda)\le m$，在左上 $\ell(\lambda)$ 阶为单位阵、其余为零的矩阵上 $\Delta_\lambda=1$。对称情形证明相同。亦可只用实低秩矩阵生成对应的复线性张成，因为秩至多 $m$ 的矩阵用 $UV^\top$ 参数化，对称矩阵可用 $UU^\top$ 作复参数化，实参数上的多项式恒等式可复化。

在方阵情形，$i:S_p\hookrightarrow M_p$ 是等距嵌入。记 $i_q=i^{\otimes q}$ 限于对称张量幂。限制多项式对应系数算子 $i_q^*$，且
$$
 i^* B=\tfrac12(B+B^\top),\quad
 \operatorname{rank}(i^*B)\le 2\operatorname{rank}B,\quad
 i_q^*\mathcal L^F_{m,q}\subseteq\mathcal L^S_{\min(p,2m),q}. \tag{5}
$$
这里是转置，不能换成共轭转置。翻倍一般无法删去。取 $p=2m$，$B=\begin{pmatrix}0&I_m\\0&0\end{pmatrix}$，则 $i^*B$ 可逆。令 $q=2m$，$(i^*B)^{\otimes q}$ 与对称空间的行列式系数配对非零，因此确有 $\mu=(1^{2m})$ 分量。

**宽度与秩一方向。** 有
$$
 P\in\mathcal W_{w,q}
 \ \Longleftrightarrow\
 \deg_t P(X+tD)\le w
 \quad\text{对所有 }X\in E,\ D\in E,\ \operatorname{rank}D\le1 . \tag{6}
$$
每个子式沿秩一方向至多一次，因展开时两列都取自 $D$ 即线性相关。$\Delta_\lambda$ 有 $\lambda_1$ 个子式因子，计重数。反向看，右边规定的子空间酉不变。在 $X=J,D=e_1e_1^\top$（矩形时为相应大小的首坐标矩阵）处，$\Delta_\lambda(X+tD)=(1+t)^{\lambda_1}$，故任何宽度大于 $w$ 的整块都不可能包含在该子空间内。不可约且无重数即得 (6)。对称秩一方向也是全矩阵秩一方向，所以 $i_q^*\mathcal W^F_{w,q}\subseteq\mathcal W^S_{w,q}$。

**白化和重新取系数。** 设多项式 $P$ 每阶都满足相同的行数、宽度限制。从 $P(H+AXB)$ 提取任意次的齐次项，或在对称空间用 $P(H+AXA^\top)$，限制仍成立。对 (4) 的单个生成元，平移后每阶系数是同一个线性函数的纯幂乘常数，左右乘的伴随把系数矩阵变为 $A^*CB^*$，秩不会增大。对 (6)，左右乘把秩一方向变成至多秩一方向，平移不改变方向。若总多项式满足 (6)，对 $P(z(X+tD))$ 比较 $z$ 的各次系数，每个齐次分量也满足 (6)。从矩形空间先作 $H+AXB$，再把 $X$ 取为对称方阵时，按以上顺序用 (5)–(6) 即可。特别地，白化所用的 $X\mapsto\Sigma^{1/2}X\Sigma^{1/2}$ 不会引入新的行数或宽度代价。

## 4. 行数控制逆，宽度控制正向算子

设 $1\le h\le N$，记 $D_{N,h}=(N!/(N-h)!)^{1/h}$。令 $h=\min(p,2m)$，假定 $N\ge h$，$m\ge1$。由式 (3) 按列分组，第 $j$ 列高度 $a_j\le h$ 时，各因子 $N+2j-i-1\ge N-i+1$。该列的几何平均至少为 $D_{N,a_j}\ge D_{N,h}\ge\max(N-h+1,N/e)$。于是对 $v\in\mathcal L^S_{h,q}$，
$$
 v\in\operatorname{ran}G_q^S(N),\qquad
 \langle v,G_q^S(N)^\dagger v\rangle
 \le q!\left(\frac{2}{D_{N,h}}\right)^q\|v\|^2 . \tag{7}
$$
这对整块的直和成立，未对低秩纯幂分解逐项求和。若仅需 [v12 秩引理](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v12/rank.md) 的常数，可把 $D_{N,h}$ 换成 $N-h+1$。同理全矩阵在 $\ell(\lambda)\le m\le n$ 时有 $g_\lambda(n)\ge D_{n,m}^q/q!$。

**统计量的统一性。** 令 $P$ 为 $M_p$ 上的全纯多项式，每阶都在相应的 $\mathcal L^F_{m,q}$ 中，$P$ 在实对称矩阵上取实值。设 $f=P|_{S_p}$，记 $f_q(\Sigma)=\nabla^q f(\Sigma)/q!$，范数采用对称矩阵空间的 Frobenius 坐标。给定 $N$ 列独立 $N_p(0,\Sigma)$ 实样本，有同一个仅由样本散布矩阵决定的统计量 $\widehat f$，对**所有** $\Sigma\succ0$ 满足
$$
 \boxed{\displaystyle
 \mathbb E_\Sigma\widehat f=f(\Sigma),\qquad
 \operatorname{Var}_\Sigma\widehat f
 \le\sum_{q\ge1} q!
  \left(\frac{2\|\Sigma\|_{\rm op}^2}{D_{N,h}}\right)^q
                   \|f_q(\Sigma)\|_{\rm HS}^2 .} \tag{8}
$$
可向量化并对各分量求和。若先作 $P(H+AXB)$ 再取对称限制，在 (8) 中直接使用合成后函数的 $f_q$，也可以用 $\|A\|_{\rm op}^q\|B\|_{\rm op}^q\|P_q(H+A\Sigma B)\|_{\rm HS}$ 作上界。

白化后的似然比在协方差 $I+X$ 处的第 $q$ 阶齐次系数映射记作 $U_q$。实高斯积分给
$$
 \langle\Lambda_X,\Lambda_Y\rangle_{L^2(I)}
 =\det(I-YX)^{-N/2},\quad
 U_q^*U_q=G_q^S(N),\quad U_q^*U_j=0\quad(q\ne j).
$$
只在 $\|X\|,\|Y\|<1$ 用实变量积分。比较两变量的次数即得后两式。由第 3 节，$X\mapsto f(\Sigma+\Sigma^{1/2}X\Sigma^{1/2})$ 的第 $q$ 阶系数 $v_q$ 位于 $\mathcal L^S_{h,q}$，且 $\|v_q\|\le\|\Sigma\|_{\rm op}^q\|f_q(\Sigma)\|$。按每个基点暂取规则 $f(\Sigma)+\sum_{q\ge1}U_qG_q^S(N)^\dagger v_q$，作用在用这个基点白化的数据上。式 (7) 和各阶正交给出 (8)。和邻近真实协方差的似然比取内积可还原所有 Taylor 系数，两侧都是协方差的多项式，因此无偏性延伸至整个正定锥。

每个 $U_q$ 都是散布矩阵的多项式，白化后仍然如此。任两基点的规则之差乘以单位协方差下的散布矩阵律是有限符号测度。因为它在所有正定协方差下的期望为零，相对于单位分布的指数倾斜保证其 Laplace 变换在零邻域恒为零。唯一性给出两个规则几乎处处相同，所有正定协方差下的样本律彼此等价。故固定使用单位基点的规则，即对每个真值都可引用 (8)，无需 $N\ge p$。这说明 [v12 第 1 节](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v12/rank.md) 中的反演可以按系数张量所属子空间直接应用。**不需要假设所有生成矩阵的线性组合仍为低秩**，需要的是 (4) 中逐阶纯幂的张成条件。

**宽度上界。** 若 $q\ge1$，$w\ge1$，则式 (2)–(3) 直接给
$$
 \left\|G_q^F(n)|_{\mathcal W^F_{w,q}}\right\|
 \le\frac{(n+w-1)^q}{q!},\qquad
 \left\|G_q^S(N)|_{\mathcal W^S_{w,q}}\right\|
 \le\frac{(N/2+w-1)^q}{q!}. \tag{9}
$$
若越过非零行数界，特征值已经为零，不能把含负因子的乘积逐因子取上界。对任意在该基点平方可积的实统计量 $F$，设 $H_q=U_q^*(F-\mathbb EF)$ 为其白化均值的第 $q$ 阶系数，$\Pi_{w,q}$ 为对称宽度不超过 $w$ 的正交投影。于是
$$
 \sum_{q\ge1}\frac{q!}{(N/2+w-1)^q}
       \|\Pi_{w,q}H_q\|^2
 \le \operatorname{Var} F . \tag{10}
$$
事实上第 $q$ 项至多为 $F-\mathbb EF$ 在 $\operatorname{ran}U_q$ 上的投影范数平方，且这些像空间彼此正交。若均值确实在整个对称锥的开邻域等于某个宽度至多 $w$ 的多项式，白化后仍有此性质，因而 (10) 可删投影。若只有一个低维子模型上的期望等式，则不能直接断言 $H_q$ 本身没有较宽分量。全矩阵核的任意 Hilbert 空间实现亦有对应的 (10)，分母改为 $(n+w-1)^q$，右侧相应使用去掉常数投影后的平方范数。

## 5. 压缩的另一项核对和适用边界

**偶数样本的直接核对。** 由式 (1) 在对称矩阵上的取值相同即有 $G_q^S(2n)=i_q^*G_q^F(n)i_q$。若 $a\in\mathcal L^F_{m,q}$ 且 $m\le n$，则 $b=i_q^*a$ 落在该压缩算子的像空间，并满足
$$
 \langle b,G_q^S(2n)^\dagger b\rangle
 \le \langle a,G_q^F(n)^\dagger a\rangle
 \le q!\,D_{n,m}^{-q}\|a\|^2. \tag{11}
$$
写 $G=G_q^F(n),L=G^{1/2}i_q$，则 $b=L^*(G^\dagger)^{1/2}a$，左侧等于 $(G^\dagger)^{1/2}a$ 在 $\operatorname{ran}L$ 上的投影范数平方。故 (11) 无须假设压缩与求逆可交换。这条途径使用全矩阵延拓的范数，(7) 使用限制后的范数。若 $N$ 为奇数且 $2m\le N$，也可以仅用 $2\lfloor N/2\rfloor$ 个样本，或直接用 (7)。

**只保证特定的矩阵变换。** 例如 $p\ge2$ 时，$R(X)=\operatorname{Tr}(X)I_p/p$ 是 Frobenius 正交投影。全矩阵多项式 $P(X)=\det X$ 的宽度为 1，$P(R(X))=(\operatorname{Tr}X/p)^p$ 的宽度是 $p$。另一方面，$Q(X)=X_{11}^p$ 的行数为 1，$Q(R(X))$ 的行数可达到 $p$，因为其系数是 $(I_p/p)^{\otimes p}$，与行列式配对非零。两个反例在对称空间也成立。故对任意投影、坐标重排或两个不同矩阵子空间间的等距映射，都应另验 (4)、(6)，仅凭算子范数界无法保证。以上只核实核分解、限制和估计环节，不涉及这些映射在具体同差尺主证明中的构造。
