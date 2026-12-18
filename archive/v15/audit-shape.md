# 分拆筛选的独立复核

2026 年 12 月 17 日。复核 [shape.md](shape.md)（SHA-256 前缀 898F00A999981BE5）、[支撑公式](schur-support.md)（5D9516F0729DC33A）和[行列式核](schur-kernel.md)（4D3C235353F85676）。另查从 $I+t\,\mathrm{sym}\, Z$ 的协方差均值导出列数模型的步骤。本文只核对这些引理，不推断其他估计步骤的成立。

**判断。** 在下述约定下，认可 shape.md 的 (3)、(4) 以及协方差均值模型的列数条件。两处 Littlewood–Richardson 支配方向都正确。列数模型的行数上限可从 $2n$ 收紧至 $n$。从对称块转到全矩阵块时，按正交性计算无需为分拆数付出额外常数。需要明确两点。

- 实高斯风险只在实基点 $X$ 处计算。复矩阵变量用于全纯延拓。统计量有界足以保证该延拓，在单位协方差下平方可积也足够。
- 若真实协方差的系数记作 $t_0$，则 shape.md (2) 中可取 $t=t_0/(1-t_0 A)$，或简写为 $2t_0$。二者并非无条件是同一个数。选择 $t_0$ 时先满足这个换算，再代入形状引理。

## 1. 从实高斯均值到全矩阵列数条件

令 $S=S_p(\mathbb C)$，$E=M_p(\mathbb C)$，$\mathrm{sym}\,Z=(Z+Z^\top)/2$，$i:S\hookrightarrow E$ 为 Frobenius 等距嵌入。实坐标的解析式用双线性配对，范数和正交投影用复 Hilbert 空间内积。群代数中的中心投影为实对称算子，因而在双线性配对的一端换到另一端无需额外共轭。设 $f$ 是 $n$ 列实高斯样本的有限维欧氏空间值统计量。设 $0<t_0\le 1/(40A)$ 且
$$
 C_Z=I+t_0\,\mathrm{sym}\,Z,\qquad
 F(Z)=\mathbb E_{C_Z} f
$$
先在实参数上定义。对实 $X$ 满足 $\|X\|_{\rm op}\le A$，记
$$
 D_X^2=\mathbb E_{C_X}\|f-\mathbb E_{C_X}f\|^2,\qquad
 \tau=\frac{t_0}{1-t_0 A}.
$$
任一固定目标 $b$ 都可用 $\mathbb E_{C_X}\|f-b\|^2$ 替换 $D_X^2$ 作上界。

### 1.1 全纯性与白化

在 $\|Z\|_{\rm op}<10A$ 内，$\|C_Z-I\|_{\rm op}<1/4$，$\|C_Z^{-1}-I\|_{\rm op}<1/3$。用矩阵对数的幂级数定义行列式的负半次幂。对实样本 $Y$，高斯密度关于 $Z$ 解析，模在紧集上由常数乘 $\exp(-\|Y\|_F^2/3)$ 控制。若 $f\in L^2(I)$，则用 Cauchy 不等式可知后一个函数乘 $\|f\|$ 在实样本的 Lebesgue 测度下可积。于是积分定义所需的全纯延拓。这个论证只需逐个固定维数成立，不把支配常数放进风险估计。若 $f$ 仅在单位点平方可积，可将 $D_X$ 理解为适用点的有限标准差，或把无限值处的界看作平凡。

固定 $X$ 并白化数据。令 $B=C_X^{-1/2}$，增量 $H$ 的白化像为 $t_0 B(\mathrm{sym}\,H)B^\top$。记 $U_k$ 为白化后似然比的第 $k$ 阶系数映射，$g(Y)=f(C_X^{1/2}Y)-\mathbb E_{C_X}f$。在实坐标上每个 $k\ge1$ 都有
$$
 F_k(X)=i_k\,T^{\otimes k} U_k^*g,\qquad
 i_k=i^{\otimes k}|_{\mathrm{Sym}^k S},\qquad
 T(H)=t_0 BHB^\top\quad(H\in S). \tag{A}
$$
这里 $B$ 实对称，$T$ 自伴，$\|T\|\le \tau$。由于 $T$ 是同一个矩阵作用在每对底层指标上，$T^{\otimes k}$ 保持每个对称分拆块。等价地，它是总共 $2k$ 个底层指标上的 $t_0^k B^{\otimes 2k}$，与它们的置换交换。任意 Frobenius 收缩不具备这个性质。

令 $P_\rho^S$ 为对称空间内的块投影，$Q_{k,\rho}$ 为样本空间中投影到 $\operatorname{ran}(U_kP_\rho^S)$ 的算子。由 [schur-kernel.md (3)](schur-kernel.md)，$U_k^*U_k$ 在 $\rho$ 块上为
$$
 s_\rho(n)=\frac1{k!}\prod_i ((n-i+1)/2)^{\uparrow\rho_i}
$$
当 $\ell(\rho)>n$ 时为零。所有非零的 $Q_{k,\rho}$ 在不同 $(k,\rho)$ 间两两正交。记 $v_\rho=T^{\otimes k}P_\rho^S U_k^*g$，得
$$
 k!\|v_\rho\|^2
 \le \tau^{2k}\prod_i (n/2)^{\uparrow\rho_i}\ \|Q_{k,\rho}g\|^2,
 \qquad v_\rho=0\ \text{若 }\ell(\rho)>n . \tag{B}
$$

### 1.2 为什么出现 $c_{\xi,\xi}^{\,2\rho}$

把 $E$ 写成 $V\otimes V$，其中 $V=\mathbb C^p$，底层两组指标在对角酉群下都按 $U$ 作用，因为这里是合同 $Z\mapsto UZU^\top$。这一步若误写成 $UZU^*$，相应的张量积分解就会变化。系数张量可用自然表示，也可两侧一致地取对偶。

[Cauchy 分解及紧接的张量积分解，Aragona 定理 1.28](https://arxiv.org/pdf/1007.0882#page=11) 给
$$
 \operatorname{Sym}^k E=\bigoplus_{\xi\vdash k} S_\xi V\otimes S_\xi V,\qquad
 \operatorname{Sym}^k S=\bigoplus_{\rho\vdash k} S_{2\rho}V.
$$
仍只取维数许可的分拆。$i_k$ 和全空间的 $\Pi_\xi$ 都与对角酉群作用交织。所以 $\Pi_\xi i_k P_\rho^S\ne0$ 必须有 $c_{\xi,\xi}^{\,2\rho}>0$。只用必要性，未主张每个正重数都能在对称嵌入中被读到。

[Sam 与 Snowden，§§2.13–2.14](https://public.websites.umich.edu/asnowden/papers/expos-092412.pdf#page=11) 记述诱导乘积、斜表规则及包含性。对一般的 $c_{\alpha,\beta}^{\gamma}>0$ 有
$$
 \alpha\subseteq\gamma,\qquad \beta\subseteq\gamma,\qquad
 \gamma\preceq\alpha+\beta .
$$
这里 $u\preceq v$ 表示等大小分拆的每个前缀和都满足 $\sum_{i\le a}u_i\le\sum_{i\le a}v_i$。最后一式也可从斜表读出。前 $a$ 行只能填数字 $1,\ldots,a$，故 $\gamma$ 的前 $a$ 行比 $\alpha$ 增加至多 $\sum_{i\le a}\beta_i$ 格。应用于上述嵌入得到
$$
 \xi\subseteq 2\rho,\qquad \ell(\xi)\le\ell(\rho)\le n,\qquad
 \rho\preceq\xi . \tag{C}
$$
这里 $2\rho$ 是每行宽度翻倍，行数没有翻倍。与从全矩阵限制回对称空间时 $\ell(\rho)\le2\ell(\xi)$ 的另一方向相容。

### 1.3 不必损失分拆数

记 $R_b(\lambda)=\prod_i(b)^{\uparrow\lambda_i}$。$\log (b)^{\uparrow u}$ 的离散差分为 $\log(b+u)$，递增。于是从 (C) 得 $R_{n/2}(\rho)\le R_{n/2}(\xi)$。固定 $\xi$，只对满足 (C) 的 $\rho$ 求和。$i_k$ 等距，$\Pi_\xi$ 收缩，各 $v_\rho$ 在投影前互相正交。结合 (B) 即得
$$
 \boxed{\quad
 \sqrt{k!}\,\|\Pi_\xi F_k(X)\|
 \le D_X\,\tau^k\, R_{n/2}(\xi)^{1/2}
 \le D_X\,(2t_0)^k R_n(\xi)^{1/2}.
 \quad} \tag{D}
$$
若 $\ell(\xi)>n$ 则左侧为零。这直接给出 shape.md (2) 所需的列数假设。

甚至可以把各块平方一并求和。固定 $\xi$ 时，不同 $\rho$ 的 $\Pi_\xi i_k v_\rho$ 仍然正交，因它们属于对角酉群的不等价等型分量。再按 $\xi$ 求和，$\sum_\xi\|\Pi_\xi i_k v_\rho\|^2=\|v_\rho\|^2$。由 (B) 得
$$
 \sum_{k\ge1}\sum_{\xi\vdash k}
 \frac{k!\,\|\Pi_\xi F_k(X)\|^2}{\tau^{2k}R_{n/2}(\xi)}
 \le \sum_{k,\rho}\|Q_{k,\rho}g\|^2\le D_X^2 . \tag{E}
$$
式 (D) 不需要使用投影后的正交性，(E) 是附加核对。

## 2. 筛选恒等式、混合导数和非交换投影

### 2.1 有限阶恒等式

令 $a(\lambda)$ 是零点处要保留的形状指标，$c_\lambda$ 由 [schur-support.md 式 (1)](schur-support.md) 的交错和给出。若 $R_0,\ldots,R_k$ 是形状 $\theta\vdash k$ 的均匀标准表逐步生长的链，对每个 $h$，
$$
 \Pr(R_h=\lambda)=f^\lambda f^{\theta/\lambda}/f^\theta,\qquad
 c_{R_h}=\sum_{u=0}^h(-1)^{h-u}\binom hu
                   \mathbb E[a(R_u)\mid R_h].
$$
第二式利用给定 $R_h$ 后前段仍均匀。故
$$
 \sum_{h=0}^k\binom kh\mathbb E c_{R_h}
 =\sum_{u=0}^k \binom ku \mathbb E a(R_u)
          \sum_{v=0}^{k-u}(-1)^v\binom{k-u}v
 =a(\theta).
$$
在 $k$ 次项上，对前 $h$ 个行指标施加中心投影，平均所有 $k$ 个同时槽置换的共轭，相当于对行置换中心化。它在 $\theta$ 型上的标量等于归一化迹，即上式的分枝概率。对输入、输出都是同时对称的系数和纯幂可做这一平均。取导数另得 $\binom kh$，因此 shape.md (5) 的系数正确。

这里只需支撑条件，不需要乘积公式的精确大小。由交错和 $|c_\lambda|\le 2^h$。行数筛选时由支撑公式最短腿至少 $m$，列数筛选时最短臂至少 $m$。故非空贡献的每个对角钩至少 $m+1$ 格，从而 $h>m$ 且 Durfee 边长 $r\le h/(m+1)$。支撑公式的有限行列式推导中，$U(-1)T$ 的高位列为单位列，非零子式必须包含所有对应高位行，这一必要条件即已足够。

### 2.2 同一项中三类投影的次序

对展开点 $X$ 的 $j$ 阶系数，令 $a$ 是前 $h$ 个槽中的自由槽数，$l=h-a,\ k=l+j$。将前 $h$ 槽分为 $l$ 个待收缩槽、$a$ 个自由槽，余下 $k-h$ 个亦为自由槽，合计 $j$ 个。形状项的因子正好为
$$
 c_\lambda\binom ha\binom kh .
$$
第一项组合数来自对 $Z^{\otimes h}$ 选自由槽。各选择等价，因为前 $h$ 个槽内的同时置换与 $\Pi_\lambda$ 交换。第二项组合数来自 $F_h(X+H)$ 的 $k-h$ 次项。没有另一个 $\binom ja$，最后只需把 $j$ 个槽作平均对称化。

在整个行张量空间写 $R^\lambda_h,R^\mu_l,R^\nu_j,R^\xi_k$ 为相应槽组的行中心投影，$l,j$ 两组互不相交。操作次序从右向左可写成
$$
 (R^\mu_l R^\nu_j)\, R^\lambda_h\, R^\xi_k F_k(X).
$$
先将 $R^\lambda_h$ 从测试张量转到系数一侧，再把 $R^\mu_l$ 从 $X^{\otimes l}$ 移过来。$R^\nu_j$ 是最终宽度投影的一个分量，与对 $j$ 槽的平均对称化交换，可在收缩前施加。$R^\lambda_h$ 与 $R^\nu_j$ 一般**不交换**，整个论证没有交换这两个算子。重要的是 $R^\xi_k$ 与所有行置换都交换，使得左边相邻的两个子群投影必须在 $\xi$ 型上有非零共同像。

所以 $R^\mu_lR^\lambda_h\ne0$ 要求 $\mu\subseteq\lambda$，给出 (6)。$R^\mu_lR^\nu_jR^\xi_k\ne0$ 要求 $c_{\mu,\nu}^{\xi}>0$，这是对称群分解配合 Frobenius 互反律，亦见 [Fulton，PDF 第 15 页](https://arxiv.org/pdf/math/9908012#page=15)。因此 $\xi\preceq\mu+\nu$，且 $\ell(\mu)\le\ell(\xi)$。原稿中先在**整个**列数筛选结果上作自由槽宽度投影是必要的，因为宽度在平移后不会增加，而单个 $h$ 项没有这项保证。平移保宽度既可由逐槽分枝证明，也可由 [schur-kernel.md 式 (6)](schur-kernel.md) 的秩一方向次数判据证明。

## 3. 范数估计逐项复算

1. 行张量收缩的范数至多为 $\|\Pi_\mu X^{\otimes l}\|$。把 $X^{\otimes l}$ 看作列张量空间到行张量空间的算子，Schur–Weyl 分解上的迹给 $f^\mu s_\mu(X^*X)$，故 shape.md (7) 第一式无 $l!$。将半标准表分成前 $r$ 行和其余部分的前 $r$ 列，忽略不同段之间的不等式。在 $u=1/(2A^2)$，生成函数 $\prod_b(1-u t_b)^{-1}$ 与 $\prod_b(1+ut_b)$ 均不超过 $\exp(2u\sum_b t_b)$，其中 $t_b$ 是 $X^*X$ 的特征值。于是
   $$
    s_\mu(X^*X)\le (2A^2)^l e^{2Bnr/A^2},\qquad
    s_\mu(I_{4n})\le 2^l e^{8nr}.
   $$
   对空分拆照样成立。该分段方法也给 $f^\mu\le(2r)^l$，因为标准表中每个数字选定段以后，段内次序唯一。

2. 列数模型在收缩时的第二次支配与第 1 节的嵌入支配不同。这里 $\nu_1\le m,\ |\nu|=j$，故
   $$
    R_n(\xi)\le R_n(\mu+\nu)
       =R_n(\nu)\prod_i(n+\nu_i)^{\uparrow\mu_i}
       \le(n+m)^j R_{n+m}(\mu).
   $$
   shape.md 仅假设 $\ell(\xi)\le 2n$ 也足够。若 $i\le2n$，有 $n+m+b-1\le4n+b-i$。所以 $R_{n+m}(\mu)\le (4n)_\mu$。用钩内容公式 $(4n)_\mu f^\mu/l!=s_\mu(I_{4n})$，正好消去矩阵系数的阶乘。对行数模型，直接用 $n^l f^\mu/l!\le e^{2nr}$，无需任何行数先验。

3. 组合因子不超过 $2^h 2^h 2^k\le8^k$。由 $k=j+l$，有 $j!/k!\le1/l!$。每一收缩项乘 $\sqrt{j!(L/n)^j}$ 后，上述两个模型的估计分别为
   $$
   \begin{aligned}
    &8^k D t^k L^{j/2}(2A^2)^{l/2}\exp((1+B/A^2)nr),\\
    &8^k D t^k (2L)^{j/2}(4A^2)^{l/2}\exp((4+B/A^2)nr).
   \end{aligned}
   $$
   因 $nr\le nh/(m+1)\le k/\delta$，可统一写作 $D(Ct)^k$。这里 $t$ 是形状引理中的导数参数。每阶只有固定种类的整数指标和分拆，分拆数用合成数 $2^{u-1}$ 上界即可，总计仍可并入 $C^k$。取 $Ct\le1/4$，从 $k\ge m+1$ 起作几何求和，得到 $D e^{-cn}$，可取 $c>0$ 只依赖预设常数。

4. $h=0$ 时，行数模型和原函数相消。列数模型先在总结果上作宽度投影，因此 $j=0$ 保留原值，$j\ge1$ 保留宽度至多 $m$ 的导数部分，$R_n(\nu)\le(n+m)^j$。这里用所有 $j$ 的几何级数给总平方范数 $O(D^2)$。没有把 $\|F(X)\|$ 错误地计入 $D$，也没有声称被删掉的高宽度导数全都很小。

## 4. 收敛和实际使用时的边界

列数筛选的结果总次数至多 $mp$。以 $X$ 为中心的 Taylor 多项式在包含原点的开球局部一致收敛，因为 $\|X\|_{\rm op}\le A$ 而全纯域含半径 $10A$ 的球。原点有限阶导数以及筛选后的有限次多项式均能过极限。

行数筛选保留无限多次数。固定维数时，原点 Schur 投影在整函数的紧集一致收敛拓扑下连续，球面公式中的因子 $\binom{p^2+k-1}{k}^{1/2}$ 仅在此处使用，无需与 $p$ 无关。对各个 $j$ 过极限后，用非负项的 Fatou 不等式即得 (3)，不会把这个因子引入常数。

另有一项小简化。若仅在某个 $X$ 有行数导数界，则固定模型下对 $j\ge1$ 已有
$$
 \sqrt{j!}\|F_j(0)\|
 \le D(\sqrt{2n}\,t)^j
       \sum_{l\ge0}\frac{(\sqrt{2n}\,t\|X\|_F)^l}{\sqrt{l!}} .
$$
这是把中心从 $X$ 移到零，使用 $\sqrt{\binom{j+l}j}\le 2^{(j+l)/2}$。再对原点投影并移到有界集合中的点，取 $2\sqrt L\, t<1$ 即得原点截断在所需加权导数范数下的收敛。这里只主张逐个固定模型下可以取极限。中间的常数可随 $n,p$ 增长，不可用来替代第 3 节的维数一致估计。

## 5. 独立整数检验

[复算脚本](check-shape-lr.py) 由交错式的指数递推对称群特征标，以子群上的特征标内积计算 LR 重数，未将要检查的包含、支配或凸性不等式预先用作筛选。

- $1\le k\le10$ 检查 3,582 对 $(\xi,\rho)$，有 912 对满足 $c_{\xi,\xi}^{2\rho}>0$，最大重数为 8。每一对均满足 (C) 和所需的阶乘乘积方向。
- $0\le k\le11$ 检查 78,144 组 $(\mu,\nu,\xi)$，有 10,736 组满足 $c_{\mu,\nu}^\xi>0$。全部满足包含和支配条件，对每个非零组合另取三组 $n$ 检验 shape.md (8) 的因子不等式，并核对诱导表示的维数总和。全部通过。

以上检查不替代一般证明。尚须在实际应用中分别检查对传入的矩阵是否有 $\|X\|_F^2\le Bn$，以及各个筛选前后的线性映射是否保持所需分拆条件。
