# 按分拆形状作局部逼近

2026 年 12 月 17 日，v14 之后的证明草案。请结合 [支撑公式](schur-support.md) 和 [似然核](schur-kernel.md) 阅读。

## 1. 命题

$E$ 是全部复 $p\times p$ 矩阵，赋 Frobenius 内积。用实坐标作全纯延拓，双线性配对。写 $F_k(X)=D^kF(X)/k!$，范数取对称系数张量的 Hilbert 范数，向量值时在输出上平方求和。$\Pi_\lambda$ 是 $\mathrm{Sym}^k E$ 中 $\lambda\vdash k$ 的 Schur 正交投影，可在所有行指标上用对称群的中心幂等元，列指标由同时对称性自动匹配。

$P$ 在零点的 Taylor 级数上保留 $\ell(\lambda)\le m$ 的所有项（行数筛选），或保留 $\lambda_1\le m$ 的所有项（列数筛选），$m=\lfloor\delta n\rfloor,\ 0<\delta<1/4$ 固定。给定 $A,B,L\ge1$，假设
$$
 \|X\|_{\rm op}\le A,\qquad \|X\|_F^2\le B n.                       \tag{1}
$$
$t>0$ 可以依赖 $A,B,\delta,L$ 取得足够小。$D$ 允许随真值变化。

* 行数模型。$F$ 为整函数，$k\ge1$ 时 $\sqrt{k!}\|F_k(X)\|\le D(t\sqrt n)^k$。
* 列数模型。$F$ 在 $\|Z\|_{\rm op}<10A$ 内全纯。对 $k\ge1$，$\Pi_\xi F_k(X)=0$ 若 $\ell(\xi)>2n$，且
$$
 \sqrt{k!}\|\Pi_\xi F_k(X)\|\le D t^k
 \left[\prod_i(n)^{\uparrow\xi_i}\right]^{1/2}.                     \tag{2}
$$
其中 $(u)^{\uparrow b}=u(u+1)\cdots(u+b-1)$。

**引理。** 行数模型有
$$
 \left(\sum_{j\ge0}j!(L/n)^j\|[(P-I)F]_j(X)\|^2\right)^{1/2}
 \le D e^{-cn}.                                                     \tag{3}
$$
列数模型有
$$
 \|(PF)(X)-F(X)\|\le D e^{-cn},\qquad
 \sum_{j\ge1}j!(L/n)^j\|(PF)_j(X)\|^2\le C D^2.                       \tag{4}
$$
两式在充分大的 $n$ 成立，常数均与边长无关。列数筛选的结果次数至多 $mp$。行数筛选允许任意总次数。

## 2. 有限阶微分恒等式

对 $\lambda\vdash h$ 定义 $c_\lambda$ 如 [支撑公式](schur-support.md)，选择函数为上述分拆筛选。恒有 $c_\varnothing=1,\ |c_\lambda|\le2^h$。非空且非零时 $h>m$，Durfee 正方形边长 $r(\lambda)\le h/(m+1)$。理由是每个对角钩至少占 $m+1$ 个格子。两类筛选互为转置分拆版本。

对多项式 $F$ 有
$$
 (PF)(Z)=\sum_{h\ge0}\sum_{\lambda\vdash h}
 c_\lambda\langle F_h(Z),\Pi_\lambda Z^{\otimes h}\rangle .             \tag{5}
$$
在次数 $k$ 上右侧是行指标置换的中心算子。只看前 $h$ 个槽再对全部槽平均共轭，作用于 $\rho\vdash k$ 的乘子是
$\sum_{\lambda\vdash h} c_\lambda f^\lambda f^{\rho/\lambda}/f^\rho$，另有导数因子 $\binom{k}{h}$。这里 $f$ 为标准表数。沿均匀标准表的形状链作二项反演，所有 $h$ 相加正是原选择函数。

对 (5) 中 $h\ge1$ 的项取 $X$ 处 $j$ 次系数。在 $Z^{\otimes h}$ 中选 $a$ 个自由槽，$0\le a\le\min(j,h)$。记 $l=h-a,\ k=h+j-a=l+j$。这一项使用 $F_k(X)$、$l$ 个 $X$ 因子以及 $j$ 个自由槽，系数为 $c_\lambda\binom ha\binom kh$。先对 $h$ 个槽作 $\Pi_\lambda$，再收缩 $l$ 个，最后对自由槽对称化。关键是收缩时，可将 $X^{\otimes l}$ 换为
$$
 \sum_{\mu\vdash l,\ \mu\subset\lambda}\Pi_\mu X^{\otimes l}.          \tag{6}
$$
这是行指标限制到这 $l$ 个槽的分枝规则。列数模型还可在最终 $j$ 个槽投影到宽度 $\le m$，因为平移只会删格子。应用时应对整个 (5) 先投影，逐项作估计，不要求单项已具有该宽度。

## 3. 张量收缩

每项收缩的算子范数由 $\|\Pi_\mu X^{\otimes l}\|$ 控制。若 $r=r(\lambda)$，则 $r(\mu)\le r$。设 $T=X^*X$，有
$$
 \|\Pi_\mu X^{\otimes l}\|^2=f^\mu s_\mu(T),\qquad
 s_\mu(T)\le C_A^l\exp(C_A B n r).                                 \tag{7}
$$
第一式由行指标置换取迹得到。第二式用半标准表定义，把图分成头 $r$ 行和剩余至多 $r$ 列，放宽不同段间条件。每行用完全齐次函数 $h_b$，每列用初等对称函数 $e_b$。在半径 $u=1/(2A^2)$ 代入生成函数，二者都至多 $u^{-b}e^{2u\,\operatorname{tr}T}$。同样有 $s_\mu(I_N)\le 2^l e^{2Nr}$。空分拆取一。

列数模型下，若 $F_k(X)$ 中一项来自 $\xi\vdash k$，末端 $j$ 个槽投影到 $\nu$ 且 $\nu_1\le m$，非零贡献要求 Littlewood–Richardson 系数 $c_{\mu\nu}^\xi>0$。事实上 $\Pi_\lambda$ 在前 $h$ 个行指标上只作置换线性组合，与全体 $k$ 槽的中心投影交换，随后可先在 $l$ 和 $j$ 槽上分别投影。对称化也不改变这里的行类型。因此 $\xi$ 被 $\mu+\nu$ 支配，$\ell(\mu)\le\ell(\xi)\le2n$。由 $\log(n)^{\uparrow b}$ 对非负整数 $b$ 离散凸，
$$
 \prod_i(n)^{\uparrow\xi_i}\le\prod_i(n)^{\uparrow(\mu_i+\nu_i)}
 \le (n+m)^j\prod_i(n+m)^{\uparrow\mu_i}
 \le (n+m)^j(4n)_\mu.                                               \tag{8}
$$
$(N)_\mu=\prod_{(i,b)\in\mu}(N+b-i)$。用钩内容公式 $(4n)_\mu f^\mu/l!=s_\mu(I_{4n})$。

行数模型不要求 $\ell(\mu)\le2n$。直接将标准表按上述 $2r$ 个行列段分配可知 $f^\mu\le(2r)^l$，因为每个段内填法唯一。因此
$$
 n^l f^\mu/l!\le (2nr)^l/l!\le e^{2nr}.                          \tag{9}
$$
两种情况下乘上 (7) 并利用 $nr\le nh/(m+1)\le k/\delta$，指数代价都可以并入 $C_{A,B,\delta}^k$。这是小半径条件的用途。

## 4. 估计与收敛

先把 $F$ 在 $X$ 处截成有限 Taylor 多项式并逐个次数 $k$ 计算。对 $h>0$ 的每个非零项，把系数范数乘 $\sqrt{j!(L/n)^j}$。由 (6)–(9) 和 $j!/k!\le1/l!$，行数模型的界为
$$
 8^k D t^k L^{j/2}\left[n^l f^\mu s_\mu(T)/l!\right]^{1/2}\le D(C t)^k .
$$
列数模型的界为
$$
 8^k D t^k (2L)^{j/2}\left[s_\mu(I_{4n})s_\mu(T)\right]^{1/2}\le D(C t)^k .
$$
每个大小至多 $k$ 的分拆及所有整数指标的组合总数仍至多 $C_0^k$。取 $t$ 充分小，以三角不等式对 $k\ge h>m$ 求和，余量至多 $De^{-cn}$。行数模型中 $h=0$ 就是原函数。列数模型中 $h=0$ 保留 $j$ 次系数的宽度 $\le m$ 部分，$j\ge1$ 时由 (2) 及 $\prod_i(n)^{\uparrow\nu_i}\le(n+m)^j$ 直接对这些项求和。$j=0$ 不改动原常数。于是得到 (3)、(4)。

列数模型在 $X$ 处展开的截断多项式一致收敛于零点邻域，故列数投影（只涉及零点有限阶导数）收敛到所需结果。行数模型先取 $F$ 在 $X$ 处的有限 Taylor 多项式，行数投影后的极限确为在零点作行数筛选的整函数。固定维数，整函数在任意紧球上收敛则其原点同次张量范数在任意固定几何权下可求和收敛。由单位复球面积分公式，同次张量范数相较该齐次式的球面上界至多多出 $\binom{p^2+k-1}k^{1/2}$，这是固定维数下的多项式因子。正交投影不放大张量范数。故对固定 $j$ 可过极限，再用上面的可求和界。若实际统计量需要以零点 Taylor 多项式实现，在零点也有行数模型的导数界且 $t$ 足够小时，平移后的加权导数收敛还可直接由 $\binom{k}j\le 2^k$ 及剩余阶乘求和得到，固定维数下在有界 $X$ 上一致。
