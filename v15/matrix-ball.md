# 协方差与平移的双向比较，利用信号的 Frobenius 半径

2026 年 12 月 17 日，v14 后草稿。证明依赖 [分拆逼近](shape.md)、[组合恒等式](schur-support.md)、[实与复核分解](schur-kernel.md)。这里的 $p$ 不需要小于样本数。

## 1. 两个替换引理

取已知对称基点 $C_0$，实对称位移 $X$，固定 $A,B\ge1$，满足
$$
 \|X\|_{\rm op}\le A,\qquad \|X\|_F^2\le B n .
$$
$v$ 是有限维实欧氏空间中的目标，可依赖其他未知参数。以下对有界 Borel 规则 $f$ 使用平方误差。给定足够大的 $n$ 和任意这样的模型，两个方向均可用一个不依赖真值的统计量达到下列界。常数只依赖 $A,B$ 和其余固定的范数上界。

**从样本估计平移规则。** 有 $N$ 份独立 $N(0,C_0+X)$ 样本，$n/4\le N\le n$，真实协方差正定且范数至多 3。令 $U$ 是一个已知的实线性 Frobenius 收缩，值域为有限维欧氏空间，$Y=U(X)+\sigma g/\sqrt n$，$g$ 为该空间的标准高斯。若 $\sigma$ 是足够大的固定常数，存在样本规则 $\widehat f$，使
$$
 E\|\widehat f-v\|^2\le C E\|f(Y)-v\|^2
                   + e^{-cn}(\|f\|_\infty+\|v\|)^2 .                 \tag{1}
$$

**由平移观测估计样本规则。** $X=U(x)$，其中 $U$ 是已知的线性收缩，从欧氏空间到实对称矩阵的 Frobenius 空间。给定 $x+\sigma g/\sqrt n$，$\sigma>0$ 固定。若 $\alpha>0$ 是足够小的常数，$Z$ 表示 $n$ 份协方差 $I+\alpha X$ 的独立中心高斯样本，则存在平移规则 $\widetilde f$，使
$$
 E\|\widetilde f-v\|^2\le C E\|f(Z)-v\|^2.                          \tag{2}
$$
此处 $U$ 在两条引理中方向相反。两个结论是平方损失的规则替换，不声称可按总变差模拟另一个样本分布。

## 2. 证明 (1)

在全矩阵空间上令 $F(W)=E f(U(\operatorname{sym} W)+\sigma g/\sqrt n)$，$\operatorname{sym} W=(W+W^\top)/2$。平移密度给出全纯延拓。由实 Hermite 正交或平移似然核，
$$
 \sum_{k\ge1} k!(\sigma^2/n)^k\|F_k(X)\|^2\le E\|f(Y)-v\|^2=:D^2 .
$$
取 $\delta=1/32$，$m=\lfloor\delta n\rfloor$。以 $P$ 表示对全矩阵按行数 $\le m$ 筛选。令 $L$ 为足够大的绝对常数，例如 200。取 $1/\sigma$ 充分小，应用 [分拆逼近](shape.md) 式 (3)。得到 $PF$ 在 $X$ 处的均值与 $F(X)$ 相差至多 $D e^{-cn}$，且
$$
 \sum_{j\ge1}j!(L/n)^j\|(PF)_j(X)\|^2\le C D^2.                       \tag{3}
$$

先将 $PF$ 在原点按总次数截为多项式 $P_0$。对 $M\mapsto P_0(M-C_0)$ 作全锥无偏估计。按 [核分解](schur-kernel.md) 的压缩不等式，在真值处白化会将 $j$ 次系数的范数放大至多 $3^j$，行数限制在全矩阵上不变。取 $s=\lfloor N/2\rfloor$，则方差至多
$$
 \sum_{j\ge1} j!\left(\frac9{s-m+1}\right)^j\|(P_0)_j(X)\|^2 .
$$
有 $9/(s-m+1)\le 96/n$。这里在整个对称正定锥上构造，保证同一个多项式统计量同时适用于所有真值。行数限制最后才对称化，不能先把未知矩阵投影回信号子空间。由原点的平移 Hermite 界，固定 $p,n$ 时总次数截断在有界 $X$ 上的偏差和 (3) 的加权导数范数一致收敛。具体地，$k=j+l$ 次原点系数对第 $j$ 项开根的贡献至多
$$
 \|f\|_\infty(\sqrt{2L}/\sigma)^j
 (\sqrt{2n}\|X\|_F/\sigma)^l/\sqrt{l!}.
$$
所以可取统一有限截断使误差小于 $e^{-n}\|f\|_\infty$。方差与均值合并即 (1)。平移基点 $C_0$ 可以来自独立预备样本，所需截断次数无需依赖该基点。

## 3. 证明 (2)

令 $F(W)$ 为规则 $f$ 在协方差 $I+\alpha\operatorname{sym} W$ 处的期望。取 $10A\alpha<1/4$，则在 [分拆逼近](shape.md) 所用的算子球内可用实样本的复高斯密度积分，密度绝对值在紧子集上有可积控制。置 $D^2=E\|f(Z)-v\|^2$。需要核实该稿式 (2) 中的全矩阵导数界。

在 $X$ 处按 $V=I+\alpha X$ 白化。实对称锥的 $k$ 阶似然系数在分拆 $\rho\vdash k$ 上的 Gram 特征值是
$$
 \frac1{k!}\prod_{i=1}^{\ell(\rho)}
       \left(\frac{n-i+1}{2}\right)^{\uparrow\rho_i}
 \quad(\ell(\rho)\le n)
$$
并在其余块上为零。参见 [核分解](schur-kernel.md)。因此对称导数各块的 Hilbert 范数至多该数开方乘 $D(2\alpha)^k$，因为白化合同保持块，$\|V^{-1}\|\le2$。将每个块等距嵌入全矩阵，即把自变量先对称化。该嵌入与同时作用于行、列的酉群相容。对称块的最高权为 $2\rho$，全矩阵 $\xi$ 块限制到对角群后是两个 $\xi$ 表示的张量积。若二者重叠，Littlewood–Richardson 规则给
$$
 \xi\subseteq 2\rho,\qquad 2\rho\preceq_{\rm dom}2\xi.
$$
所以 $\ell(\xi)\le n$，且由离散凸性，
$\prod_i(n)^{\uparrow\rho_i}\le\prod_i(n)^{\uparrow\xi_i}$。对 $\rho$ 求和至多产生 $2^k$ 因子。于是 [分拆逼近](shape.md) 式 (2) 对 $t=4\alpha$ 成立。这里不假设对称化与 Schur 投影可交换。

取列数 $\le m$ 的投影，按该稿式 (4) 取 $L\ge\sigma^2$，相应把 $\alpha$ 取得足够小。得到的全矩阵多项式 $P F$ 在 $X$ 处与 $F$ 之差至多 $D e^{-cn}$，其加权正阶系数平方和为 $O(D^2)$。此时才将多项式与 $U$ 复合。复合后宽度可以改变，但每阶范数不增加。对 $Y=x+\sigma g/\sqrt n$，取
$$
 \widetilde f(Y)=\operatorname{Re} E_{g'}[(P F)(U(Y+i\sigma g'/\sqrt n))],
$$
$g'$ 为独立标准高斯。这里的规则无偏于 $(P F)(X)$。用实 Hermite 正交逐项计算，其方差为各正阶复合系数的平方范数乘 $j!(\sigma^2/n)^j$ 后求和。这也可由对指数生成函数消去 $g'$ 得到。故得 (2)。没有将 Jensen 施于复噪声后再少算一个 $2^j$。

## 4. 直接适用范围

若 $X$ 布满 $p\times p$ 对称算子球，(1) 的半径并不自动成立。例子是 $X=I_p$ 且 $p/n\to\infty$。但若只允许秩 $O(n)$，或有许多微弱的奇异值而平方和仍为 $O(n)$，则上述比较不要求协方差方向维数是 $O(n^2)$，也不要求这些方向联合具有小秩。例如 $p\gg n$ 且全对称矩阵算子单位球与半径 $\sqrt n$ 的 Frobenius 球相交时，可以有 $p(p+1)/2$ 个自由方向。

两条引理各自只用所列半径条件，不要求目标对参数线性。式 (1) 的指数余项不支持任意小风险下的无损比较。对 Toeplitz 线性目标，可以用 [v14 小样本下界](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 吸收该项。
