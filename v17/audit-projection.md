# 小投影半径下的逐真值替换

独立证明。只在感兴趣的线性投影空间中截断总次数，再用互异样本乘积无偏反演。与 [v15 矩阵球的第一方向](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v15/matrix-ball.md) 的区别在于本引理无需控制投影前的 Frobenius 半径。代价是固定噪声系数时投影半径只允许达到固定常数。这里没有使用分拆筛选或复设计。

## 1. 结论

设 $Y_1,\ldots,Y_n$ 是独立 $N(0,\Sigma)$，$0\prec\Sigma\preceq 3I_p$。给定已知线性 Frobenius 收缩 $L:\operatorname{Sym}_p\to\mathbb R^K$ 和已知对称矩阵 $C$，欲读取
$$
 x=L(\Sigma-C),\qquad \|x\|_2\le R.
$$
取 $\sigma\ge\max(64,16R)$，$\tau=\sigma/\sqrt n$，$g$ 为独立标准高斯向量。对任意取值于有限维实欧氏空间的有界 Borel 规则 $f$，存在只用原始样本的单一规则 $\widehat f$，同时对所有上述真值和所有目标向量 $v$ 满足
$$
 \boxed{\quad
 \mathbb E_\Sigma\|\widehat f-v\|^2
 \le (1+3e^{-n/4})^2\,\mathbb E\|f(x+\tau g)-v\|^2 .
 \quad}                                                        \tag{1}
$$
不需要 $C$ 正定，不要求 $\Sigma-C$ 在任何小球内，也不限制 $K,p$。$v$ 可依赖投影外的信息。证明只用单样本统计量的均值与协方差，所以更一般地若能观测独立的 $Z_i$、均值均为 $x$ 且 $\operatorname{Cov}Z_i\preceq18 I$，仍然成立。这里估计的是规则的平方风险，不是模拟整组高斯平移数据。

## 2. 有限次多项式

取 $Z_i=L(Y_iY_i^\top-C)$，$\xi_i=Z_i-x$。对任意 $u$，
$$
 \operatorname{Var}\langle u,Z_i\rangle
 =2\|\Sigma^{1/2} L^*u\,\Sigma^{1/2}\|_F^2\le18\|u\|^2 .
$$
令 $m=\lfloor n/2\rfloor$。对次数至多 $m$ 的向量多项式 $P$，记 $P_j(z)=\nabla^j P(z)/j!$，张量范数按有序槽和输出的平方和计算。定义
$$
 \widehat P=\sum_{k=0}^m \binom nk^{-1}
 \sum_{|A|=k}P_k(0)[(Z_i)_{i\in A}].
$$
空子集给常数项。多重线性展开 $Z_i=x+\xi_i$，每个 $j$ 元子集在 $k$ 元子集中出现 $\binom{n-j}{k-j}$ 次，故
$$
 \widehat P=P(x)+\sum_{j=1}^m\binom nj^{-1}
 \sum_{|A|=j}P_j(x)[(\xi_i)_{i\in A}].
$$
不同子集的项因存在只出现一次的独立中心化变量而正交，同一项用协方差张量积控制。于是对 $\lambda=6/\sqrt n$，
$$
 \mathbb E\|\widehat P-v\|^2
 \le\|P(x)-v\|^2+\sum_{j=1}^m\binom nj^{-1}18^j\|P_j(x)\|^2
 \le\sum_{j\ge0} j!\lambda^{2j}\|(P-v)_j(x)\|^2 .                  \tag{2}
$$

## 3. 用真值方差控制截断误差

令 $F(z)=\mathbb E f(z+\tau g)$。高斯卷积整延拓，按归一化 Hermite 系展开，得
$$
 \sum_{k\ge1} k!\tau^{2k}\|F_k(x)\|^2
 \le V^2:=\mathbb E\|f(x+\tau g)-F(x)\|^2.
$$
直接对高斯密度求导，第 $\gamma$ 个多重指标的系数为 $\tau^{|\gamma|}\partial^\gamma F(x)/\sqrt{\gamma!}$，正阶对应中心化输出，Bessel 不等式即足够。

取 $P$ 为 $F$ 在零点的 $m$ 次 Taylor 多项式。为控制 $F-P$ 在 $x$ 的系数，把原点的 $k>m$ 次项展开到 $x$，再用真值处的正阶系数表示 $F_k(0)$。具体有
$$
 (F-P)_j(x)=\sum_{r\ge0:\ j+r>m}\binom{j+r}j F_{j+r}(0)[x^{\otimes r}],\qquad
 F_{j+r}(0)=\sum_{\ell\ge0}\binom{j+r+\ell}\ell F_{j+r+\ell}(x)[(-x)^{\otimes\ell}].
$$
括号表示收缩部分槽位。右端总次数 $a=j+r+\ell$ 严格为正，故即使 $j=0$ 也只需 $V$。各项乘 $\sqrt{j!}\lambda^j$ 后的范数至多
$$
 V\sqrt{\frac{a!}{j!\,r!\,\ell!}}\,
       (6/\sigma)^j \frac{u^{r+\ell}}{\sqrt{r!\ell!}},
 \qquad u=\sqrt n R/\sigma .
$$
将根号中的多项式系数用 $3^a$ 上界，使用 $\mathbf1_{\{j+r>m\}}\le2^{j+r-n/2}$，再用 Cauchy 给出的 $\sum_{k\ge0} t^k/\sqrt{k!}\le\sqrt2 e^{t^2}$。由三角不等式，所有项绝对可和，且
$$
 \begin{aligned}
 \left(\sum_{j\ge0}j!\lambda^{2j}\|(F-P)_j(x)\|^2\right)^{1/2}
 &\le V\,2^{-n/2}
       \sum_j(12\sqrt3/\sigma)^j
       \sum_r\frac{(2\sqrt3 u)^r}{\sqrt{r!}}
       \sum_\ell\frac{(\sqrt3u)^\ell}{\sqrt{\ell!}}\\
 &\le V\,2^{-n/2}\frac{2e^{15u^2}}{1-12\sqrt3/\sigma}
 \le 3Ve^{-n/4}.
 \end{aligned}                                                     \tag{3}
$$
这里 $u^2\le n/256$，$\frac12\log2-15/256>1/4$。以 $\widehat f=\widehat P$，在 (2) 的加权张量直和空间中取三角不等式。因 $\lambda\le\tau$，$F-v$ 在该空间的范数至多 $\sqrt{\mathbb E\|f(x+\tau g)-v\|^2}$，且 $V$ 也受此数控制。代入 (3) 得 (1)。各系数可由对已知 $f$ 的积分得到，与未知基点 $x$ 无关。

## 4. 如何放宽半径

* **任意固定半径。** 取 $\sigma\ge16R$ 即可。若已知 $x$ 靠近某固定 $x_0$，可用 $Z_i-x_0$ 和 $f(x_0+\cdot)$，因此只需覆盖半径而非绝对半径。若独立先导能把半径缩至 $R$，且失败概率至多 $\eta$，在余下样本上条件使用该论证、最后将输出投影到目标所在半径 $R_0$ 的闭球即可，额外风险至多 $4R_0^2\eta$。保留至少 $n/2$ 个样本时可将噪声常数乘 $\sqrt2$。
* **投影维数 $K=O(n)$。** 此时可以完全去掉 $R$，仍保持固定噪声和指数小余项。取一半样本和一个大小至多 $5^K$ 的 $1/2$ 球面网。对每个网向量 $u$，计算 $\langle u,\overline Z\rangle$。前述二次型满足 $\|\Sigma^{1/2}L^*u\Sigma^{1/2}\|_F\le3$。由高斯对角化，对固定 $u$、$t>0$，
$$
 \Pr(|\langle u,\overline Z-x\rangle|>t)\le 2e^{-c n\min(t^2,t)}.
$$
对 $K\le C n$，取依赖 $C$ 的充分大常数 $t$，并集给出 $\|\overline Z-x\|\le2t$ 的失败概率不超过 $e^{-cn}$。用第一条。这个论证也适用于仅有至多 $e^{Cn}$ 个候选中心的固定半径覆盖。取先导二阶矩在投影坐标中的最近中心，逐对比较中心差向量方向的误差，若所有这些方向的误差至多 $t$，所选中心与真值的距离不超过 $R+2t$，这里 $R$ 为覆盖半径。
* **无需限制独立干扰量。** 若若干块共享原始数据，不可直接把各块估计量当成独立输入。可以把已知确定性的大小限制用于整个投影向量，或在独立分样上逐块替换。若用多个已知中心，量化先导取值可保持规则可测。以上未证明 $K\gg n$ 且无覆盖或先导限制时仍可用任意增长半径和固定噪声。

## 5. 固定噪声不能无条件允许任意增长半径

沿用 [v16 行列式符号稿第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/rev-parity.md) 的连续块即可说明，不需要有限码本。取 $k=n+1$，$0<t<1$ 固定，$q$ 个独立物理块的协方差为
$$
 \Sigma_b=\begin{pmatrix}I_k&tO_b\\tO_b^\top&I_k\end{pmatrix},
 \qquad O_b^\top O_b=I_k,\quad \det O_b=h\in\{-1,1\}.
$$
所有块具有同一未知符号。取 $C=I$，$L$ 只读各块右上角，所以 $x=(tO_b)_b$ 且 $\|x\|=t\sqrt{kq}$。目标为标量 $h$。令 $h$ 均匀，给定 $h$ 令各 $O_b$ 独立、在相应分支按 Haar 律抽取。对一个块，$n$ 份样本的特征函数中含有 $O_b$ 的因子为 $\exp(-t\sum_i u_i^\top O_b v_i)$。因 $n<k$，存在固定全部 $u_i$ 的反射，左乘此反射交换两个分支而积分不变。故真实数据对 $h$ 毫无信息，贝叶斯风险为一。

平移实验取各块行列式之和的符号为估计，零点任选符号。固定 $O_b$ 时，各块行列式独立，均值为 $t^kh$，因为各行独立。由 Hadamard 不等式，其二阶矩至多 $(t^2+k\sigma^2/n)^k$。所以对每个真值的平方风险至多
$$
 \frac4q(1+k\sigma^2/(nt^2))^k .
$$
取 $q=\lceil(1+2\sigma^2/t^2)^{2k}\rceil$，这个上界趋零。因而固定噪声系数下，任意半径、维数和目标的无条件版本不成立。此例使用指数维数，尚未给出多项式维数下最优允许半径。
