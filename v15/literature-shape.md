# 分拆筛选和小半径比较的查新与风险常数补充

2026 年 12 月 17 日。核对 [shape.md](shape.md)（SHA-256 前缀 898F00A999981BE5）、[matrix-ball.md](matrix-ball.md)（074BFC6377E1385E）及相应文献。证明核查另见 [audit-shape.md](audit-shape.md)。下文第 1 节为独立推导，尚待复核。

**结论。** 建议突出“按行数或宽度筛选后，在任意许可中心同时控制均值和加权导数，进而双向转移平方风险”。行数限制、行列式微分方程、按分拆截断的核、微分算子的特征值和 Kummer 变换都有明确的文献基础。未找到直接给出上述局部估计或整个小半径比较的现成定理。

## 1. 一个可直接检查的加强，两个方向都没有加性余项

在 [matrix-ball.md](matrix-ball.md) 的条件下，保持原来的参数、目标和样本。依次把平移噪声 $\sigma$ 取足够大，或在反向把信号系数 $\alpha$ 取足够小，两个替换分别可达到
$$
 \boxed{\displaystyle
 \mathbb E\|Q_f-v\|^2\le(1+Ce^{-cn})\,\mathbb E\|f-v\|^2 .} \tag{A}
$$
左右期望各自取替换后的实验和原实验。规则允许无限级数，未主张有限阶截断也能达到此式。两个方向的信号与噪声比例仍不同，不能由此断言相同噪声下的风险比趋一。只需已有的分拆逼近和多项式反演。

### 1.1 正向的无限和是一个可测规则

按原稿正向构造，以 $P F=\sum_{k\ge0}H_k$ 记原点处投影后的分次齐次多项式之和。对每个 $H_k(M-C_0)$ 单独作同一单位协方差基点的全锥无偏估计，记作 $T_k$。行数上限 $m=\lfloor n/32\rfloor$ 对每项成立。令 $s=\lfloor N/2\rfloor$，$L=200$。原稿的方差估计和零阶均值合并给出
$$
 \|T_k\|_{L^2(C_0+X)}
 \le\sum_{j+l=k}\sqrt{j!(L/n)^j}\,\|(H_k)_j(X)\|
 \le \|f\|_\infty\sum_{j+l=k}
  \left(\frac{\sqrt{2L}}{\sigma}\right)^j
  \frac{(\sqrt{2n}\|X\|_F/\sigma)^l}{\sqrt{l!}} .
$$
这里 $\|(H_k)_j(X)\|\le\binom kj \|F_k(0)\|\|X\|_F^l$，正交投影的算子范数至多一，$9/(s-m+1)\le96/n$。取 $\sigma>\sqrt{2L}$，右边对 $k$ 的和有限。此项只证明逐模型可和，和的数值不需要独立于维数。

定义 $Q_f=\sum_kT_k$，在不绝对收敛的数据上取零。这是同一个 Borel 规则。对每个许可真值，$\sum_k\mathbb E\|T_k\|<\infty$ 给出几乎处处绝对收敛，且部分和在 $L^2$ 中收敛。单位基点的多项式反演对系数线性，故部分和对应总次数截断的同一线性反演。也可由散布矩阵的完全性核对这一点。已知基点或有界规则若可测地依赖预备数据，每个有限项和级数收敛集也可测。因而可将原稿 (3) 的方差界直接传至 $Q_f$，不再有最后一次截断造成的加性项。

### 1.2 两个方向的方差可留出固定余量

在任一方向固定真值，记 $\mu=\mathbb E f$，$D^2=\operatorname{Var} f$。所有引理仅对正阶导数使用 $D$，所以可用标准差。常数在投影下原样保留。由 [shape.md (3)–(4)](shape.md) 有
$$
 \|\mathbb E Q_f-\mu\|\le e^{-c_0n}D .
$$
正向的加权正阶导数范数在原函数上至多 $\sqrt L\,D/\sigma$，误差至多 $e^{-c_0n}D$。所以
$$
 \operatorname{Var}Q_f
 \le (96/L)\big(\sqrt L/\sigma+e^{-c_0n}\big)^2D^2\le D^2/2
$$
对充分大 $\sigma,n$ 成立。反向先在形状引理取 $L_0=\max(1,\sigma^2)$，使 (4) 的右边为 $C_0'D^2$，取 $C_0'\ge1$。还需将系数 $\alpha$ 再缩小固定倍数。具体地，先用 $\alpha_0$ 使列数导数条件和 (4) 在 $\|X\|_{\rm op}\le A,\ \|X\|_F^2\le Bn$ 上成立。取 $0<\theta\le1$，以 $X'=\theta X$ 为真值代入该结论，实际系数为 $\alpha=\alpha_0\theta$。将所得多项式与 $\theta U$ 复合后，第 $j$ 阶系数范数至多再乘 $\theta^j$。因此反向规则方差至多 $\theta^2 C_0'D^2$，选 $\theta^2 C_0'\le1/2$ 即可。此处 $D$ 始终是实际信号 $\alpha X=\alpha_0 X'$ 下的标准差。没有假定形状引理的常数随 $L$ 增长仍有界。

令 $b=\|\mu-v\|,\ \epsilon=e^{-c_0n}$。两个方向均有
$$
 \mathbb E\|Q_f-v\|^2\le\tfrac12D^2+(b+\epsilon D)^2
 \le(1+4\epsilon^2)b^2+(\tfrac34+\epsilon^2)D^2 .
$$
当 $\epsilon\le1/2$ 即得 (A)。同一个规则对所有目标同时可用。未证明比例常数可以精确取 1，若要对任意 $v$ 直接取 1，展开关于 $v$ 的一次项将强迫均值完全相等。

## 2. 有限阶微分恒等式有直接先例

[Okounkov 与 Olshanski，式 (6.6)](https://arxiv.org/pdf/q-alg/9605042#page=24) 定义高阶 Capelli 微分算子 $\Delta_\lambda$。[定理 6.7](https://arxiv.org/pdf/q-alg/9605042#page=27) 给出其在矩阵多项式的 $\rho$ 块上的特征值 $s_\lambda^*(\rho)$。[定理 8.1 式 (8.3)](https://arxiv.org/pdf/q-alg/9605042#page=30) 再把该值写成标准斜表数之比。令 $h=|\lambda|, k=|\rho|\ge h$，则
$$
 \langle F_h(Z),\Pi_\lambda Z^{\otimes h}\rangle
  =\frac{f^\lambda}{h!}\Delta_\lambda F(Z),\qquad
 \frac{f^\lambda}{h!}s_\lambda^*(\rho)
  =\binom kh\frac{f^\lambda f^{\rho/\lambda}}{f^\rho}. \tag{B}
$$
第一式直接对照定义。原文的不可约特征标总和带 $1/h!$。换成行指标的中心投影多乘 $f^\lambda$，改为 $F_h=D^hF/h!$ 再除以 $h!$。若 $k<h$，微分项为零。这就是 [shape.md §2](shape.md) 需要的逐块乘子。将其按筛选函数的二项反演系数求和，立即得到该稿 (5)。因此单个算子、特征值和分枝比均应引作现成结果。原稿的短证明仍值得保留。

**行列式微分方程。** 对全矩阵，保留行数不超过 $m$ 的块，等价于令所有 $(m+1)$ 阶子式微分算子 $\det(\partial_{I,J})$ 同时为零。证明很短。Fischer 内积下，子式微分是乘以该子式的伴随。所有这些子式生成的理想正是行数超过 $m$ 的块的直和。它们在秩不超过 $m$ 的矩阵上消失，而每个行数超过 $m$ 的最高权生成元都含一个大小超过 $m$ 的子式，由 Laplace 展开即属该理想。参见 [Upmeier，定理 3.1 和式 (3.5)](https://arxiv.org/pdf/2205.12556#page=11) 的更一般分层零点理想分解，及 [Arazy 与 Upmeier，式 (1.17)–(1.21)](https://www.esi.ac.at/preprints/esi762.pdf#page=5) 的离散参数核。对整函数按齐次项即可。这个方程刻画筛选后的空间，尚未给出筛选前后在移动基点的误差。

**宽度方向的方程不同。** 对所有秩一 $D$，要求 $\partial_D^{m+1}F=0$，恰好描述宽度至多 $m$ 的块。用最高权子式乘积和酉不变性可证，见 [schur-kernel.md §3](schur-kernel.md)。这是秩一方向上的次数约束。将矩阵本身转置不会交换两类筛选。按原始样本总次数截断也不会选择出同一批多项式。

## 3. 截断核、Toeplitz 行列式与 Kummer 变换

[Borodin 与 Okounkov，§3 的 Gessel 恒等式 (3.1)](https://arxiv.org/pdf/math/9907165#page=5) 已给出限制第一行长度的 Schur 函数乘积和。[定理 1 式 (2.3)](https://arxiv.org/pdf/math/9907165#page=3) 将归一化结果写作 Fredholm 行列式。取矩阵 $M=ZW^*$，按原文的时间变量约定令
$$
 t_j^+=\operatorname{Tr}(M^j)/j,\qquad t_j^-=\mathbf1_{j=1}.
$$
则 $s_\lambda(t^+)=s_\lambda(M)$，$s_\lambda(t^-)=f^\lambda/|\lambda|!$。由此，宽度筛选的 Fock 核与其乘 $e^{-\operatorname{Tr}M}$ 的版本，恰好分别是该文的 Toeplitz 行列式及归一化后的 Fredholm 行列式。对两个变量同时应用 $t_j\mapsto(-1)^{j-1}t_j$，Schur 下标转置，得到行数筛选。这里可先用形式幂级数，避免对任意 $M$ 主张原文的解析条件。

[Forrester，命题 3.2 的证明及式 (3.11)](https://arxiv.org/pdf/1101.2261#page=10) 给出矩阵参数的 Kummer 变换。在 Jack 参数 1 下按 [schur-support.md §4](schur-support.md) 取逐次退化极限，得到
$$
 c_\lambda=(-1)^{|\lambda|}\lim_{z\to0}\frac{(z)_\lambda}{(m+z)_\lambda}.
$$
逐个对角钩计零点，分子每钩一处，分母在该钩腿长至少 $m$ 时有一处。由此即可读出最短腿、最短臂的支撑规则。该文未逐字陈述这一退化筛选，但从变换到支撑很短。不宜声称此前没有相关截断恒等式。

**与局部估计的距离。** 上述行列式描述作用在指数核上的结果，(B) 描述单个齐次块。shape.md 还要在任意许可中心 $X$，对一般 Hilbert 空间值函数控制所有自由槽及收缩槽。具体是用非零支撑迫使 $nr(\lambda)\le k/\delta$，再以 $\|X\|_{\rm op}$ 和 $\operatorname{Tr}X^*X$ 分别控制单个特征值与总和。列数证明还需将剩余自由槽的宽度控制同收缩槽的 Schur 范数结合。单独的核恒等式、正交投影在原点不增范数、或一项随机分拆的尾概率均未直接给出 (3)–(4)。

## 4. 统计实验先例与适用范围

| 原文出处 | 已经涵盖的内容与剩余差别 |
|---|---|
| [Bandeira、Banks、Kunisky、Moore 与 Wein，命题 65](https://proceedings.mlr.press/v134/bandeira21a/bandeira21a.pdf#page=61) | 一般尖峰 Wishart 的低次似然投影，行列式生成函数，半定信号的高斯矩表示。检测量按总次数截断。本文按分拆筛选，正向甚至保留无穷多总次数，并要求同一规则在所有真实参数处控制风险。 |
| [Butucea、Meister 与 Rohde，定理 1–2](https://arxiv.org/pdf/2410.05751#page=11) | 有谱界和低维线性逼近假设的 Le Cam 渐近等价，原文式 (24) 要求 $K^{10}\log N/N\to0$。把 $n$ 份样本堆为 $N=np$ 维向量，在全对称算子单位球与半径 $\sqrt n$ 的 Frobenius 球交集中，已有 $p(p+1)/2$ 条正交单位方向的小常数倍。统一逼近至少需要相同数量级的方向。在 $p\gg n$ 时此条件失效。 |
| [Bresler 与 Harbuzova，定理 1.2–1.3](https://arxiv.org/pdf/2503.02802#page=10) | 稀疏秩一尖峰协方差与 Wigner 问题的平均情形计算归约。低秩尖峰可落在这里的半径内，研究目标和变换后的信号尺度有差异。本文不保证多项式时间。 |
| [Hansen、Ploberger 与 Tong，定理 1](https://arxiv.org/pdf/2609.27200#page=8) | 在 $p/n$ 有有限正极限的稠密协方差检验中，用特定 GOE 方向混合得到局部似然和功效上界。Frobenius 半径和白化都出现，但检验一份混合与逐点替换任意有界规则的量词不同。 |

前一轮的 [v14 查新 §2–3](literature.md) 已讨论核与通道间的信息次序。此处的两个方向均有固定比例的信号或噪声调整，(A) 也不意味着可以用 Markov 核精确生成另一个实验。对小半径中任意满秩弱信号，仍应保留 $\|X\|_F^2\le Bn$。当 $p/n$ 发散时，全算子球不满足此条件。

本轮查询公开网页和 arXiv 全文，重点追查 higher Capelli operators、shifted Schur、determinantal ideals、Kepler varieties、Fock kernels、Schur measure、Kummer transformation、Hermite likelihood、Frobenius alternatives、Wishart 与 Gaussian shift。对相关候选核到原文公式。未覆盖全部付费数据库或非公开手稿，不能据此确认首次发表。
