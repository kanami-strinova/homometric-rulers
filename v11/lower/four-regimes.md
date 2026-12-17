# 四段极小极大风险与整段对数损失

2026 年 12 月 17 日。独立推导，沿用 [完整对数稿](../full-log.md) 的记号，使用 [对所有实系数的频率引理](../all-coefficients.md)。文中未作首创性判断或形式化证明。

## 1. 结论

设 $q$ 为充分大的整数，$K=\lceil q^{5/2}\rceil$、$L=\log(2K)$。存在 $\log d\asymp q$ 的完整重数表，至少由两把非镜像的同差尺实现，且**每个实现** $S$ 对所有样本数 $n\ge1$、半径 $0<r\le1$ 和 $|a|\le1/2$ 同时满足
$$
 \boxed{\displaystyle
 \frac{\mathcal M_S}{d}\asymp
 \min\left\{r^2,\ r\sqrt{L/n}+r^2/q,\ K/n\right\}.}           \tag{1}
$$
$\mathcal M_S$ 是 [v10](../../v10/main.tex) 的全矩阵平方 Frobenius 风险，允许任意估计器。常数绝对。写 $u=nr^2$，则
$$
 \frac{\mathcal M_S}{dr^2}\asymp
 \begin{cases}
 1,&u\le L,\\
 \sqrt{L/u},&L\le u\le q^2 L,\\
 1/q,&q^2 L\le u\le Kq,\\
 K/u,&u\ge Kq.
 \end{cases}                                                 \tag{2}
$$
因为 $q^2L=o(K)$，以上各区间都有明确的渐近意义。在 $q^2L\le u\le K$ 整段上，v7 的 $G\asymp dr^2$，所以 $G/\mathcal M_S\asymp q\asymp\log(1+d/u)$。同一重数表内的真实风险比则始终有绝对常数上界。


**所用频率引理。** 置 $W=\lceil e^{12q}\rceil$。由上引频率引理可取互异整数 $b_j\in[1,W]$，使得对任意实向量 $z$，以 $I$ 表示绝对值最大的 $q$ 个坐标时，都有
$$
 \sum_{j\in I}|z_j|+\sqrt q\,\|z_{I^c}\|_2
 \ \lesssim\ \left\|\sum_{j=1}^K z_j e^{i b_j v}\right\|_\infty .   \tag{3}
$$

按主文给出的上述频率引理固定一组这样的互异整数 $b_j\in[1,W]$。以下仅需 (3) 对复指数上确界成立。

## 2. 同差类与计数

取
$$
 B=64W,\qquad d=12B K^{12}=6Q,\qquad D=4Q,\qquad
 E=\{D+3+16 b_j:1\le j\le K\}.
$$
与完整对数稿相比，这里缩短了 $d$，令 $\log(d/B)=O(L)$。取 [预算例子第二节](budget-gap.md) 的整数构造，得到
$$
 \begin{aligned}
 m_e&=1 &&(e\in E),\\
 m_h&\gtrsim d/K^2 &&(|h-D|\le32B,\ h\notin E),\\
 m_h&\gtrsim\min(d-h,|h-D|) &&(|h-D|>32B).
 \end{aligned}                                                \tag{4}
$$
为核对构造条件，$Q=2B K^{12}$ 是四的倍数，$x=d/4$ 亦然。$B=o(Q)$，$t=4K^{20}=o(B)$，$Kt=o(d)$，且 $\log d=12q+O(\log q)=o(t/K^7)$。所有候选对计数、强制点分离及并集估计保持不变。存在两把非镜像的完整实现，其中一把为 $R_0\oplus\{0,1,3\}$。由 [四段稿第 3 节的因子论证](../four-regimes.tex)，这一重数表的每个实现的连续段最长为三。因此中心的观测子矩阵在每把尺上最小特征值至少 $1-1/\sqrt2$。

## 3. 任意样本数的上界

固定任意实现与任意有限先验。由 [重组引理第四节](recombination.md) 的后验半差 $X$，有 $\|T(X)\|_{\rm op}\le r$ 且对任意非零实系数向量 $c$ 和 $x>0$，
$$
 \Pr\left(\left|\sum_h c_h X_h\right|\ge x\right)
 \le2\exp\left[-\frac{nx^2}{72\sum_h c_h^2/a_h}\right],\qquad
 a_h=(2-\mathbf1_{h=0})m_h.                                   \tag{5}
$$
贝叶斯风险为 $2\mathbb E\sum\omega_h X_h^2$。用 (4)、(5) 控制非例外项，
$$
 \sum_{h\notin E}\omega_h\mathbb E X_h^2
 \lesssim\frac{BK^2+d(1+\log(d/B))}n\lesssim dL/n .
$$
这里远带的求和仅从距离 $32B$ 起，故调和和只付 $\log(d/B)$。例外项的逐坐标简单上界为 $CdK/n$。另有中心估计风险 $dr^2$，所以后面只需在 $u\ge L$ 时证明中间一项。

置 $e_j=D+3+16b_j$、$z_j=(1-e_j/d)X_{e_j}$、$P(v)=\sum_j z_j e^{16i b_j v}$。用单位向量 $(e^{ilv}/\sqrt d)_l$ 测试 $T(X)$，所得多项式的上确界至多 $r$。乘以 $e^{-iDv}$ 后卷积 $2F_{2B}-F_B$，其中 $F_b(v)=b^{-1}|\sum_{l=0}^{b-1}e^{ilv}|^2$。所得多项式上确界至多 $3r$，例外部分恰为 $e^{3iv}P(v)$，其余部分记为 $N(v)$。

**近带中非例外项的误差。** $N$ 的频率绝对值小于 $2B$，各系数是 $|h-D|<2B$、$h\notin E$ 的 $X_h$ 乘以模不超过一的数。在任一固定点，实部、虚部各自按 (5) 的尾界中有 $\sum c_h^2/a_h\lesssim BK^2/d$。在等距 $8B$ 点网格上作并集积分可得
$$
 \mathbb E\|N\|_\infty^2
 \lesssim \frac{BK^2\log(8B)}{dn}
 \lesssim \frac{q}{K^{10} n}\lesssim \frac1n.                \tag{6}
$$
这里由离散正交性，$N$ 恰为网格值用核 $2F_{4B}-F_{2B}$ 平移后的离散卷积，因为 $2B+4B<8B$，且该核的 Fourier 系数在 $|j|<2B$ 上为一。该核的绝对值在任意平移网格上的平均至多三，故连续上确界至多为网格最大值的三倍。由 (6) 及 $u\ge L$，得
$\mathbb E\|P\|_\infty^2\lesssim r^2$。

**例外项的总风险。** 在 (3) 中把 $v$ 换成 $16v$ 不改变上确界。逐个后验半差按 $|z_j|$ 选出前 $q$ 个坐标 $I$。由 (5) 和并集积分，$\mathbb E\|z\|_\infty^2\lesssim L/n$。于是
$$
 \begin{aligned}
 \mathbb E\|z\|_2^2
 &\le\mathbb E\!\left[\|z\|_\infty\sum_{j\in I}|z_j|\right]
    +\mathbb E\|z_{I^c}\|_2^2\\
 &\lesssim (\mathbb E\|z\|_\infty^2\cdot\mathbb E\|P\|_\infty^2)^{1/2}
     +q^{-1}\mathbb E\|P\|_\infty^2
 \lesssim r\sqrt{L/n}+r^2/q .
 \end{aligned}                                                \tag{7}
$$
所有 $1-e_j/d\ge1/4$，因此例外项对全风险的贡献至多为 (7) 的常数倍乘 $d$。非例外项的 $dL/n$ 在 $u\ge L$ 时不超过 $dr\sqrt{L/n}$。取有限先验的上确界（见 [后验差稿第四节](../posterior.md)），得到 (1) 的上界。

## 4. 前两段的稀疏下界

设 $u\le q^2L$，置 $k=\lceil\sqrt{u/L}\rceil$，故 $1\le k\le q$。从 $E$ 划出 $k$ 个互不相交、各含 $m=\lfloor K/k\rfloor$ 个滞后的组，余下不用。每组独立均匀选一个滞后，放幅度 $\lambda=c r/k$，其余滞后置零。得到扰动 $Z$，取完整协方差 $T_0+rI/2+T(Z)$。固定绝对小常数 $0<c\le1/8$，有 $\|T(Z)\|_{\rm op}\le2k\lambda\le r/4$，全参数可行。每组的参考协方差将该组置零而保留其他选择。由于尺的连续段至多长三，真实与参考的观测协方差特征值均在 $[1-1/\sqrt2,3]$ 内。

对指定组可公开其他组的真实选择，当前组仍在 $m$ 个位置中均匀。其每个位置到消去该组的共同参考的观测协方差距离平方为 $2\lambda^2$，因为重数为一。由高斯相对熵公式，互信息至多
$$
 C n\lambda^2=C c^2 u/k^2\le C c^2 L.
$$
而 $\log m\gtrsim L$，这是因为 $K\ge q^{5/2}$、$k\le q$。取 $c$ 充分小，Fano 不等式给出每组判错概率至少二分之一。任一估计先投影到对称 Toeplitz 空间，再在指定组按最近位置解码，判错时代价至少为该组滞后平方误差 $\lambda^2/2$。所有组在同一先验下，且 $\omega_e\ge d/2$。求和即得
$$
 \mathcal M_S\gtrsim d k\lambda^2\asymp dr^2/k
 \asymp dr^2\min(1,\sqrt{L/u}).                             \tag{8}
$$

## 5. 后两段的同时下界

在 $E$ 每个坐标放独立公平符号乘
$$
 \lambda=c\min\left(\frac{r}{\sqrt{Kq}},\frac1{\sqrt n}\right),
$$
仍在 $T_0+rI/2$ 处施加扰动。用 $2d$ 阶循环嵌入和 Hoeffding 不等式，算子范数超过 $r/4$ 的符号比例至多
$$
 4d\exp[-r^2/(128K\lambda^2)]\le4d\exp[-q/(128c^2)]\le1/16 ,
$$
因为 $\log d=12q+O(\log q)$，取足够小的固定 $c$ 即可。将坏符号向量的参数改为中心 $T_0+rI/2$。每一坐标方向至少 $7/8$ 的边两端均好。好边上观测协方差的平方 Frobenius 距离为 $8\lambda^2$，相对熵至多 $Cn\lambda^2\le Cc^2$。由 Pinsker 不等式，总变差至多二分之一。按给定坐标的符号做检验，沿好边两端平均判错概率至少四分之一。逐坐标相加得
$$
 \mathcal M_S\gtrsim dK\lambda^2
 \asymp d\min(r^2/q,K/n).                                  \tag{9}
$$
(8)、(9) 合并为 (2) 全部四段的下界。最后，在 $u\le K$ 时对 $e\in E$ 各分配 $r^2/K$，满足 v7 预算上限且目标至少 $dr^2/2$。配合 $G\le2dr^2$ 即得所述整段对数结论。
