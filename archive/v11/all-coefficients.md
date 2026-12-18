# 同一组频率对所有实系数的下界

2026 年 12 月 17 日。此文加强 [完整对数例](full-log.md) 的频率引理，用于处理其余样本区间。独立推导，未确认优先权。

**引理。** 对充分大的整数 $q$，令 $K=\lceil q^{5/2}\rceil$，$W=\lceil e^{12q}\rceil$。存在互异 $b_j\in[1,W]\cap\mathbb Z$，使得对**所有**实向量 $z\in\mathbb R^K$，
$$
 \max_{0\le k<W}\sum_{j=1}^K z_j\cos(2\pi kb_j/W)\ge c A(z),\qquad
 A(z)=\sum_{i\le q} z_i^*+
        \sqrt q\left(\sum_{i>q}(z_i^*)^2\right)^{1/2},           \tag{1}
$$
其中 $z_i^*$ 为系数绝对值按降序排列。频率不随向量改变。特别地，可将左侧换成相应三角多项式模的上确界。下界没有假设系数必须分散。

## 一、选择一个加权平均

以下 $\langle\cdot\rangle$ 表示对行 $0\le k<W$ 的均匀平均。先固定网格向量 $y$，各项在 $[-1,1]\cap q^{-5}\mathbb Z$，且 $1/2\le\|y\|_2\le2$。按绝对值从大到小排列。对每一项在同一网格中选一数 $\lambda_j$ 满足
$$
 |\lambda_j|\le1/8,\quad\lambda_j y_j\ge0,\quad
 \sum_j\lambda_j^2\le q/16,\qquad
 \sum_j\lambda_j y_j\ge A(y)/32.                              \tag{2}
$$

具体地，前 $q$ 项令 $\lambda_j=\operatorname{sgn}(y_j)/8$。记后面的二范数为 $s$。若 $s>0$ 且后面最大绝对值不超过 $s/\sqrt q$，则在后面取 $\lambda_j=\sqrt q\,y_j/(8s)$。否则后面置零，因为前面绝对值和已至少为 $\sqrt q\,s$。最后所有 $\lambda_j$ 向零舍入，内积损失至多 $q^{-5}\|y\|_1=o(1)$，而 $A(y)\ge\|y\|_2$。这证明 (2)。

抽取独立均匀的整数频率 $b_j\in\{1,\ldots,W\}$。对每一个预先指定的有序索引、网格系数和网格权重前缀，按该顺序逐个揭示频率。初始化每行的非负密度 $w=1$、累积分数 $S=0$。在第 $j$ 个被揭示的频率处写 $x_k=\cos(2\pi kb_j/W)$，检查
$$
 |\langle f_k\cos(2\pi lkb_j/W)\rangle|\le\delta=q^{-6},
 \qquad f=w,\ w^2,\ wS,\quad l=1,2 .                          \tag{3}
$$
若任一检查失败，跳过该项，$w,S$ 均不变。成功则取
$$
 w'=w(1+\lambda_j x),\qquad S'=S+y_jx .
$$
将 $w'>e^q$ 的位置的权重永久置零。分数保留 $S'$。接受的更新不同于前一个证明，这里追踪的是系数本身的加权和。

## 二、让所有前缀同时有效

由 $|S|\le K$ 与 $w\le e^q$，所有检查权函数的绝对值都不超过 $e^{2q}$。给定过去，用 [原引理第 1.1 节](full-log.md) 的离散正交性，条件失败概率至多 $12q^{12}e^{4q}/W\le e^{-7q}$。

长度 $i$ 的所有互异有序索引和两种网格值的指定不超过 $[K(2q^5+1)^2]^i\le q^{14i}$。取 $\gamma=4\log q/q$，超过 $\gamma i$ 个失败的概率在所有前缀上并集至多
$$
 \sum_{i=1}^K q^{14i}2^i e^{-7q(\lfloor\gamma i\rfloor+1)}
 \le\sum_{i=1}^K(2q^{-14})^i=o(1).
$$
加上碰撞概率至多 $K^2/(2W)$。所以存在互异频率，对所有前缀同时控制失败比例。尤其 (2) 可以用到整个向量的信息，因为前缀并集已经包括所有可能的网格权重。对按 $|y_j|$ 递减的顺序，记失败项集合为 $J$。分部求和给出
$$
 \sum_{j\in J}|y_j|\le\gamma\|y\|_1
 \le\gamma\left(1+\sqrt{K/q}\right) A(y)=o(A(y)).              \tag{4}
$$

## 三、加权分数增量

记 $m=\langle w\rangle$，$M=\langle w^2\rangle$。由 (3)，成功步在删除前满足
$$
 |\langle w'\rangle-m|\le\delta,\qquad
 \langle(w')^2\rangle\le(1+\lambda_j^2)M+2\delta.
$$
逐步迭代，任意一步删除前的二阶矩至多
$(1+2K\delta)e^{q/16}\le e^{q/8}$。每次删除的质量不超过 $e^{-q}\langle(w')^2\rangle\le e^{-7q/8}$。故全程 $1/2\le m\le2$。

在每次成功时，删除前的加权分数满足
$$
 \begin{aligned}
 \langle w'S'\rangle-\langle wS\rangle
 &=y_j\langle wx\rangle+\lambda_j\langle wSx\rangle+
    \lambda_j y_j\langle wx^2\rangle\\
 &\ge -2\delta+\lambda_j y_j/5 .
 \end{aligned}
$$
末行用 $\langle wx^2\rangle\ge(m-\delta)/2\ge1/5$ 及 (2)。删除使加权分数减少至多 $Ke^{-7q/8}$。因此最终
$$
 \langle wS\rangle\ge\frac15\left(\frac{A(y)}{32}-
              \frac18\sum_{j\in J}|y_j|\right)
       -2K\delta-K^2e^{-7q/8}\ge c_0 A(y).
$$
因最终质量至多 2，至少一行的成功部分分数不小于 $c_0 A(y)/2$。补回失败项，损失由 (4) 控制。

任意非零实向量先归一化再逐坐标四舍五入为 $y$。每一行改变至多 $Kq^{-5}$。降序绝对值的每个次序统计量改变至多 $q^{-5}$，故 $A$ 改变至多 $(q+\sqrt{qK})q^{-5}$。两者均为 $o(1)$，归一化后 $A\ge1$。恢复原尺度，得到 (1)。
