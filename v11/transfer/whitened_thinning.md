# 两端白化与随机子空间

2026-12-17，接 [thinning.md](thinning.md) 和 [full_rank.md](full_rank.md)。以下独立推导要点是，稀疏抽点破坏相邻观测的关系时，先保留低频正弦方向，再对其余位置抽点。

## 结论

令 $C_S=(T_0+3rI/4)_{SS}$，$T_S(z)=T(z)_{SS}$。定义
$$
 Q_S(z)=\|C_S^{-1/2}T_S(z)C_S^{-1/2}\|_F^2,\quad
 \Lambda_{\rm w}=\max\{1,\sup_{z\ne0}Q_B(z)/Q_A(z)\},\qquad
 b_S=\max(1,|S|/n).
$$
则对 v10 模型的任意两个完全设计，
$$
 \boxed{\displaystyle
 \mathcal M_A\lesssim b_A^6 b_B\Lambda_{\rm w}\,\mathcal M_B .} \tag{W1}
$$
特别地，对每个固定 $c>0$，只要 $n\ge c\max(|A|,|B|)$，就得到双端白化的 $O_c(\Lambda_{\rm w})$ 界，即使 $n<|A|,|B|$。远低于此门槛时前稿未白化的幂次更小。本节没有得到所有样本数的无对数结论。

## 1. 平滑截取低频

仍可设 $n\ge32$。置 $p=1/(256 b_A)$，$C=C_A$，$H=\eta^{-1/2}$。我们需要一个半正定矩阵 $P$ 使
$$
 0\preceq P\preceq C^{-1},\quad
 \mathrm{rank}\,P\le n/16,\quad
 C^{-1}-P\preceq C_1p^{-2}I,\quad
 |P_{ij}|\le C_1H(1+|i-j|/H)^{-2}. \tag{W2}
$$
标记 $i,j$ 的距离为原来在尺上的整数距离。若 $H\le1/p$，取 $P=0$ 即可。否则对角符号共轭后，$C$ 在每条连续段上是对应符号 $c(\theta)=1+3r/4-2|a|\cos\theta$ 的三对角矩阵。取固定光滑偶函数 $0\le\psi\le1$，在 $[-1/2,1/2]$ 上为一、在 $[-1,1]$ 外为零。对长度 $l$ 的段，在离散正弦特征基 $\theta_j=\pi j/(l+1)$ 中将 $P$ 的特征值取为 $g(\theta_j)$，其中
$$
     g(\theta)=\psi(\theta/p)/c(\theta),\qquad -\pi\le\theta\le\pi .
$$
每段秩至多 $(l+1)p/\pi$，合计不超过 $2p|A|/\pi\le n/16$。因 $c(\theta)\asymp H^{-2}+\theta^2$，第一行的前三个界成立。

写 $\widehat g(t)$ 为 Fourier 系数。$\int|g|\lesssim H$，$\int|g''|\lesssim H^3$。后者由 $|(1/c)''|\lesssim (H^{-2}+\theta^2)^{-2}$ 和截断过渡区 $|\theta|\asymp p$ 贡献 $O(p^{-3})$ 得到。两次分部积分给出
$$
 |\widehat g(t)|\lesssim H(1+|t|/H)^{-2}.
$$
若 $l\ge H$，正弦和等于
$$
 P_{ij}=\sum_{m\in\mathbb Z}
 \big(\widehat g(i-j+2m(l+1))-\widehat g(i+j+2m(l+1))\big)
$$
（段内下标从 1 开始），由离散正交性可得，端点 $0,\pi$ 的两项相消。两列周期化距离都不小于 $|i-j|$，余项按平方衰减求和即可得到 (W2)。若 $l<H$，用 $P\preceq C^{-1}$，而 $C^{-1}$ 的对角元不超过 $C_2H$，见 v10 的路径展开。由正定性此界也适用于 $P$ 全部元素。符号共轭恢复后绝对值不变。

## 2. 观测坐标与随机二次型

以下用 $T=T_A(z)$ 表示扰动矩阵，$z=t-t^0$。设 $D$ 的平方对角元仍为有序点对数。用正定矩阵 $G$ 定义坐标 $x=G^{1/2}z$，
$$
 z^\top Gz=\|T\|_F^2+2\|P^{1/2}T\|_F^2+\|P^{1/2}TP^{1/2}\|_F^2
 =\|(I+P)^{1/2}T(I+P)^{1/2}\|_F^2 .
$$
显然 $G\succeq D^2$。因 $C\preceq3I$，由 (W2) 和 Kronecker 乘积保序有
$$
     c_3 p^4 Q_A(z)\le z^\top Gz\le C_3 Q_A(z). \tag{W3}
$$
在 $A$ 上以 $C^{-1/2}$ 预白化数据，真实观测协方差至多 $4I/3$。由 (W3) 右侧，$x$ 是白化协方差减去已知中心后应用一个绝对常数范数的线性映射所得。该映射先在模型的线性空间上定义，再正交延拓到全对称空间。这给出第二样本组中 $x$ 的单样本无偏估计，协方差至多常数乘 $I$。

独立以概率 $p$ 保留每个标记，记指示变量 $\epsilon_i$。用如下二次型定义随机矩阵 $G_\epsilon$，
$$
 z^\top G_\epsilon z =
 \sum_{i\ne j}\frac{\epsilon_i\epsilon_j}{p^2} T_{ij}^2+
 \sum_i\frac{\epsilon_i}{p}T_{ii}^2+
 2\sum_j\frac{\epsilon_j}p\|P^{1/2}Te_j\|^2+
 \|P^{1/2}TP^{1/2}\|_F^2 .
$$
于是 $\mathbb E G_\epsilon=G$。第一样本组仅保留白化后数据在
$$
   \mathcal U=\mathrm{span}\big(\mathrm{ran}(C^{1/2}P^{1/2}),
               \{C^{1/2}e_j:\epsilon_j=1\}\big)
$$
上的投影。记这组数据协方差的线性扰动为 $V_\epsilon(z)$，即 $C^{-1/2}TC^{-1/2}$ 对 $\mathcal U$ 的压缩。由于 $\|C^{1/2}P^{1/2}\|_{\rm op}\le1$ 且 $\|C^{1/2}\|_{\rm op}\le\sqrt3$，各项都可由该压缩左右复合有界算子得到，从而
$$
      z^\top G_\epsilon z\le C_4p^{-2}\|V_\epsilon(z)\|_F^2. \tag{W4}
$$

## 3. 对固定真值的误差控制

关键是
$$
 \mathbb E\|G^{-1/2}(G_\epsilon-G)z\|^2
 \le\mathbb E\|D^{-1}(G_\epsilon-G)z\|^2
 \lesssim p^{-2}r^2+p^{-1}H^4r^2\lesssim p^{-2}. \tag{W5}
$$
最后一步因 $\eta\ge r/(1+r)$。对于随机二次型中头两项，矩阵是对角的。每个正滞后的无序点对边图的度至多二，故每条边只与至多两条其他边有关，每个重新加权的边指示方差至多 $p^{-2}$。零滞后也是独立的。故第 $h$ 个对角元的方差至多 $C_5 D_{hh}^2/p^2$，贡献至多 $C_5\|z\|^2/p^2\le C_5r^2/p^2$。

对第三项，令 $R_jz=Te_j$，于是其中心化矩阵是 $2\sum_j(\epsilon_j/p-1) R_j^*P R_j$。由独立性交叉项为零。固定坐标 $h$，若 $j$ 不参与任何滞后为 $h$ 的有序对，则 $(R_j^*P R_j z)_h=0$。否则由 (W2)、每个距离至多两个点和 $||i-j|-|l-j||\le|i-l|$，
$$
 |(R_j^*P R_j z)_h|
 \le C_6\sum_{u\ge0}H(1+|h-u|/H)^{-2}|z_u|.
$$
非零的 $j$ 至多有 $D_{hh}^2$ 个，恰可抵消 $D^{-1}$ 的平方权重。对 $h$ 求和，用该卷积核的 $\ell_1$ 范数为 $O(H^2)$，得
$$
     \sum_j\|D^{-1}R_j^*P R_j z\|^2\lesssim H^4\|z\|^2 .
$$
结合头两项并用平方三角不等式即可，二者之间无需独立，最后一项没有随机误差。

## 4. 传递

按 $M=G^{-1/2}G_\epsilon G^{-1/2}$ 的特征值把 $x$ 正交分成 $x_H,x_J$ 两块，$H$ 对应特征值至少 $1/2$，$J$ 为其正交补。此处字母 $H$ 在下标中仅表示高块。由 (W4)，
$$
 \|x_H\|^2\le2x^\top Mx\lesssim p^{-2}\|V_\epsilon(z)\|_F^2 .
$$
因此 $x_H$ 是压缩协方差扰动的 $O(1/p)$ 范数线性像。另一方面，$\|x_J\|\le2\|(M-I)x\|$。由 (W5)、(W2) 及 Markov 不等式，对每个真值至少 $7/8$ 的抽样概率满足
$$
     \dim\mathcal U\le n/4,\qquad \|x_J\|\le C_7/p .
$$
这里只需所抽标记数至多 $n/8$，其余由确定性秩界保证。若维数超标即使用中心估计。

这正是前稿 [thinning.md](thinning.md) 第 3 节所需的两条性质。用 $\sigma=C_*/p$、第一组在 $\mathcal U$ 上的满秩反演和第二组的全数据无偏统计量，按高、低两块估计平移规则，取全部抽样方案的加权几何中位数。第一组样本数 $N_1=\lfloor n/2\rfloor$，仍有 $N_1-\dim\mathcal U+1\gtrsim n$。高、低块改为正交子空间不影响 Hermite 展开。由 (W3)，从 $x$ 到 $B$ 白化扰动的算子范数平方不超过 $C_8 p^{-4}\Lambda_{\rm w}$。代入前稿第 4 节，最终费用至多 $C_9 p^{-2} b_B p^{-4}\Lambda_{\rm w}$，即 (W1)。
