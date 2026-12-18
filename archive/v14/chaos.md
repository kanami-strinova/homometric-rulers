# 以共享张量槽的偏迹去掉样本门槛中的对数

2026 年 12 月 17 日，v13 后推导。用 [Bandeira、Kunisky、Nizić-Nikolac、Pesenti、Wang 的 Fock 空间方法](https://arxiv.org/abs/2610.01982) 处理 Hermite 次数截断和交叉算子。本文额外用两个槽的乘积、重复列的交换和 Frobenius 收缩结构。此项专门推导尚未完成优先权检索。

## 1. 两个矩阵估计

设 $B_1,\ldots,B_d$ 是实对称 $p$ 阶矩阵，$1\le p\le d$。令 $B(z)=\sum z_iB_i$，对任意复 $z$ 有 $\|B(z)\|_F\le\|z\|_2$，且 $\|\sum B_i^2\|\le b$，$1\le b\le d$。以下以 $\|\cdot\|$ 表示算子范数，$M$ 为 $B$ 的 Gram 矩阵。记 $G$ 为 $p\times m$ 标准复高斯矩阵，实、虚部各方差 $1/2$，$\mathcal L_G z=B(z)G$。对任意固定 $\delta>0$，
$$
 m\ge C_\delta (b+\log^2(4d))\quad\Longrightarrow\quad
 \Pr(\|\mathcal L_G^*\mathcal L_G-mM\|>\delta m)\le(4d)^{-5}.        \tag{1}
$$
对标准实高斯向量 $g\in\mathbb R^d$，
$$
 \Pr\{\|B(g)\|> C(\sqrt b+\log(4d))\}\le(4d)^{-5}.                \tag{2}
$$
可将五替换成任意预设常数，并调整 $C$。第二条用实虚两次即得标准复高斯版本。

## 2. 单槽和双槽估计

$D_i$ 为从输入空间 $E$ 到输出空间 $F$ 的矩阵，$\sum_iD_i^*D_i\preceq I_E$，$\sum_iD_iD_i^*\preceq bI_F$。置 $K_{ji}=D_iD_j^*$，将 $K$ 看作 $F\otimes\mathbb C^r$ 上的自伴分块矩阵（$r$ 为下标个数）。有
$$
 \|K\|\le b,\qquad
 \text{若 }\big(\operatorname{tr}D_i^*D_j\big)_{ij}\preceq b I
 \ \text{且 } D_i \text{ 为实矩阵，则}\quad
 \operatorname{Tr}_{F}K^2\preceq bI.                              \tag{3}
$$
第一条由 $\sum_{ij}\langle D_i^*v_j,D_j^*v_i\rangle$ 的 Cauchy 不等式。第二条因
$(\operatorname{Tr}_F K^2)_{jk}=\sum_i\operatorname{tr}(D_iD_j^*D_kD_i^*)=\operatorname{tr}(D_j^*D_k\sum_i D_i^*D_i)$。
因此对 $D(z)=\sum z_iD_i$，二次型至多 $\|D(z)\|_F^2$。

设 $K_{01},K_{02}$ 在公用的 $F$ 和两个不同副本 $\mathbb C^r$ 上各作用一次。若 $\operatorname{Tr}_F K^2\preceq bI$，则
$$
 \|K_{02}K_{01}\|\le b.                                          \tag{4}
$$
取 $F$ 的正交基，记 $A_i=(\langle e_i|\otimes I)K:F\otimes\mathbb C^r\to\mathbb C^r$。将输出顺序交换后，乘积为 $\sum_i A_i\otimes A_i^*$，由行列算子分解其范数至多
$\|\sum_i A_i A_i^*\|^{1/2}\|\sum_i A_i A_i^*\|^{1/2}=\|\operatorname{Tr}_F K^2\|$。具体地先施加列 $(I\otimes A_i^*)_i$，再施加行 $(A_i\otimes I)_i$。该论证不需要各 $K_{0i}$ 交换。

令输出和每个槽另有一个标签空间 $\mathbb C^m$，$P_i=K_{0i}\otimes\mathrm{Swap}_{0i}$，后一个算子只互换两个标签。也允许没有标签。则 $\|P_i\|\le b$，不同槽 $\|P_iP_j\|\le b$，因为标签上的乘积仍是酉算子。对 $q$ 个槽，
$$
 \Big\|\sum_{i=1}^q P_i^2\Big\|\le b^2+(q-1)b,\qquad
 \Big\|\sum_{i=1}^q P_i\Big\|\le\sqrt{b^2+q^2 b}\le b+q\sqrt b.      \tag{5}
$$
第一式是列算子 $(P_i)_i$ 的平方范数，取它与伴随的另一顺序，分块 $(P_iP_j)_{ij}$ 用行和界。第二式展开平方，直接对交叉项求和。$q=0$ 时和为空。所有槽上的和保持对称子空间。

## 3. Gaussian 乘法的分解

在独立实标准高斯的 $L^2$ 空间中，第 $q$ 层正交 Hermite 空间等同于第 $q$ 个对称张量幂。记 $a_i^*,a_i$ 为产生及湮灭算子，对标准化的多重指标基分别增减第 $i$ 指标，系数为 $\sqrt{\alpha_i+1},\sqrt{\alpha_i}$。于是乘以坐标是 $a_i^*+a_i$，且 $a_i a_j^*=\delta_{ij}+a_j^* a_i$。任何分块矩阵 $K=(K_{ji})$ 给出的 $\sum_{ji}K_{ji}\otimes a_j^*a_i$ 正是它在 $q$ 个槽分别作用的和。可在对称纯幂上按每槽一次核对，再极化。对标准复高斯 $(g_i+ih_i)/\sqrt2$，改用标签 $+,-$ 对应的正交基 $(e_{g_i}\pm i e_{h_i})/\sqrt2$。乘法变为 $a_{i,+}^*+a_{i,-}$。这是两个实高斯生成的整个空间上的恒等式。

写 $T_i z=B(z)e_i$，$1\le i\le p$。有 $\sum T_i^*T_i=M\preceq I$，$\sum T_i T_i^*=\sum B_h^2\preceq bI$，且 $(\operatorname{tr}T_i^*T_j)=\sum B_h^2\preceq bI$。最后一个等式利用 $B_h$ 对称。设 $D_{ai}=e_a\otimes T_i$，$1\le a\le m$，表示第 $a$ 个输出列。以
$$
 C=\sum D_{ai}\otimes a^*_{ai,+},\qquad A=\sum D_{ai}\otimes a_{ai,-}
$$
表示矩阵乘法 $\mathcal L_G=C+A$。$\mathcal L_G^*$ 作为乘法是 $C^*+A^*$。在第 $q$ 层，交换关系给
$$
 \|C^*C-mM\|\le q,\qquad
 \|AA^*\|\le2b+q\sqrt b .                                           \tag{6}
$$
第一式的单槽校正块（行 $bj$、列 $ai$）为 $D_{ai}^*D_{bj}=\delta_{ab}T_i^*T_j$，由 $\sum T_i^*T_i\preceq I$ 和与 (3) 相同的 Cauchy 不等式其范数至多一。仅作用于正标签。第二式的零阶项为 $I_m\otimes\sum T_iT_i^*$，单槽校正块为 $D_{ai}D_{bj}^*=e_a e_b^*\otimes T_iT_j^*$，对应 (3) 的 $K$ 乘以标签 $a,b$ 之间的交换。仅作用于负标签。正标签上的零延拓不增加任何范数。因此对负标签槽用 (5) 即得 (6)。

在前 $q$ 层（含第零和第 $q$ 层），因不同次数的像仍分层，$C$ 的范数至多 $\sqrt{m+q}$，$A$ 的范数至多 $\sqrt{2b+q\sqrt b}$，后者使用 $AA^*$ 在前 $q-1$ 层的界。注意 $A^*C$ 会上升两层。令 $u=2b+(q+2)\sqrt b$，则作为从前 $q$ 层到前 $q+2$ 层的映射，
$$
 \|\mathcal L_G^*\mathcal L_G-mM\|
 \le q+u+2\sqrt{(m+q+2)u}.                                       \tag{7}
$$
这不是对无穷维乘法算子整体作有界性断言。

对 $B(g)$ 的实高斯乘法，系数为 $B_i$。校正块 $K_{ji}=B_i B_j$ 的范数至多 $b$。虽然 $\sum B_i^2$ 这里只由 $bI$ 控制，其 Gram 矩阵至多 $I$，故用 (3) 的迹等式仍有 $\operatorname{Tr}_{\mathbb C^p}K^2\preceq bI$。由 (5)，产生部分及其伴随在前 $q$ 层的范数各至多 $\sqrt{2b+(q+1)\sqrt b}$，实乘法的范数至多两倍该数。

## 4. 转成随机矩阵的尾界

令 $l=\lceil 8\log(4d)\rceil$，$Z=\mathcal L_G^*\mathcal L_G-mM$。从输入的常数层各个基向量 $e_i$ 开始，反复乘 $Z$ 共 $l$ 次，从不超过 $2l$ 层。故
$$
 \mathbb E\operatorname{tr}Z^{2l}
 =\sum_i\|Z^l e_i\|_{L^2}^2
 \le d\,[2l+u+2\sqrt{(m+2l+2)u}]^{2l},\qquad
 u=2b+(2l+2)\sqrt b .
$$
因 $u\le C(b+l^2)$，在 (1) 的样本条件下，方括号不超过 $\delta m/2$。除以 $(\delta m)^{2l}$ 即得 (1)。同理从实乘法的范数估计得
$\mathbb E\operatorname{tr} B(g)^{2l}\le p[2\sqrt{2b+(l+1)\sqrt b}]^{2l}$，得 (2)。

## 5. 代回风险比较

对 [通用多项式延拓](universal-A.md) 第 2 节，取同样的高低分割 $b=\max(1,8192d/m)$。其式 (4) 改用本稿 (1)，对剩余 $m-s$ 列也适用。$m=\lfloor n/4\rfloor$，$s\le m/4096$，只需 $n\ge C\sqrt d$ 即可，因为 $\log^2(4d)\lesssim\sqrt d$。另一方向在 [综合稿](comparison.md) 第 3 节中把低块阈值取为 $n/C_0$。以本稿 (1) 取代似然核稿的好集合估计，以 (2) 取代拒绝概率估计。高块维数至多 $C_0d/n$，仍可压到 $c_0 n$。对 $n\le4d$，$(4d)^{-5}$ 已足以吸收失效概率。对更大 $n$ 可直接由矩阵网和 $\|B(z)\|_F\le\|z\|$ 保证拒绝概率 $O(e^{-c n})$。因此两个方向的门槛均降到 $C\sqrt d$。
