# 非负滞后矩形设计的简化

2026 年 12 月 17 日。[本轮矩形设计稿](fwd-rectangular.md) 的长乘积估计可以与逐元非负性结合，略去重复下标的集合分拆。这里给出完整的单边上界。面向 [条件回归](rev-cross.md)，只需右乘后范数的高概率上界，和样本协方差的近等距是两种要求。

## 1. 结论

设 $A_h$ 为 $f\times r$ 逐元非负实矩阵，$h=1,\ldots,d$，$A(z)=\sum_h z_h A_h$ 是欧氏到 Frobenius 的收缩。设
$$
 b=\max(1,\|\textstyle\sum_h A_h A_h^\top\|),\qquad
 c=\max(1,\|\textstyle\sum_h A_h^\top A_h\|)\le d .
$$
令 $U$ 为 $r\times n$ 独立实标准高斯，$M_U z=A(z)U$。若 $d\le K n^L$，$b\le Bn$，其中 $K,L,B$ 固定，则对充分大的 $n$，存在只依赖上述常数的 $K'$ 使
$$
            \Pr(\|M_U\|\le K'\sqrt n)\ge1/2.                       \tag{1}
$$
范数取复输入还是实输入结果相同。具体同差尺在未白化实坐标中 $A_h=(V_h)_{L,H}$ 满足逐元非负性。已知白化可用[逆向核查](reverse-review.md) 第 3 节的末端加噪代替。没有要求所有实线性映射经过基变换后都非负。

## 2. 互异位置的乘积

写 $T_i z=A(z)e_i$，$E=\mathbb C^r,F=\mathbb C^f$。有
$$
 \textstyle\sum_i T_i^\top T_i=M\preceq I,\quad
 \textstyle\sum_i T_i T_i^\top\preceq bI,\quad
 (\operatorname{tr}T_i^\top T_j)_{ij}\preceq cI .
$$
在 $F\otimes E$ 上取行 $j$、列 $i$ 块 $K_{ji}=T_i T_j^\top$。它自伴且逐元非负，Cauchy 不等式给 $\|K\|\le b$。令 $\Gamma$ 在 $F$ 上转置，保持块标签不变。直接计算有
$$
 \|K^\Gamma\|\le1,\quad
 \|(K^2)^\Gamma\|\le b,\quad
 \operatorname{Tr}_F K^2\preceq c I_E .                            \tag{2}
$$
第一式因 $(T_j T_i^\top)_{ji}$ 是列算子 $(T_i)_i$ 乘伴随。第二式由 $[(K^2)^\Gamma]_{ji}=\sum_l T_l T_i^\top T_j T_l^\top$，中间 $(T_i^\top T_j)_{ji}$ 的范数至多一，对其二次型用 Cauchy 和 $\sum T_i^\top T_i\preceq I$。外侧行列乘法代价至多 $b$。第三式由 $(\operatorname{Tr}_F K^2)_{ji}=\operatorname{tr}(T_j^\top T_i M)$。

令 $P_t$ 为在公共 $F$ 和第 $t$ 个 $E$ 槽上作用 $K$，同时在独立的公共与第 $t$ 个 $\mathbb C^n$ 标签空间作交换。对任意整数 $k\ge2$、任意互异的 $t_1,\ldots,t_k$ 以及 $a=1,2$，
$$
      \|P_{t_k}^a\cdots P_{t_1}^a\|\le c b^{(a-1)k}.                 \tag{3}
$$
先把所有标签交换分离，它们乘积为酉算子。记 $D_u=(\langle e_u|\otimes I)K^a$，则 $\|\sum D_uD_u^*\|\le cb^{2a-2}$。令中间 $k-2$ 个操作的乘积为 $B$，$F$ 的块为 $B_{vu}$。首尾收缩后，算子至多差输入输出的酉重排即
$\sum_{u,v}D_u\otimes B_{vu}\otimes D_v^*$。中间从列指标 $v$ 到行指标 $u$ 的算子是 $B^\Gamma$。因中间各操作占用互异的 $E$ 槽，其块相互交换，$B^\Gamma$ 为各因子偏转置逆序之积，范数至多 $b^{(a-1)(k-2)}$。与端点的行列范数相乘即得 (3)。同一个槽重复时不能用这一步，故 $a=2$ 在 (2) 中单独核对。

## 3. 逐元非负性处理重复

以下均在张量坐标基中。令非负自伴矩阵 $D_i$ 的和为 $Y$，$S_D=\sum_i D_i^2$，记 $Y_{\ne,k}$ 为 $Y^k$ 中所有下标两两不同的项之和。逐项按是否出现一对相同下标有
$$
 0\le_{\rm ent} Y^k\le_{\rm ent}
 Y_{\ne,k}+\sum_{1\le u<v\le k}
 Y^{u-1}\left(\sum_i D_iY^{v-u-1}D_i\right)Y^{k-v}.
$$
偏序只表示逐元比较，右侧允许同一项被计入多次。对逐元非负矩阵，谱范数在此序下保序，因为双线性测试向量可以取绝对值。括号中先用列 $(D_i)_i$，再用块对角的 $Y^{v-u-1}$，最后用行 $(D_i)_i^*$。因而
$$
 \|Y\|^k\le\|Y_{\ne,k}\|+\binom{k}{2}\|S_D\|\|Y\|^{k-2}.           \tag{4}
$$
这里 $Y$ 自伴保证 $\|Y^k\|=\|Y\|^k$。

对 $Q$ 个槽先取 $D_i=P_i^2$。写 $S=\sum_i P_i^2$，由 (3) 和 $\sum P_i^4\preceq b^2 S$，
$$
 \|S\|^k\le Q^k c b^k+\tbinom{k}{2}b^2\|S\|^{k-1},
 \qquad \|S\|\le 2 Q b c^{1/k}+k^2 b^2 .
$$
再对 $R=\sum_i P_i$ 取 $D_i=P_i$，得
$$
 \|R\|^k\le Q^k c+\tbinom{k}{2}\|S\|\|R\|^{k-2},
 \qquad \|R\|\le 2Q c^{1/k}+k\sqrt{\|S\|}
                 \le 3Q c^{1/k}+2k^2 b .                          \tag{5}
$$
两式都可将右端两项中较大的一项乘二单独求解。最后的界适用任意 $k\ge2$，可选固定 $k>L$。即使 $Q<k$，互异和为空，证明不变。

## 4. 实高斯矩界

以实标准化 Hermite 基表示乘坐标为 $a_i^*+a_i$，如 [v14 Hermite 稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 第 3 节。对 $a$ 列第 $i$ 个坐标，系数为 $D_{ai}=e_a\otimes T_i$。写 $M_U=C+A$，其中
$$
 C=\sum_{ai}D_{ai}\otimes a_{ai}^*,\qquad
 A=\sum_{ai}D_{ai}\otimes a_{ai}.
$$
在 $Q$ 次层中交换一次产生和湮灭，$C^*C$ 的零阶项是 $nM$，校正项是 $Q$ 个单槽作用，行 $aj$、列 $bi$ 块为 $\delta_{ab}T_i^\top T_j$，范数至多一。$AA^*$ 的零阶项是 $I_n\otimes\sum_i T_iT_i^\top$，校正项为 (5) 中的 $R$。故在至多 $Q$ 层上
$$
        \|M_U\|\le \sqrt{n+Q}+
                    \sqrt{(1+2k^2)b+3Q c^{1/k}}=:J_Q .
$$
对乘法伴随从至多 $Q$ 层到至多 $Q+1$ 层的界为 $J_{Q+1}$。从参数空间 $d$ 个常数基向量开始，各乘 $M_U^*M_U$ 共 $s$ 次再平方求和，有
$$
 \mathbb E\operatorname{tr}(M_U^*M_U)^{2s}
                   \le d\,J_{2s+1}^{4s}.
$$
取 $s=\lceil\log(4d)\rceil$，Markov 给出 $\|M_U\|\le 2J_{2s+1}$ 的概率大于一半。固定 $k>L$ 时 $s c^{1/k}=o(n)$，由此得 (1)。

这一简化依赖非负性。对于有符号的矩形矩阵族，仍应使用原稿的容斥证明。此处只给范数的单边上界，不能直接凭此声称所有方向都具有好的最小奇异值。
