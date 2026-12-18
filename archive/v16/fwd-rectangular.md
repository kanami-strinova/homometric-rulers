# 矩形高斯设计的高次槽乘积估计

2026 年 12 月 17 日。v15 后推导。这里只研究将高斯矩阵右乘到一个矩阵子空间后的 Gram 偏差，不宣称一般逆向统计比较。结果用到 [v14 的 Hermite 表示](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md)，下文重建关键的算子估计。所有常数均不依赖维数，除非另行标明。

## 1. 命题

令 $A_1,\ldots,A_d$ 为实 $f\times r$ 矩阵，$A(z)=\sum_h z_h A_h$ 对复向量满足 $\|A(z)\|_F\le\|z\|_2$。令
$$
 b=\max(1,\|\textstyle\sum A_h A_h^*\|),\qquad
 c=\max(1,\|\textstyle\sum A_h^* A_h\|).
$$
$G$ 为 $r\times m$ 标准实或标准圆对称复高斯矩阵，$\mathcal L_G z=A(z)G$，$M=A^*A$ 为系数的 Gram 矩阵，$Z=\mathcal L_G^*\mathcal L_G-mM$。对任意固定整数 $k\ge2$ 和正整数 $s$，有常数 $C_k$ 使
$$
 \mathbb E\operatorname{tr}Z^{2s}\le
 d[2s+u+2\sqrt{(m+2s+2)u}]^{2s},\qquad
 u=C_k[b+(2s+2)c^{1/k}].                                      \tag{1}
$$
这里 $c\le d$。尤其对任意固定 $K,L,\gamma,\delta>0$，若 $d\le K m^L$ 且 $b\le c_0 m$，则对充分大的 $m$ 和充分小的 $c_0>0$，
$$
 \Pr\{\|\mathcal L_G^*\mathcal L_G-mM\|>\delta m\}\le(4dm)^{-\gamma}.
$$
取固定 $k>L$、$s=\lceil(\gamma+2)\log(4dm)\rceil$。则 $s c^{1/k}=o(m)$，可先把 $c_0$ 取小再把 $m$ 取大使 (1) 的方括号至多 $\delta m/2$。该式适用于 [v15 正向证明](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md) 第 2.2 节的 $A_h=(V_h)_{L,S}$，在 $d\le K n^3$ 时取 $k=4$ 即可直接同时处理全部输入列，无需额外的极大列分离。$c$ 与 $b$ 的角色有向，不能互换。

## 2. 互异槽的长乘积

记 $T_i z=A(z)e_i$。则
$$
 \sum_{i=1}^rT_i^*T_i=M\preceq I,\qquad
 \Big\|\sum_i T_i T_i^*\Big\|\le b,\qquad
 (\operatorname{tr}T_i^*T_j)_{ij}\preceq c I .
$$
在 $F\otimes E=\mathbb C^f\otimes\mathbb C^r$ 上取自伴分块 $K_{ji}=T_iT_j^*$，下标 $j,i$ 指 $E$ 的输出、输入。Cauchy 不等式给 $\|K\|\le b$，因为二次型绝对值至多 $\sum_{i,j}\|T_i^*v_j\|^2$。又
$$
 (\operatorname{Tr}_F K^2)_{jl}
 =\operatorname{tr}(T_j^*T_l M),\qquad
 \operatorname{Tr}_F K^2\preceq c I .
$$
写 $\Gamma$ 为只在 $F$ 上按实正交基作转置。重要的是
$$
 \|K^\Gamma\|\le1,\qquad \|(K^2)^\Gamma\|\le b.                 \tag{2}
$$
第一项的 $ji$ 块是 $T_j T_i^*$，这正是列算子 $(T_j)_j$ 乘其伴随。第二项的 $ji$ 块是 $\sum_l T_l T_i^* T_j T_l^*$。中间的矩阵 $D_{ji}=T_i^* T_j$ 用前述 Cauchy 估计（换用 $T_i^*$）有 $\|D\|\le1$。两边的行、列算子给平方代价 $\|\sum_l T_l T_l^*\|\le b$，故得 (2)。

在一个共用 $F$ 和若干互异 $E$ 槽上，$K_{0j}$ 表示作用于 $F$ 及第 $j$ 槽。取 $h=1,2$ 和 $k\ge2$，有
$$
 \|K_{0k}^h K_{0,k-1}^h\cdots K_{01}^h\|
 \le c\, b^{(h-1)k}.                                          \tag{3}
$$
证明令 $B=K_{0,k-1}^h\cdots K_{02}^h$，当 $k=2$ 时取恒等。以 $F$ 的基取分块 $B_{vu}$。写 $D_u=(\langle e_u|\otimes I)K^h$，有 $\sum D_u D_u^*=\operatorname{Tr}_F K^{2h}\preceq b^{2h-2} c I$。将最终 $F$ 移到末槽附近，乘积变成
$$
 \sum_{u,v}D_u\otimes B_{vu}\otimes D_v^*.
$$
它分为列 $(D_v^*)_v$、矩阵 $(B_{vu})_{u,v}$、行 $(D_u)_u$，中间的行号是 $u$，故算子恰为 $B^\Gamma$。中间各因子使用互异 $E$ 槽，其 $F$ 分块逐因子彼此交换。由此 $B^\Gamma$ 是各因子的偏转置逆序相乘，范数至多 $b^{(h-1)(k-2)}$。代回即得 (3)。这一逆序等式不能用于相同槽上的两个因子，所以必须单算 $(K^2)^\Gamma$。

允许在 $F$ 和各个 $E$ 附上 $\mathbb C^m$ 列标签，令 $P_i=K_{0i}\otimes\operatorname{Swap}_{0i}$，后者交换两个列标签。其任意乘积的标签部分皆为酉算子。还可将有些（例如正号）槽投影到零，对每组固定正负号选择只剩部分活跃槽。于是下文 $\|P_{i_k}^h\cdots P_{i_1}^h\|$ 在互异槽时仍满足 (3)。

## 3. 重复槽的容斥

设一组自伴矩阵 $D_i$ 的和为 $Y$，$\|D_i\|\le A,\ \|\sum D_i^2\|\le B$。考虑 $k$ 次非交换展开，取集合分拆 $\pi$ 并在同一块内强制所有下标相同，不同块可任意相等或不同，记相应求和算子 $M_\pi$。若有 $a$ 个单元素块、$b_1$ 个至少二元的块，则
$$
 \|M_\pi\|\le\|Y\|^a B^{b_1} A^{k-a-2b_1}.                      \tag{4}
$$
从右向左，单元素块直接求和。非单元素块首次出现时用列 $(D_i)_i$ 引入独立下标，最后出现时用行 $(D_i)_i$ 收缩，中途各次用以该下标控制的块对角算子。保留的其他指标只张乘恒等并交换位置。列与行范数均至多 $\sqrt B$，块对角范数至多 $A$。这一操作也适用于交叉排列的块。

令 $Q$ 为槽数，$S=\sum_{i=1}^Q P_i^2$，$R=\sum_i P_i$。先用 (4) 处理 $Y=S,D_i=P_i^2$。有 $A=b^2,\ B\le b^2\|S\|$。互异下标的和 $M_{\ne}$ 可由集合分拆容斥写为
$$
 M_{\ne}=Y^k+\sum_{\pi\ne\mathrm{disc}}
 \left[\prod_{C\in\pi}(-1)^{|C|-1}(|C|-1)!\right] M_\pi .
$$
这里 $\mathrm{disc}$ 为全单元素分拆。公式也可把每个分拆拆成置换的循环型，各同值指标块上的符号和仅当无重复时非零。由 (3) 及 (4)，
$$
 \|S\|^k\le Q^k c b^k+
 \sum_{\pi\ne\mathrm{disc}}|\mu(\pi)|\,
       \|S\|^{|\pi|} b^{2(k-|\pi|)}.
$$
若 $\|S\|>2k! b^2$，右端第二项至多左端的一半，因 $\sum_\pi|\mu(\pi)|=k!$。所以
$$
 \|S\|\le C_k(b^2+Q b c^{1/k}).
$$
再取 $Y=R,D_i=P_i$。有 $A=b,\ B=\|S\|$。每个非全单元素分拆的 (4) 上界至多 $\|R\|^a b_*^{k-a}$，其中 $a\le k-2$ 且 $b_*=\max(b,\sqrt{\|S\|})$。互异项至多 $Q^k c$。如上区分 $\|R\|\le 2k! b_*$ 和其余情形，得
$$
 \boxed{\ \|R\|\le C_k(b+Q c^{1/k}).\ }                         \tag{5}
$$
全过程不需任意两个 $P_i$ 交换。即使槽数小于 $k$，互异项为空，容斥仍有效。

## 4. 矩界

将 $\mathcal L_G$ 视为高斯乘法算子，系数 $D_{ai}=e_a\otimes T_i$，$a$ 为输出列。按正交 Hermite 层分成产生部分 $C$ 与湮灭部分 $A$。在复情形用正负标签基，有 $C=\sum D_{ai} a_{ai,+}^*$ 与 $A=\sum D_{ai} a_{ai,-}$。实情形去掉正负号即可。由交换关系，$Q$ 层
$$
 \|C^* C-mM\|\le Q,\qquad
 \|A A^*\|\le b+C_k(b+Q c^{1/k}).
$$
第一式的校正是 $Q$ 个单槽作用之和，行 $aj$、列 $bi$ 的块为 $\delta_{ab}T_i^*T_j$，算子范数至多一。第二式的零阶块为 $I_m\otimes\sum_i T_iT_i^*$，其余是 $Q$ 个 $P_i$ 之和，故用 (5)。在至多 $2s$ 层，$C$ 的范数至多 $\sqrt{m+2s}$，$A$ 的范数由前 $2s-1$ 层的 $AA^*$ 控制。$C^*$ 与 $A^*$ 分别降、升一层，因此 $Z$ 映到至多 $2s+2$ 层的范数上界是 (1) 方括号，允许增大 $C_k$。从第零层的 $d$ 个基向量开始各乘 $Z$ 共 $s$ 次，平方后求和得到 (1)。

**审查边界。** 式 (3) 是对共用输出、互异输入槽的偏转置论证。交换标签在取偏转置之前已整体分离。将列标签纳入 $\Gamma$ 后用同一范数界一般不成立。本结论没有改变高块 $H$ 的估计，也没有对 $L$ 与 $H$ 间的协方差实验给出一般逆向替换。
