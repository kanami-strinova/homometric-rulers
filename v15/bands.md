# 大重数且两条一般判据都失效的一族检验表

2026 年 12 月 17 日。以下是对 [v13 稀疏构造](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v13/sparse-lift.md) 的参数扩展。使用已公布的选频和频带不等式。该例特意超出 [v14](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 谱门槛及 [本轮小半径判据](criterion.md)，用另一条方法得到全部同差实现上的确切量级。它不能推出最坏表的上界。

## 1. 陈述

取 $d=j^8,\ n=j^3,\ a=0,\ r=1$，$j$ 为充分大整数。设整数 $\rho$ 满足
$$
 \rho/j^3\longrightarrow\infty,\qquad
 \rho\le j^4/\log j .
$$
例如 $\rho=\lfloor j^{13/4}\rfloor$。令 $q=\lfloor(\log j)/20\rfloor$，$K=\lceil q^{5/2}\rceil$，$L=\log(2K)$，
$$
 U=\lfloor n\rho q^{1/4}/K\rfloor.
$$
存在点数 $p\asymp j^7,\ p\le j^7$ 的完整同差非镜像尺对 $A,B$。在 $K$ 条互不相交、各含 $4U+1$ 个整数的距离带上，重数恰为 $2\rho$ 或 $3\rho$。在整张表的所有实现 $S$ 上，
$$
 G\asymp d,\qquad \mathcal M_S\asymp d/\log j,\qquad
 \max_{S,S'}\mathcal M_S/\mathcal M_{S'}\asymp1.                     \tag{1}
$$
$G$ 是 [逐距离预算](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v7/upper.md) 的式 (2)。同时，$A,B$ 的 $u_S/n$ 均趋于无穷，这里的 $u_S$ 是 v14 的谱量。不存在满足 [新判据](criterion.md) 式 (1) 的分割。这个结果说明，两个判据都失败并不意味着风险比能达到对数。

## 2. 构造与核算

按 [v11 选频](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v11/all-coefficients.md) 选择 $K$ 个 $b_i\in[1,\lceil e^{12q}\rceil]$。沿用 v13 粗网格
$$
 H=\lfloor d/(4U)\rfloor-1,\quad D=\lfloor 2H/3\rfloor,\quad
 e_i=D+16K^2 b_i,\quad x=\lfloor H/4\rfloor.
$$
此处 $KU=o(j^7)$、$U\gg j^5$、$H\gg j$，故 $K^2e^{12q}=o(H)$，$K^{21}=o(H)$ 且 $\log H=o(K^{13})$。粗网格证明不变，每个禁差 $e_i,e_i+1$ 仅有从 $x$ 出发的指定代表，尾块可能引入禁差的起点已排除。其他粗差 $0\le v<H$ 的普通代表数至少 $c(H-v)/K^2$。中部含 $\gtrsim H$ 个普通位置。

在普通位置附加 $4R$，$R\subset[0,U-1]$ 完整且
$$
 cU/j\le |R|\le U/(10j),\qquad
 \sum_{b=0}^{U-1}1/m_b(R)\lesssim j^2\log d .
$$
用含端点的 $O(\sqrt U)$ 点基础尺，再独立以 $1/(40j)$ 的概率纳入每个整数。每个正差 $b$ 有至少 $(U-b)/2$ 对彼此不交。当 $U-b\ge Cj^2\log d$ 时，二项下尾和并集给出 $m_b(R)\gtrsim(U-b)/j^2$，其余差用完整性。点数浓缩给所需区间。

粗位置 $v$ 从 $4Uv$ 开始，每个低位都乘四。首块放满 $[0,U-1]$，尾块按 v13 延伸到 $d-4$。特殊位置 $x$ 放低位 $[0,\rho-1]$。每对 $x+e_i,x+e_i+1$ **两块都放满** $[0,U-1]$。这与旧版只在第二块留零点的选择不同，避免带尾重数降为常数。记基点集合为 $P$，取
$$
 A=P+\{0,1,3\},\qquad B=P+\{0,2,3\}.
$$
基点间距至少四。两掩码有相同有向差重数，故同差，且
$$
 c j^7\le p\le 3\big(HU/(10j)+(2K+4)U+\rho\big)<j^7 .
$$

令 $E_i=4Ue_i+[0,4U]$（整数），$E=\bigcup E_i$。对 $0\le b\le U$，基点差 $4(Ue_i+b)$ 的每个左端低位 $s\in[0,\rho-1]$ 都有唯一右端低位 $b+s$，在两块合并后的 $[0,2U-1]$ 内。故基点重数恰为 $\rho$。掩码差为零有三个代表，差为 $\pm1,\pm2,\pm3$ 各一个，故
$$
 m_h=\begin{cases}3\rho&4\mid h,\\2\rho&4\nmid h,\end{cases}
 \qquad h\in E .
$$
带首的代表左、右端分别位于 $d(1/4+o(1)),d(11/12+o(1))$，反射后左端将位于 $d(1/12+o(1))$，故两尺非镜像。两尺不同还可看是否含标记一。

带外覆盖只用首尾和普通块。按 [v13 变重数稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v13/review-variable.md) 第 3 节的进位论证，若粗差不是禁差直接使用对应普通对。禁差 $e_i+1$ 越过带尾时使用下一粗差和负低位差，余数不足四时再用掩码负差。最后由首尾补足 $h\ge4UH$。于是带外每个距离均有代表，且
$$
 S_0=\sum_{h\notin E}m_h^{-1}\lesssim K^2 j^2(\log d)^2+\log U
 =o\big(U/(\rho\log d)\big).                                      \tag{2}
$$

## 3. 风险

因各带在 $[7d/12,3d/4]$ 内，且 $\sum_E1/(nm_h)\asymp KU/(n\rho)\asymp q^{1/4}$，逐距离预算可在此用满，$G\asymp d$。

上界使用 [v13 频带风险稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v13/review-lift-risk.md) 第 2–3 节的选频估计。为明确其使用条件，令 $Z$ 为给定试验观测后两份条件独立后验样本之半差，先验任取有限支撑。固定 $v$ 的线性形式有尾界
$$
 \Pr(|v^\top Z|\ge t)\le 2\exp\{-c n t^2/\textstyle\sum_h v_h^2/m_h\}
$$
见 [v13 主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v13/sparse-lift.md) 式 (5)，常数变化不影响下文。取 $p_i=4Ue_i$，令 $P_i(\theta)=\sum_{b=0}^{4U}(1-(p_i+b)/d)Z_{p_i+b}e^{ib\theta}$。对固定角度用上述尾界分别控制实部和虚部并对带取最大，有
$$
 E\max_i|P_i(\theta)|^2\lesssim UL/(n\rho).
$$
将带外项作 v13 的平滑截取，以 $8d$ 点插值和尾界得到噪声上确界平方期望 $\lesssim S_0\log d/n=o(U/(n\rho))$。因 $\|T(Z)\|\le1$，载波间隔单位 $64UK^2>12U$，按 v13 的低频插值和 v11 的选频引理，在每个角度得到
$$
 \sum_i |P_i|^2\lesssim M\max_i|P_i|+M^2/q
$$
其中 $M$ 为绝对常数加带外噪声上确界的固定倍数，$EM^2=O(1)$。这是把最大的 $q$ 个实部或虚部按一范数控制、其余按二范数控制的结果。积分并用 Parseval，带上权重 $1-h/d$ 有固定正下界。带外总平方期望至多 $CS_0/n$。由后验半差恒等式和有限先验极小极大对偶得
$$
 \mathcal M_S/d\lesssim \sqrt{UL/(n\rho)}+1/q+S_0/n\lesssim1/q ,
$$
因为 $q^{1/4}L/K=o(q^{-2})$。如需从半径一的正定开集过渡，可先在各有限子集上使用共同的有界决策球，再用以标准高斯样本分布为支配测度的决策函数弱星紧性。每个真值的风险是非负权平方积分加仿射项，可由有界线性测试的上确界表示，故弱星下半连续。

下界不需要分窗编码。只在 $E$ 上独立放符号乘 $\epsilon/\sqrt{|E|\log d}$。由 $2d$ 阶循环嵌入和有界独立和尾界，除去至多 $1/16$ 的符号，位移的算子范数至多 $1/2$。坏点改为中心。翻转一位时好边的 $n$ 样本相对熵至多
$$
 C\epsilon^2 n\rho/(KU\log d)\lesssim\epsilon^2 q^{-5/4}.
$$
对每一位至少 $7/8$ 的边两端均好，逐位检验并用带上 $\omega_h\gtrsim d$，得 $\mathcal M_S\gtrsim d/\log d$。这些风险论证只读取重数表，故对每一个同差实现成立。

## 4. 何以越过两个门槛

所有带内重数均满足 $m_h/n\to\infty$，在 [小半径判据](criterion.md) 中只能进 $I$，但 $S_I\gtrsim KU/\rho\asymp n q^{1/4}$。故固定常数下该条件失败。

对构造的 A、B，带上 $h>d/2$，各滞后指示阵的平方是端点上的对角矩阵。固定 $x$ 位置的一个掩码副本，共 $\rho$ 个点。每个点在每条带均有 $U+1$ 个相同掩码低位的右端点，权重都为 $1/(6\rho)$。因此 $N_S$ 在半正定序上支配一个至少 $\rho$ 个对角元为 $K(U+1)/(6\rho)$ 的非负对角阵。由极小极大原理
$$
 u_S\ge\min\{\rho,K(U+1)/(6\rho)\}\gg n
$$
此处最后记号表示与 $n$ 的比值趋于无穷。故 v14 的谱条件也失败。结论 (1) 依赖频带结构，不可外推为整个预算的最大值。

[有限计数核对](check-bands.py) 验证带内重数、非镜像、完整覆盖和对角贡献，几何缩尺只验证整数结构。
