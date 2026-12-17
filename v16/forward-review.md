# v15 正向比较的独立核算

2026 年 12 月 17 日。核对公开标签 v15 的 [总体稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md)（文件 SHA-256 前 12 位 A1BF0ED19E8C）、[迭代稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global-A-iterated.md)（F9C31DCCBEE5）和[混合导数稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/shape-mixed.md)（64422D080C07）。先从这些证明和所引核、支撑、Hermite 公式重建，再对照已有审查。本文为 AI 交叉核算。未做端到端形式化，未审查全局逆向及查新。

**结论。** 未发现推翻总体稿第一行或迭代稿正向结论的实质错误。$d=j^8,n=j^3$ 的两步推论成立。以下核算不依赖后续的[三次方端点稿](fwd-cubic.md)，也不以该新稿成立为前提。实际发表时建议将第 5 节的全锥论证补入正文，避免误解设计平均与真实样本的角色。

## 1. 先检查完整尺的行与滞后计数

引入按点分割 $H=\{i:w_i>c n\}$、$L=H^c$，按滞后分割 $J=\{h:2m_h(H)\ge m_h\}$、$I=J^c$。$w_i$ 在原尺上计算，正滞后从两个起点方向计入两次，零滞后的 $p$ 个对角元各贡献 $1/p$。于是 $\sum_i w_i=2d-1$。对 $h\in I$，每个非 $H\!-\!H$ 无向对算两个有向元素，其中至少一个在 $L$ 行，故 $A(z)=(D(z))_{L,S}$ 满足 $\|A(z_I)\|_F^2\ge\|z_I\|^2/4$。若 $h=0$，直接对角计数的下界是 $1/2$。高块从 $H$ 读取 $J$ 的放大倍数最多 $\sqrt2$。相等时归入 $J$ 合法，空集略去。

总体稿的 $P=\{h:m_h(H)>n/r^2\}$ 遍历全部距离。读全尺与读高块两个版本都成立，因为
$$
 \sum_{h\in P}\frac{m_h(H)}{m_h}
 \le |P|\le\frac{r^2}{n}\frac{|H|(|H|+1)}2
 \le C\frac{d^2r^2}{n^3}=O(n^2).
$$
最后使用 $dr\lesssim n^{5/2}$。完整位移第一列的平方和至多 $r^2$，未取部分在高块上的 Frobenius 平方至多 $2n$。单样本任意 Frobenius 单位方向的二次型方差至多 $2\cdot3^2$，加权投影向量的协方差 $V$ 有迹 $O(n^2)$ 且范数至多 $18$。中心化二次型的四阶矩至多方差平方的 15 倍，可在白化本征基中由独立 $g_i^2-1$ 展开得到。故 $N=\lfloor n/3\rfloor$ 份平均向量 $\bar Z$ 满足
$$
 \operatorname{Var}\|\bar Z\|^2
 =\frac{\mathbb E\|Z\|^4-(\operatorname{tr}V)^2+2(N-1)\operatorname{tr}(V^2)}{N^3}
 =O(n).
$$
结合均值平方 $O(n)$、Chebyshev 和 Frobenius 投影不增距得到总体稿 (4)。此时先固定已知投影 $W$，再把末组协方差相对 $C+W$ 展开。真协方差正定足够。没有用 $C+W$ 本身正定。坏预备输入上只使用输出球的直径界，实际决策无需识别成功事件。

## 2. 低行矩形设计与混合输入

按 [v14 Hermite 稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md) 的 $T_i z=A(z)e_i$ 重新计算，$\sum T_i^*T_i\preceq I$，$\|\sum T_iT_i^*\|\le b_o$，而 $(\operatorname{tr} T_i^*T_j)_{ij}\preceq b_i I$。对 $K_{ji}=T_iT_j^*$，$\|K\|\le b_o$，$\|\operatorname{Tr}_{\rm out} K^2\|\le b_i$。两个不同槽的乘积经交换输出次序可写成 $\sum D_a\otimes D_a^*$，$D_a=(\langle e_a|\otimes I)K$。先列后行得上界 $\|\sum D_aD_a^*\|\le b_i$。标签交换仅为酉因子。中心化 Gram 在前 $q$ 层的范数至多
$$
 q+u+2\sqrt{(m+q+2)u},\qquad u=2b_o+(q+2)\sqrt{b_i}.
$$
这只对有限层成立。以 $q=2s,\ s=\lceil8\log(4d)\rceil$ 代入并反复作用于常数层得到总体稿 (6)。对辅助的实高斯版本也成立，只需去掉正负标签。若要由复高斯直接推实高斯的设计范数上界，也可先对实 $z$ 读实部再用实矩阵算子的复化。

特殊列集大小至多 $2d\log^2(4d)/(c'n^2)$。在主稿条件下取足够大的样本门槛常数；在迭代稿条件下它是 $O(n^{1-\varepsilon}\log^2 n)$。前者可压至 $m/4096$，后者为 $o(m)$。取特殊列设计的右核正交基 $Q$ 后，独立高斯块乘 $Q$ 仍为标准复高斯。两个 Gram 上界可直接并集，毋须独立。写 $A=[A_0,A_1]$，$v=\|A G\|_F/\sqrt m$，$\|z_I\|=1$，得到
$$
 \|A_0\|_F^2\le2v^2+\epsilon,\quad
 \|A_1\|_F^2\le4(v^2+\|A_0\|_F^2+\epsilon),\quad
 1/4\le 14v^2+9\epsilon.
$$
这一步用辅助矩阵按输出行压缩。真实样本仍读取全尺，否则相应似然恒等式的右侧没有依据。

低行的多项式先固定 $J$ 的实输入及另加的独立虚部。与有界左逆组合后以 $w\mapsto P(w-H_G\widetilde Y,\widetilde Y)$ 消去 $J$。其随机误差向量是 $(\xi-H_Ge,e)$。即使 $H_G$ 为复矩阵，条件于设计后这仍是圆对称复高斯，前提是给 $J$ 的实噪声补**同方差**独立虚部。协方差是实部方差的两倍，选总平移噪声时须吸收此因子。向量输出先转为实部并投影到目标球，然后才在给定低行样本和虚部时替换 $J$ 输入。低行步骤给出的是平移决策的平方风险界，未产生独立高斯数据。

## 3. 迭代的常数与设计集合

正向迭代只需 $\varepsilon>0$ 固定。样本开销至多 $n(2/5+1/8+1/8+1/3)=59n/60$。当局部重数阈值改成 $n$，$\|(I-\Pi)Z\|_F^2\le2nr^2\le2n$ 仍成立。$p_0\le C n^{2-\varepsilon}$ 给 $b\le C n^{1-\varepsilon}$。可在滞后方向不足 $p_0$ 个时把设计附加零系数至原维数，Hermite 估计的对数仍是 $O(\log n)$。

对标准复高斯设计 $G$ 和固定复矩阵 $S$，逐方向用
$\mathbb E|g^*B_hSg-\operatorname{tr} B_hS|^2=\|B_hS\|_F^2$
得到迭代稿 (3) 的第一式。用独立副本取差，正交旋转后两项各条件于不带星的高斯。投影坐标协方差范数至多 $\|\mathcal L_{SU}\|^2/m^2$，补独立各向同性噪声后再用高斯级数的矩估计，即得其第二式。实预备样本同理，额外的左右协方差平方根范数至多 $\sqrt3$。没有把随机的递推输入视作独立高斯，只在条件于过去后使用这些式子。

预备样本修正项 $A=Y'-Y$ 必须原样保留，不能擅自再投影到滞后子空间。$\Pi$ 未必算子范数收缩。真实点递推恰为 $W_i=A+\Pi Z+E_{G_i}(Z-W_{i-1})$。对更早输入的变分在 $\mathcal E$ 中，递推算子按局部归一化滞后坐标表示为 $I-\mathcal L_G^*\mathcal L_G/m$，在设计集上的范数至多三。由过去的成功条件和 Markov 概率，能在概率至少一半的集合同时控制每步中心的算子误差和 Frobenius 误差。迭代次数 $a=\lceil1/\varepsilon-1\rceil$ 给末项量级 $O(n^{2-(a+1)\varepsilon})\le O(n)$，常数依赖固定 $a$。在新检验点取 $\varepsilon=1/3$ 时两步指数为 $4/3,1$。

实际多项式只在可观测模型决定的设计集 $\mathcal D$ 平均。依赖真实 $Z$ 的集合 $\mathcal B$ 只用于分析。固定 $G^0\in\mathcal B$，改变第 $i$ 组设计的差项分为 $\Pi(S_i^0\Delta_i G_i^*)$ 与 $\Pi(S_i^0G_i^0\Delta_i^*)$。第一项由 $\|S_i^0\|\|\mathcal L_{G_i}\|\|\Delta_i\|_F$ 控制，第二项由 $\|\mathcal L_{S_i^0G_i^0}\|\|\Delta_i\|_F$ 控制。连同前一步中心差作用的范数上界，得 $D_G\le C_a n^{-1/2}\operatorname{dist}(G,\mathcal B)$。标准复高斯的实坐标方差为 $1/2$，故半概率集合的距离尾界为 $e^{-t^2}$。任取 $0<\beta<C_a^{-2}$，式 (10) 左侧至多 $2/(1-\beta C_a^2)$。

## 4. 混合导数、截断与无界中心

核对 [Schur 支撑稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/schur-support.md) 的有限行列式证明。长度限制等价于中间指标集保留全部 $r-m$ 个最低位置。Cauchy–Binet 后剩 $m$ 个单位列，故非零必须保留基准最高 $m$ 个位置。Durfee 长度为 $D$ 的终分拆在基准中有 $D$ 个空位，依次为 $r-1-(\lambda'_j-j)$。所以每个对角钩的腿长至少 $m$。本次审查只需这个必要条件及路径总数给出的 $|c_\lambda|\le 2^h$，不用系数的精确大小。

对 $F(Y)=\exp(s y(Y))$ 按次数检验筛选核恒等式。零次项还原 $F(Z)$，其余项在 $X=Z-W$ 的固定槽和 $u,v$ 的自由槽展开，$\ell+a+b=h,\ j=a+b+s',\ k=\ell+j$。自由 $v$ 有两种来源，系数是
$$
 (-1)^a c_\lambda\frac{k!}{\ell!a!b!s'!}.
$$
这两个来源在最后同组对称化，不需要额外乘 $\binom{b+s'}b$。在 $h$ 个行指标的中心投影与前 $\ell$ 个行指标的中心投影之间，限制分枝只支持 $\mu\subseteq\lambda$。若 $X=X_0+R$，先微分再在固定槽分成 $\ell_0,\ell_1$，只对 $X_0$ 槽插入分拆。这样没有对最近点映射求导。令 $D$ 此处改指 $r(\lambda)$，则
$$
 \|\Pi_\mu X_0^{\otimes\ell_0}\|^2=f^\mu s_\mu(X_0^*X_0),
 \quad f^\mu\le(2D)^{\ell_0},\qquad
 s_\mu(X_0^*X_0)\le (2A^2)^{\ell_0}e^{2BnD/A^2}.
$$
最后一步将图按前 $D$ 行和其余不超过 $D$ 列放宽各段之间的约束。按 $(2A^2)^{-1}$ 代入每段的生成函数，取 $\|X_0\|\le A,\ \|X_0\|_F^2\le Bn$。$nD\le64k$、$j!/k!\le1/(\ell_0!\ell_1!)$ 使每个加权项至多
$$
 D_{\rm risk}(C/\sigma)^k
 \frac{(\sqrt n\|R\|_F)^{\ell_1}}{\sqrt{\ell_1!}}
 \le D_{\rm risk}\left[\frac{C(1+\beta^{-1/2})}{\sigma}\right]^k
 e^{\beta n\|R\|_F^2/2}.
$$
这里 $D_{\rm risk}$ 为原规则平方风险的平方根，$C$ 允许依赖固定的导数权重、半径。全部分拆与槽配置不超过 $C'^k$，几何求和从 $k>\lfloor n/64\rfloor$ 起，得到原式 (11)。导数界只在实真值 $Z$ 使用，$W$ 可为任意复中心。

实际截断在零点。$F$ 的 $k$ 次项进入联合展开时对筛选槽和其余槽分别产生三、两种选择，绝对组合数之和 $5^k$。按固定槽范数控制得到 (M8)。利用
$$
 R_0^2 \le 2(\sqrt{p_0}+C_a\sqrt n)^2+2D_G^2
$$
先取 $L>4/\beta$ 再令 $5\sqrt L/\sigma<1$，截断尾部对设计平方可积且对真值一致收敛。增长的维数常数只参与选择截断次数。先做紧集多项式极限再取加权导数范数，不能在任意维数上把 Cauchy 的维数因子当绝对常数。

## 5. 多组反演与未知参数

末组限制到对称矩阵时，$B^{\otimes j}$ 变成 $(\operatorname{sym} B)^{\otimes j}$，秩上界最多翻倍。用 [Schur 核稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/schur-kernel.md) 的 Bartlett 计算，实 $N_*$ 份样本的 $j$ 阶核在对称分拆 $\mu$ 上的值为
$$
 (2^j j!)^{-1}\prod_{(i,t)\in\mu}(N_*+2t-i-1).
$$
当 $\ell(\mu)\le 2\lfloor n/64\rfloor$，每格不小于 $N_*-2\lfloor n/64\rfloor+1\ge c n$，所以允许投影 $P_*$ 满足 $P_*\preceq j!(C/n)^jK_j^*$。这里用实 Wishart 的 $N_*/2$ 指数。即便对 $W$ 做任意微分，末组 $Z$ 方向的行数限制仍保留，因为可在固定 $W$ 时先限制到允许块，再对相应系数函数微分。没有把行数限制强加到 $W$ 端。

前组用各独立设计 $G_i$ 的直和 $\mathcal B_G$。联合似然核是行列式核之积。逐总次数极化，前后两组任意纠缠测试张量 $v$ 有
$$
 \mathbb E\|(\mathcal B_G^{\otimes u}\otimes P_*)v\|^2
 =u!\langle v,(K_u\otimes P_*)v\rangle .
$$
等式先对实张量成立，设计分布在复共轭下不变，故算子期望实对称，等式延拓到复张量。取设计条件集至多多付二倍。后接前组导数映射的代价 $(C_a/\sqrt n)^u$，设计积分用 Cauchy 后恰给原式 (13) 的 $u!j!$ 权重。每组白化合同与相应的核交换，平方代价每阶至多九。奇异核只在其像空间用伪逆；上式使导数自动消除核的零空间。

所有真值及固定单位点反演产生同一全锥多项式的无偏散布矩阵规则。差乘单位点散布矩阵律是指数矩在零邻域存在的有限测度，联合 Laplace 变换在该邻域为零，故差几乎处处为零。这里只需互相绝对连续的正定样本律，不要求散布矩阵可逆。单位点的取值可以完全在原子模型之外，此时要对 (12) 的**全锥多项式**用 (13) 检查像空间条件。因为该条件对任意 $M_i,M_*$ 都成立，虽风险小量仅在真值处成立，仍可固定单位点构造。实际规则不读取未知真值。

## 6. 对照和建议

与已发布的 [正向审查](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/audit-global-A.md)、[迭代审查](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/audit-iterated.md) 结论一致。建议正式稿把矩阵 $C$ 的使用和高块修正 $A$ 的输入分开写，把高块的全称距离集和低行实际保留的完整样本明确写出。总体稿第 4 节陈述的是基础证明的门槛，应在正文提醒读者后续迭代已经降低正向门槛。若直接引用粗略次数上界，建议在 [矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 中注明 $s=\lfloor N/2\rfloor\ge n/8-1/2$ 对整数 $N\ge n/4$ 成立，故分母下界足够。未发现由这些细节导致的实质反例。
