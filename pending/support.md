# 信息约束与有限支撑下的最坏风险

2026 年 12 月 18 日 · 独立查新与审稿综合意见 · 公开研究草稿

审查对象为 [GitHub 公开稿 f12dff6](https://github.com/kanami-strinova/homometric-rulers/blob/f12dff652d42f4e48e297cc2d8c3fc6e91021c5d/pending/information-curve.md)。本报告第 3–4 节给出的加强是在这次推送后得到的数学草案。本页单列其证明与适用范围。

**研究范围。** 已核原文没有找到直接涵盖命题 1 的结果。最有价值的是在同样的 $n$ 份观测下，对所有完整尺用共同的局部高斯问题夹住两条最坏风险曲线。下文给出有限支撑约束的补充论证。

## 1. 已有工作把创新范围压缩到了哪里

| 已有主张 | 可复核的文献 | 本文需要多证明的一步 |
|---|---|---|
| 重数、覆盖系数、逐滞后估计，稀疏布局下的谱损失 | [Eldar 等，定义 4.1](https://arxiv.org/pdf/1905.05643#page=14)和 [Cheng、Chen，定理 5.8](https://arxiv.org/pdf/2606.11110#page=15) | 在局部 Toeplitz 算子球上，以完整矩阵的平方 Frobenius 误差为目标，对带信息约束的先验作最坏情形比较。 |
| 最大化条件互信息的先验，预测密度的 KL 风险 | [Komaki，定理 2](https://arxiv.org/pdf/1009.5072#page=8) | 将互信息作为上限，优化的是用全部数据估计参数时的平方误差。 |
| 高斯平移的互信息与估计误差关系，条件互信息控制学习风险 | [Guo、Shamai、Verdú，定理 2](https://arxiv.org/pdf/cs/0412108#page=3)和 [Xu、Raginsky，定理 4](https://arxiv.org/pdf/2012.14868#page=11) | 未知量在协方差中。需要同时有均匀上界和总信息可控的配套下界。 |
| 有界高斯均值问题中最不利先验的支撑复杂度 | [Barletta、Dytso](https://arxiv.org/abs/2610.21726) | 讨论达到固定比例最坏风险所需的候选协方差数目，允许样本量、维数、传感器数共同变化。 |
| 光滑谱模型与白噪声的渐近等价，凸约束高斯均值的局部几何 | [Golubev 等，定理 1.1–1.2](https://arxiv.org/pdf/0903.1314#page=3)和 [Neykov，定理 2.11](https://arxiv.org/pdf/2201.07329#page=11) | 需要非渐近、可有异质目标权重的风险比较，且要说明高斯平移问题如何从稀疏协方差观测得到。这里没有 Le Cam 实验等价结论。 |

有一个便于审稿人追问的基准。若允许总信息一端少用 $\lfloor n/8\rfloor$ 个样本，条件独立同分布与先验混合就能给出预算转换，见[审稿说明第 2 节](../reviewed/curve-review.md#referee)。因此要把同样本数、同一局部高斯基准、常数不依赖维数三项一起写清。与[本项目上一次信息判据](https://github.com/kanami-strinova/homometric-rulers/blob/v19/pending/information.md)相比，这次给分母也加上了更严格的总信息上限。

## 2. 四个应当写在摘要或定理旁的限制

1. 上下两端可以分别选择先验。固定某个先验时的风险排序仍然可能不同。
2. $J$ 是观测提供的信息量上限，单位为纳特。$n^2$ 是证明所用的 Frobenius 半径范围，尚无必要性结果。对全部先验取上确界的对数缺口仍然存在。
3. 命题 1 依赖[矩阵球的两条替换引理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/matrix-ball.md)，且这些引理依赖更早的分拆、似然核和导数控制。本轮核了使用条件，没有逐行重证整条依赖。正式稿必须让审稿人能够独立核查。
4. 另有[不依赖矩阵球的论证](../reviewed/curve-review.md#toeplitz)，适合写成可独立阅读的小节。已有的数值核验覆盖整数布局和矩阵恒等式，没有直接求出最坏风险。

## 3. 查新时提出的较强版本，候选真值数可直接计数

用公开稿符号。记 $F_L^{\rm size}(J)$ 为对所有满足 $\log|\operatorname{supp}\pi|\le J$ 的有限合法先验取贝叶斯风险的上确界。若接受公开稿调用的矩阵球引理，对充分大 $n$ 和 $\log 2\le J\le n^2$，可以把命题 1 加强为
$$
 \boxed{\quad cG_J/\beta\le F_L^{\rm size}(J)
 \le F_L^{\rm all}(J)\le F_L^{\rm inc}(J)\le C G_J .\quad}
$$
对 $J<\log 2$ 只允许一个点，第一条下界一般不成立。中间两项来自熵上界和链式法则。只需新证最左端。

**统一控制每个真值的损失半径。** 取 $u=\min(1,J)$，令 $b=\sup_{x\in K_u}\|x\|_w$。平移实验中正负四分之一倍极大点给出 $b^2\lesssim G_J$，因为二点 KL 至多 $1/8$。缩放给出
$$
 \sup_{x\in K_J}\|x\|_w^2\le (J/u)b^2\lesssim (1+J)G_J .
$$

**截取乘积先验。** 沿用公开稿第 3 节的独立余数组 $z_g$、中心 $T_*$ 与缩放 $\theta=\alpha H^{-3/2}$。令 $B=(T_*)_{LL}$，定义每组相对白化位移和待估目标
$$
 A_g=\theta B^{-1/2}D_L(z_g)B^{-1/2},\qquad t_g=\theta E(z_g).
$$
逐组和任意组子集 $I$ 分别有
$$
 \begin{aligned}
 \|A_g\|_F^2&\le C_1\alpha^2 J/n,&
 \mathbb E\|\sum_{g\in I}A_g\|_F^2&\le C_1\alpha^2 J/n,\\
 \|t_g\|_F^2&\le C_1\theta^2(1+J)G_J,&
 \mathbb E\|\sum_{g\in I}t_g\|_F^2&\le C_1\theta^2(1+J)G_J.
 \end{aligned}
$$
白化用原式 (5)–(6) 和独立居中。目标用组间正交及各边缘均来自同一个原先验。

记右侧两个上限为 $a_1^2,a_2^2$。保留事件 $\mathcal E$ 为两个全和的范数分别不超过 $8a_1,8a_2$。对每个固定组 $g$，其他组的两个和分别不超过 $4a_1,4a_2$ 的概率至少 $7/8$。在这些其他组取值上，当前组的全部取值都在 $\mathcal E$ 中。因此在以 $\mathbf1_{\mathcal E}$ 加权的未归一化风险里，分别对每个目标块重复原稿揭示其余组的证明，至少保留原下界的 $7/8$。这些好事件分别用于相应损失项，无需同时发生。归一化后下界仍为 $c_2\theta^2G_J$。条件先验记作 $\nu$。

**用有限个真值逼近。** 相对中心高斯样本律 $P_*$ 记似然为 $L_x$，$A=\sum_g A_g$。由原稿的整体正定性估计，$\|A\|\le1/3$。逐个特征值高斯积分给出
$$
 \mathbb E_* L_x^2=\det(I-A^2)^{-n/2}
 \le\exp(Cn\|A\|_F^2)\le\exp(C_3\alpha^2 J).
$$
取小固定 $\alpha$ 使 $C_3\alpha^2\le1/2$，仍符合原替换引理。

从 $\nu$ 独立抽 $M=\lfloor e^J\rfloor$ 个参数，记等权经验先验为 $\widehat\nu$。目标为 $t_x=\sum_gt_g$，半径 $R=8a_2$。将任意输出 $f$ 投到半径 $R$ 的球不增加损失。对先验 $\xi$，风险积分只涉及三个量
$$
 p_\xi=\mathbb E_\xi L_x,\quad m_\xi=\mathbb E_\xi[t_x L_x],\quad
 q_\xi=\mathbb E_\xi[\|t_x\|_F^2 L_x] .
$$
具体地，风险是 $\int(\|f\|_F^2 p_\xi-2\langle f,m_\xi\rangle+q_\xi)\,dP_*$。经验均值减原均值的期望 $L^1(P_*)$ 误差，分别至多
$$
 (1,R,R^2)\,\exp(C_3\alpha^2 J/2)/\sqrt M.
$$
向量项用 Hilbert 空间的均方恒等式，再用 Cauchy–Schwarz。因此在所有投影后的规则上一致的风险差上确界的期望至多 $4R^2\exp(C_3\alpha^2 J/2)/\sqrt M$。这也控制两个最优值的差。由 $M\ge e^J/2$，误差是 $O(\theta^2(1+J)G_J e^{-J/4})$。对超过固定常数 $J_0$ 的 $J$，存在一次抽取，使经验先验保留至少一半的条件先验下界。重复抽中同一真值只会减少支撑点数。

**较小的预算。** 对 $\log 2\le J\le J_0$，记
$U(t)=\max_h w_h\min(t/n,c_h r^2)$。在 $K_J$ 上，把 $c_hr^2<J/n$ 的坐标用首列界估计，剩余部分用欧氏半径，得 $G_J\le2U(J)$。取使 $U(u)$ 最大的单一距离，绕 $T_*$ 在这个坐标上作正负扰动，幅度为 $c\min(\sqrt{u/(n\beta)},r\sqrt{c_h})$。式 (6) 控制白化，翻转的 KL 为 $O(c^2u)$，两点合法。两点检验给风险 $\gtrsim U(u)/\beta$，再用 $U(J)\le(J/u)U(u)$ 即得。这里可用两点，正是需要 $J\ge\log2$ 的地方。

## 4. 覆盖均匀时的完整支撑数结论

若 $m_h\ge c'(d-h)p^2/d^2$ 对所有距离成立，记 $W=d^2/p^2$。对 $n\ge8,J\ge\log2$，不依赖矩阵球引理就有
$$
 F_L^{\rm size}(J)\asymp_{c'} F_L^{\rm all}(J)
 \asymp_{c'} F_L^{\rm inc}(J)
 \asymp_{c'}\min\{dr^2,W\min(d,J)/n\}.
$$
上界直接用公开稿式 (7)。下界将原稿保留的 $m\ge d/16$ 个循环投影尽量均匀分成 $k=\min(m,\lfloor J/\log 2\rfloor)$ 组。每组内先用独立符号二阶矩平均选定一组不增加白化平方范数总和的固定符号，每组再使用一个随机比特，取 $\lambda^2=c\min(r^2,Wk/(dn))$。组间正交且翻组 KL 有统一小常数上界。详见[带符号投影分块证明](../reviewed/curve-review.md#information)。这给出 $2^k\le e^J$ 个支撑点，且下界仍是 $d\lambda^2$ 阶。

记 $N_\eta$ 为达到 $\eta\mathcal M_L$ 所需的最少先验支撑点数。在上述覆盖条件下，对足够小、固定的 $\eta>0$，
$$
 \log N_\eta\asymp_{c',\eta}\max\{1,\min(d,np^2r^2/d)\}.
$$
下界用公开稿式 (8) 与信息不超过先验熵，另用单点先验零风险。上界选取与右侧同阶且至少 $\log2$ 的预算即可。对原稿第 5 节的尺，$\log N_\eta=\Theta(j^8)$。这仅刻画达到足够小固定比例所需的数量级，不保证用同一构造接近精确最不利先验。

## 5. 论文取舍

**首选写法。** 用第 3 节的候选真值数、总信息、新增信息三个约束与同一高斯问题的比较作核心。第 4 节展示如何读出量级。若要改投更一般的统计理论方向，可先核查[任意对称凸体及线性目标的推广草案](../reviewed/curve-review.md#referee)。它使用了极体分解和成对验证，尚未单独完成查新。

**止损条件。** 若无法给出矩阵球两条引理可独立检查的完整证明，缩到第 4 节的无依赖路线，优先并入相关主稿。仅以 $n^2$ 作所谓临界量或声称一般对数项已除，均超出现有证据。

**查新与验证范围。** [信息论查新](../reviewed/curve-review.md#information)和[同差采样查新](../reviewed/curve-review.md#toeplitz)列出检索词和核对位置。已检索公开论文、预印本及若干后续文献，未穷尽 MathSciNet、zbMATH、付费全文或未公开工作。第 3 节的论证经另一 Codex 进程复算，第 4 节的分组思路由两个进程分别提出。没有人类同行评审、完整形式化或首创认证。[复核程序](../reviewed/information-curve-check.py)和[运行记录](../reviewed/information-curve-check.txt)补充了分组符号、翻位 KL 和相对似然二阶矩恒等式的有限检查，未验证第 3 节的整个概率论证。
