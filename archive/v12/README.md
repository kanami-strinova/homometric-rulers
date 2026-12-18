# v12 · 一般对数缺口与低次估计

**YZsx · [GitHub Release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v12) · [SHA-256](SHA256SUMS.txt)**

This research update gives a rank-based reduction, a two-sided risk comparison and a necessary logarithmic degree for polynomial estimators on the v11 family. The unrestricted logarithmic gap remains open. OpenAI Codex developed the arguments and ran the internal checks. The documents are working notes pending human review.

**Clarification to v11.** In [the last section of the transfer note](../v11/transfer/full_rank.md#L195), F must take values in the real symmetric Toeplitz matrices. The differencing applications satisfy this requirement. The bounded-run corollary retains the homometry hypothesis. See [the audit](audit-transfer.md) for counterexamples to broader readings.

记录日期为 2026 年 12 月 17 日。[GitHub v11](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v11) 发布于北京时间 16:52:09，提交 [2fe10c3](https://github.com/kanami-strinova/homometric-rulers/commit/2fe10c367db2461d340b448bd17ca021c371bb3b)。本目录中的新推导、审计和检索记录均在该版本之后完成，随 v12 公开。Codex 推导与核验，尚无人类独立审稿或端到端形式化证明。

## 1. 复核和查新

- [四段风险审计](audit-four.md) 复核五页稿，引理和四段结论可保留。该类点数与总长度同阶。由计数还可读出预算高估倍数的五段规律。[程序](audit_four_checks.py) · [结果](audit_four_checks.txt)
- [转移审计](audit-transfer.md) 保留主定理。应在 v11 的 transfer/full_rank.md 第 195 行补上“$F$ 的取值为实对称 Toeplitz 矩阵”。若只要求实对称，审计的第一节给出反例。已使用的差分满足此条件。涉及 B 连续段长度时也要保留同差前提。
- [文献核对](literature.md) 与 [次数下界查新](audit-degree-log.md) 列出近邻结果和有明确前例的工具。现有检索未发现完整的同差类四段公式及同样的次数下界。不能据此确认第一发现。公开时间记录仅针对对应版本的实际内容。

## 2. 一般风险比较的新上界

$k_S$ 是每次观测的点数，$n$ 是独立向量数，$b_S=\max(1,k_S/n)$。[限定秩的无偏估计](rank.md) 只抽点对的一端，保留和它相接的全部乘积。[统一网格比较](grid.md) 将这一办法用于两侧都按中心协方差标准化的度量。以 $\Lambda_{\rm w}$ 记两把尺在该度量下的最大平方放大率与一的较大者，有
$$
 \mathcal M_A/\mathcal M_B\lesssim b_A b_B\,\Lambda_{\rm w}.
$$

同差时写 $b=\max(1,k/n)$。同一双侧度量在 v11 的因子是 $b^7$，新因子为 $b^2$。v11 另有单侧的 $b^3$ 界，不能把原来所有界都描述成七次方。比较的是上界因子，真实风险没有因此改变。[独立纸面复核](audit-grid.md) 和 [有限核验](check_grid.txt)（[程序](check_grid.py)）均支持上述推导。审计另有最大秩必要性、常数改进和球边界积分等可选推导，未作为这里的前提。网格稿式 (4)、(5) 的输入均只需满足完整矩阵扰动的算子界，空缺的位移由相同的卷积定义。秩稿最后的加权几何平均先将小样本上界中的常数一提出。

[局部化尝试](local.md) 给出另一种充分条件。若能把已容易估计的距离单独处理，就只需考察剩下的点对接触了哪些标记。其式 (2) 用有限先验把初估的平方项删去。此份局部论证仍需额外独立复核。

### 一组新界恰好覆盖的参数

沿用 [v11 的三块障碍族](../v11/geometry/obstruction.md)，取整数 $H\to\infty$，$b_0=2^{H^{14}}$，$d=24b_0^{12}$，仍保留原来的尺，改取
$$
 n=\lceil d/H\rceil,\quad r=H^2/\sqrt n,\quad
 a=-(1+r)(1-H^{-2})/2.
$$
此时 $|a|\le1/2$，$\eta=H^{-2}$，$nr^2=H^4$。原构造给 $k\asymp d$，所以 $b\asymp H$，且 $\log(1+d/(nr^2))\asymp H^{14}$。[三块比较](../v11/joint.md) 给出双向 $\Lambda_{\rm w}\lesssim H$。新上界给出双向 $O(H^3)=O(\beta)$，正好达到目标上界。单用原来的 $b^7H$ 或审计中的 $b^3H$ 无法推出该量级。这不是 $H^3$ 的匹配下界，也没有宣称其他方法都做不到。

### 尚未解开的检验点

设 $d=j^8$，$Q=j^4$，$a=0$，$r=1$，$n=j^5$，预算允许 $k\le j^6$。$C_A,C_B$ 都是同一个常数乘以单位阵，同差使 $\Lambda_{\rm w}=1$。对预算边缘点数 $k\asymp j^6$，小样本界 $1+nk^2/d^2$ 为 $O(j)$，双侧新界为 $O(j^2)$，v7 的一般界为 $O(1+\log j)$。取预算上确界仍然只有常数量级的已知下界和对数量级的上界。这是检验通用推导的参数组，不是风险比达到对数的反例。此处仍须证明所有实现的风险可相互控制，或另造有发散比值的尺对。

## 3. 对数损失的另一种严格含义

[单路径论证](low-degree.md) 说明谱下界固定为正时，预算 $G$ 与最佳原始样本二次估计量的风险同阶。[多中心加强](degree-log.md) 将必要次数由 $\sqrt{\log d}$ 提高到 $\log d$。[独立复核](audit-degree-log.md) 确认了估计方向和假设。具体地，在 v11 四段族 $K=\lceil q^{5/2}\rceil$、$L=\log(2K)$、$q^2L\le nr^2\le K$ 时，任何原始样本总次数至多 $D$ 的多项式规则都满足
$$
  R_D/\mathcal M_S\gtrsim \max\{1,(\log d)/(1+D)\}.
$$
因此固定次数多项式确实可能损失整个对数因子。近最优的多项式规则必须至少是对数次数，充分次数未知。该下界不限制投影估计器等非多项式算法，也没有给出一般算法的时间复杂度下界。对两把尺的最优风险比仍应与这个估计器类别间的比值分别讨论。
