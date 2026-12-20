# 两项统计证明的 Lean 复核

2026 年 12 月 20 日。本包由 Codex 及并行进程完成。本目录共 177 个模块，其中本轮新增 72 个，复编时同时使用 [Linear](../Linear) 与 [FinitePriors](../FinitePriors) 的 81 个已有模块。

| 论文目标 | 结论 | 入口 |
|---|---|---|
| 三模型的“小样本分离” th:counter | 已从实际概率分布证明，风险对全部可测规则取下确界 | [counter](CounterTheorem.lean) |
| 使用协方差观测 lem:fwd | 已由有限阶张量展开及保留条件构造共同实样本估计器。仍缺原规则到滤波展开和尾界 | [finite_forward](TraceForward.lean) 与 [common_rule](ForwardLimit.lean) |
| 使用平移观测 lem:rev | 给定满足展开条件的滤波多项式，可获得同一个可测无偏估计器和风险界。尚缺从原始统计量得到该多项式的证明 | [reverse_degree](TraceReverse.lean) 与 [filtered_shift](FilteredShift.lean) |

## 一、三模型中证明了什么

取任意正整数样本序列 $n=n(j)$ 且 $n/j^2\to0$。令 $D=2^j$、$p=D(D-1)$、$r=\lfloor j/(4\sqrt n)\rfloor$。代码给出的参数集是随 $j,n$ 变化的紧凸集，包含原点，且每个坐标满足 $1/2\le 1+x_i\le 3/2$。因此对角协方差满足论文的矩阵序界。三种实验均从 $n$ 个独立样本估计 $x$，损失是各坐标平方误差之和。

- 一般均值模型允许任何均值为 $x$、协方差不超过单位阵的分布。协方差条件通过每个方向上的二次矩表达。
- 高斯平移模型的均值为 $x$，协方差为单位阵。
- 高斯协方差模型的均值为零，协方差为 $I+\operatorname{diag}(x)$。

当 $16\cdot16^2 n\le j^2$ 时，所构造集合上有如下定量下界，分母严格为正。沿上述序列，下界和比值都趋于无穷。

$$
\frac{R_{\rm mean}}{\max(R_{\rm shift},R_{\rm cov})}
\ge \frac{\sqrt{2^r}}{64\cdot 2049\,(1+r)}.
$$

[实际高斯积分](NormalMeasure.lean)实现原有乘积矩条件。[观测分布与取整](Observation.lean)证明平移和缩放后的分布与论文相符。[严格正性](PositiveRisk.lean)使用两点风险下界。[有限样本与极限](SmallSample.lean)给出几何和风险界。[风险转换](RiskSup.lean)用非负扩展实数积分处理无限风险。总入口证明三类有限上界集合均非空，再把风险写成对所有可测规则取下确界、对参数及允许分布取上确界的形式。

该结论没有确定一般凸集下的最优相变阈值，也不涵盖论文中的所有其他比较定理。

## 二、两条矩阵球替换引理的边界

- [平移卷积](WickSeries.lean)在单个中心的平方可积条件下给出所有实位移上的绝对收敛展开。[中心化 Hermite 界](NormalCentered.lean)把偏差平方与正阶导数能量一起计入风险。[收缩](TensorPull.lean)和[多项式链式法则](WickLinear.lean)处理任意阶实张量。
- [精确高斯风险](WickExactRisk.lean)从给定多项式构造一个对所有中心通用的可测估计器，其期望为该多项式，风险等于偏差平方加加权导数能量。无偏指对该多项式的值无偏，原目标仍允许有偏差。
- [组合分析](BranchNotes.md)和[校正级数](ConcreteSeries.lean)在明确的正交基、标签、矩阵和展开条件下给出总校正量至多 $R 2^{-\lfloor n/32\rfloor}$。[重新分组](FilterBridge.lean)按自由槽数累加。[反向估计](FilteredShift.lean)把满足 Expansion 的展开接到实际高斯积分，得到风险上界 $8R^2$。
- [共同极限](ForwardLimit.lean)从一列已给定的可测规则得到同一个极限规则。它要求每个真实分布下有可求和的二阶矩控制和部分和的渐近风险界。

[此前 44 个模块的详细核验](Kernel.md)补入了真实复高斯积分、散布多项式的局部完全性、共同规则的实际样本风险等式和张量投影的性质。[本轮 72 个模块的证明边界](Degree.md)说明了逐阶似然配对、谱界、正向有限阶估计器和反向单阶风险控制，以及尚未完成的投影对应、滤波和极限。

## 三、复现

从 reviewed/lean 目录运行下列命令。第一项核对文件，第二项重编全部 258 个相关模块。依赖与环境变量见[总说明](../README.md)。

```text
python -X utf8 Replay.py --inventory
python -X utf8 Replay.py Measured
```

[联合编译记录](../logs/Measured.txt)包含 502 项显式检查。对全部 2,109 个定理声明的公理扫描只见 propext、Quot.sound、Classical.choice。声明数包含自动生成项。母稿指纹见[清单](../sources.tsv)的 LinearRecovery-main 和 Priors 两行。
