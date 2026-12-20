# 四项 Lean 复核

2026 年 12 月 20 日。原研究与形式化均有 Codex 深度参与。对应母稿与未覆盖条目见[清单](claims.tsv)。[新增的两项统计复核](Measured/README.md)联合编译 258 个模块，其他组保留原记录并逐文件校验。全组计数见[汇总](summary.tsv)。

## 1　最大度四的 Cholesky 计算证书

对称稀疏模式用简单图表示。每一步在消去顶点前连接其全部存活邻点，记当步存活度数为 d。e 为各步 d 的总和，F 为各步 (1+d)² 的总和，新增填充数等于 e 减去原边数。

| 图 | 原边数 | min e | 最少填充 | 在最少填充下的 min F | 全局 min F | min (17e+F) |
|---|---:|---:|---:|---:|---:|---:|
| [25 点](Elimination/Certificate25.lean) | 47 | 104 | 57 | 759 | 742 | 2527 |
| [18 点](Elimination/Certificate18.lean) | 33 | 65 | 32 | 429 | 428 | 1534 |

主入口为 Chol.Packed.conflict25、exact_minima、values25 和 Chol.Packed.Small.conflict18。25 点图还证明了三顶点连通，运算量最优时最少需填 58 条边。R(G) = 759/742，故此例给出最大度不超过四的最坏比值下界。18 点图只断言表中范围和最大度恰为四。两条达界序列与加权下界合用才能排除同时优化。例如 25 点例在 e = 104 时有 F ≥ 2527 − 17 × 104 = 759。

[核验方法与数据](external/README.md)说明候选数表、布尔位运算和 Bellman 不等式的关系。没有求出所有四度图上的上确界。本文也未验证任意长连通链的具体接合和端口传递。

## 2　强正则图短前缀的维数

[shorter_initial_profiles](Regular/ShortDimension.lean) 对应 profiles.tex 第 75 行。令 Dᵢ 为按同构类计数的 i 点诱导子图向量。对任意 0 ≤ r < k，先固定共同强正则参数及可达到的 Dᵣ，再考察这些图的 Dₖ。维数的上界等于顶点数 1 至 k、最小度至少三、每个连通分量均有多于 r 个顶点的无标号图的数量。允许不连通图。上界适用于任意共同参数且宿主顶点数至少为 k 的情形。

对论文族 P(q)，q = 2^m，所有充分大的 m 均有一个可达到的 Dᵣ 使上界取等。结论取所有可达到的 Dᵣ 里的最大值。[上界](Regular/PrefixBound.lean) 以有理仿射无关表述，[下界](Regular/ShortLower.lean) 构造有对应数量的实际图。维数 d 用 d+1 个仿射无关的整数计数向量刻画。原稿的数值枚举表、统一隔离阈值、后续极限定理未在此处认证。

## 3　三模型风险比较

[小样本分离定理](Measured/CounterTheorem.lean) 已证。取任意正整数序列 n=o(j²)，维数为 2^j(2^j−1)，r 为 j/(4√n) 的下取整。存在随 j,n 变化的紧凸集，其上一般均值风险除以两个高斯风险中的较大者，最终至少为 √(2^r)/(131136(1+r))，并趋于无穷。[可测规则](Measured/RiskSup.lean)与[实际高斯分布](Measured/Observation.lean)已接通。更一般的比较定理尚未完成。

## 4　有限先验和矩阵球替换

[平滑和张量收缩](Measured/PullSmoothing.lean)、[共同可测极限](Measured/ForwardLimit.lean)及[给定展开的平移风险界](Measured/FilteredShift.lean)已通过。两条原始替换引理均有待证明。[逐阶核验](Measured/Degree.md)已证明有限阶正向风险和反向单阶界。投影分型、滤波误差和级数极限仍未完整接通。详见[覆盖范围](Measured/README.md)和[组合证明](Measured/BranchNotes.md)。

## 复编

用 Lean 4.19.0 和已编译的 mathlib4 v4.19.0。从解压目录运行以下命令。第一行只核对文件和日志，第二行才调用 Lean。

```text
python -X utf8 Replay.py --inventory
python -X utf8 Replay.py Elimination Regular Measured
```

各组独立编译。Lean 源码警告按错误处理，检查所有定理依赖的公理并限制在 propext、Classical.choice、Quot.sound。数据文件已随包提供，读入后仅生成自然数字面量。没有使用外部程序返回的真值作为证明。复编需要相应工具链和库，详见[总说明](README.md)。
