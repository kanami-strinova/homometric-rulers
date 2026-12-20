# 四项 Lean 复核

2026 年 12 月 20 日。原研究与形式化均有 Codex 深度参与。对应母稿与未覆盖条目见[清单](claims.tsv)。本轮从空目录编译 Regular、Elimination、Linear、FinitePriors，其他八组保留旧记录并逐文件校验。全组计数见[汇总](summary.tsv)。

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

[uniform_separation](Linear/Nonvacuous.lean) 在论文的小样本构造中给出了严格乘法分离。每给定 C ≥ 0，存在 L，当 n ≥ 1 且 16 L² n ≤ j² 时，在同一构造的凸包上有 C × strictMax < meanRisk。均值侧只用合格的有限均匀分布作为对手就能得到下界。另一侧取两个模型中较大的值，每个模型的估计规则只使用有限算术及比较，须同时满足全部合格乘积矩泛函的风险上界。见[估计器与统一性](Linear/Conservative.lean)及[具体下界](Linear/RankRisk.lean)。

[逐阶矩逼近](Linear/ScalarContract.lean) 使用有限个独立随机符号的标准化和。[单变量延拓](Linear/OneFunctional.lean) 从多项式上界定义正泛函。[有限维构造](Linear/ProductLaw.lean) 按坐标迭代。因而 [ProductMoments](Linear/GaussianExpectation.lean) 的取值范围确实非空。它规定多项式线性、独立矩和对受多项式控制的非负分段多项式的单调性。

仍缺标准高斯测度的积分满足这些条件的 Lean 证明。现有构造只保证所列性质，尤其没有证明对任意损失与高斯积分相同。一般模型交换定理及稿件其他部分不在本结论中。

## 4　有限先验和矩阵球替换

[Schur 权重](FinitePriors/ShapeSchur.lean)、[张量收缩](FinitePriors/ShapeTensor.lean)和[双向估计](FinitePriors/ShapeEstimate.lean)接上了原有 Young 图截断。[correction](FinitePriors/ShapeSeries.lean) 证明，满足 [Piece](FinitePriors/ShapePolynomial.lean) 所列条件、每阶有单射编码且尺度充分小时，非负校正量的级数收敛，总和至多为 R × 2^(−⌊n/32⌋)。这里的 R 是该估计的尺度常数。

[抽象风险界](FinitePriors/ShapeRisk.lean) 在正交、偏差、系数误差等条件下证明风险至多为 8R²。

投影的具体实现、投影后张量的能量界以及列方向的分支和维数恒等式仍有假设。还需从实际解析展开证明这些输入，连接高斯似然与估计风险。两条矩阵球统计替换引理仍为部分验证。详细输入见[英文技术说明](FinitePriors/ShapeNotes.md)。

## 复编

用 Lean 4.19.0 和已编译的 mathlib4 v4.19.0。从解压目录运行以下命令。第一行只核对文件和日志，第二行才调用 Lean。

```text
python -X utf8 Replay.py --inventory
python -X utf8 Replay.py Elimination Regular Linear FinitePriors
```

各组独立编译。Lean 源码警告按错误处理，检查所有定理依赖的公理并限制在 propext、Classical.choice、Quot.sound。数据文件已随包提供，读入后仅生成自然数字面量。没有使用外部程序返回的真值作为证明。复编需要相应工具链和库，详见[总说明](README.md)。
