# 九项研究的 Lean 核验记录

截至 2026 年 12 月 20 日。原始研究与验证均有 Codex 深度参与。九项成果尚未全部形式化，也未全部经过人工复核。Lean 检查符号化命题及其推导，不能判断文献优先权、投稿资格或作者贡献。

[本轮四项复核](Results.md)　[其他证明与限制](five.md)　[逐条核验表](claims.tsv)　[各母稿的散列值](sources.tsv)　[编译清单](summary.tsv)　[复编程序](Replay.py)

## 哪些结论可以引用

每一行都区分已经证明的数学陈述和仍需补充的内容。只把定理签名和定义实际覆盖的范围计为已证。表中“部分”指具体引理已有证明，不能把对应研究结论整体标为通过。九项按先前列举的研究方向划分，统计文稿有重叠。

| 方向 | 已通过 Lean 的具体内容 | 未完成或需要保留的条件 |
|---|---|---|
| 1　强正则图 | [MainProfile](Regular/MainProfile.lean) 覆盖首个实现定理。对任意 k ≥ 4，给出必要性、任意允许整数方向的实现，以及以同一基图计数差为基的有理数唯一展开 | [第二维数定理](Regular/ShortDimension.lean) 也已通过。尚缺统一隔离阈值与其余扩展定理 |
| 2　同差尺谱退化 | [Global](MA/Global.lean) 的 `MAExtra.global_ratio` 给出 MA(1) 两种符号及整个谱参数区间的联合逆信息比上下界。[旧风险比较](Ruler/Refined.lean) 从配对核出发 | 增补稿主定理第 2 项已完成。开谱隙的线性阶、概率测度层面的得分及四阶矩推导、一般极小极大风险比较均不在这个证明中 |
| 3　三滞后分离 | [Spectral](Geometry/Spectral.lean)、[PairCounts](Geometry/PairCounts.lean)、[Dense](Geometry/Dense.lean) 和 [ConeOrder](Geometry/ConeOrder.lean) 覆盖二次型双向间隔、最少支撑、任意大完整尺族、正密度例及等基数锥包含 | 以二次型解释谱命题。精确统一间隔要求支撑位于对角、直径和另一个长距离。统计推论还缺高斯测度实例 |
| 4　有限先验 | [YoungFilter](FinitePriors/YoungFilter.lean) 与 [YoungInverse](FinitePriors/YoungInverse.lean) 从逐格增长证明行、列截断的支撑、二项反演及表数和系数界 | [高斯平滑、滤波与极限](Measured/README.md) 已得条件界。缺真实投影和表示分解、实际高斯似然及替换构造 |
| 5　风险多次反转 | [ExactPair](Alternation/ExactPair.lean)、[Bands](Alternation/Bands.lean) 验证完整底尺组合与特殊距离的点对。[ThickStage](Alternation/ThickStage.lean) 从未增厚风险界及统计前提推出增厚后的排序 | 还缺底尺植入、物理块和码本构造、实际高斯分布的积分与扰动界。只研究特别构造的满维凸子类 |
| 6　三模型风险比较 | [RankRisk](Linear/RankRisk.lean) 以实际固定核大小的随机二进制矩阵为噪声，证明均值、协方差和有限方差模型下任意估计器的非渐近下界 | [小样本分离定理](Measured/CounterTheorem.lean) 已接通高斯积分和极小极大风险定义。一般比较仍待核验 |
| 7　稀疏均值 | [Unified](AllMean/Unified.lean) 的 `AllMean.all_dimensions_all_samples` 覆盖任意样本量、所有维数、非负稀疏均值及一般估计规则的有限方差下界 | 分布允许随均值改变。未覆盖固定光滑噪声、上界、高阶矩、尾概率类及一般 ℓᵗ 球 |
| 8　最大度四消元冲突 | [Block25](Elimination/Block25.lean)、[ThreeConnected](Elimination/ThreeConnected.lean) 证明原图性质和两条轨迹。[Solver](Elimination/Solver.lean) 证明动态规划正确及等价判据。[Universal](Elimination/Universal.lean) 给出一般比较界 | [25 点](Elimination/Certificate25.lean) 和 [18 点](Elimination/Certificate18.lean) 最优性已通过，尚缺具体无限连通图族的接合和端口传递 |
| 9　三层容错和集 | [Limit](Sumsets/Limit.lean)、[Main](Sumsets/Main.lean) 从固定有限整数集合证明两个极限存在、上下顺序、上确界刻画，给出非负下界 41/64 和整数下界 7/9 | [Harmonic](Sumsets/Harmonic.lean) 的 0.9639 界还需要谐波输入，未从三个和集的覆盖推出全部前提。未验证更精确数值上界 |

## 三项主要结论的精确读法

**MA(1) 的矩阵定理**　令 δ = 1 − 2|a|。用 [Valid](MA/DirectPair.lean) 表示完整整数尺对、全部重数相同及点数平方至多 Qd。用 [Information](MA/TransferInfo.lean) 及 [Gaussian.trace](MA/GaussianScore.lean) 表示对完整对称 Toeplitz 参数的两次矩阵求逆。总量包含方差坐标。令 R 为同一符号下所有合格有序尺对的加权逆信息迹之比的上确界。[Scale](MA/Transition.lean) 用正数 X 表示 X⁵ ≤ Q 且 δX² ≤ 1，其中至少一个取等。于是 X³ 是 min(Q^(3/5), δ^(−3/2))，δ = 0 时取第一项。存在统一正常数和阈值，使 Q 足够大且 d ≥ Q 时，两种符号下都有 X³/L ≤ R ≤ C X³。Lean 包括 X 的存在、逆信息量的存在与总量唯一性、上确界有界和实现下界的构造。构造常数很大，不提供实用维数建议。

**三滞后**　将两把尺的最小点平移到 0，令共同跨度为 D。在主对角为 1、其余支撑限于 D 和某个 D/2 ≤ h < D 的测试中，最佳统一间隔为 7 − 4√3。严格分离所需的三个滞后计入主对角。最少支撑的例子允许任意挑两个滞后。每个 r 都有 2^r 把同差完整尺，大小 9^r、跨度 (27^r − 1)/2，逐个距离的图同构。另有正密度例极限为 1/3。锥比较使用了直接代数证明，绕过了特征值微扰。

[TwoPoint](TwoPoint/Binary.lean) 证明抽象检验及密度假设下的 TV 和贝叶斯差距。[Simulator](Geometry/Simulator.lean) 证明固定对角线小信号构造的匹配对选择、用量和输出协方差代数式。[Bias](Bias/GridFormula.lean) 证明有限差分偏差界，明确要求矩序列可由非负几何混合逼近、目标有给定级数逼近等。尚未从高斯测度证明这些输入，也未完成固定对角线的大信号不可能性。

**稀疏均值**　对 n ≥ 1、1 ≤ s ≤ p 的每个实值估计函数，构造一个有限分布，均值非负且至多 s 个非零坐标，协方差不超过单位阵。n 次独立抽样时平方误差期望至少为 s((1+p/s)^(1/n)−1)/36。有限分布的归一化、独立乘积、均值、协方差和风险由有限和定义直接检查。下界覆盖大样本及稠密区间，不要求 s 整除 p。

## 复核和复现

- [claims.tsv](claims.tsv) 记录选定 LaTeX 母稿中按标准环境写出的 theorem、proposition、corollary、lemma 和对应缩写，以及三份研究笔记的主结论。表中行号按 [sources.tsv](sources.tsv) 的文件散列定位。没有穷举自由文本、未标号的公式或每个版本。未逐条确认的陈述维持未认证状态。
- 使用 Python 3.10 以上、Lean 4.19.0 和对应版本已编译的 mathlib4 及依赖。可将 LEAN_EXE 设为 lean 可执行文件，MATHLIB4 设为带有 .lake/build/lib/lean 的 mathlib4 根目录。建议设置上述两个环境变量并提供完整的库。
- 在本目录运行 `python -X utf8 Replay.py --inventory` 核对清单、源码和已有日志。这一步不调用 Lean。运行 `python -X utf8 Replay.py` 重编全部，或使用 `python -X utf8 Replay.py MA Geometry AllMean` 复编指定组。复编写入 .cache 和 replay，原始记录保存在 logs。Measured 同时编译 Linear、FinitePriors 和 Measured 三目录，汇总只计一次。仍可用 Linear 或 FinitePriors 单独复编相应的原有子集。每组使用独立空目录，避免模块重名。包内不提供编译产物。消元组含两份候选数表，复编时还会运行一项错误注入测试。
- [Inspect.txt](Inspect.txt) 使用 Lean 的 CollectAxioms 遍历这批模块的定理及依赖。允许 propext、Classical.choice、Quot.sound。所有选入源码逐个按警告即错误编译。显式审计数按各组内不同的 #print axioms 名称统计。自动生成的辅助声明只进入全量扫描，不能把这些计数当成独立成果数量。
- 核验前提包括上述 Lean 工具链和预编译库的可靠性。通过检查说明相应 Lean 定义下的推导成立。与论文文字的语义对应、模型是否合适、原创性和学术署名需另行人工审查。
