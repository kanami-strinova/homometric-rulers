# 矩阵球替换引理的 Lean 验证进度

2026 年 12 月 20 日。基于[已公开的 186 模块](https://github.com/kanami-strinova/homometric-rulers/commit/f82eb5a85f829e996be619cd894de9d32e8339a0)，本次新增 72 个模块。对应 finite-priors.tex 中 lem:fwd 与 lem:rev，母稿 SHA-256 为 81bbdd65779e2bb7d97089f3369dda6024469d274b330fe2359fe279abba1bd5。Codex 与三个并行进程完成本轮工作。

**两条替换引理都未完成端到端形式化。** 正向已从确定性的有限阶张量条件推出单个实样本估计器及风险上界。反向已从真实统计量推出单阶响应和投影能量界。两者与从任意合格原规则构造另一实验的统一规则之间仍有距离。

## 先读两个定理

**正向** [finite_forward](TraceForward.lean) 令 n ≥ 256、n ≤ 4N、m = ⌊n/32⌋。假设目标 T 在每个复正定中心有同一有限阶数上限的局部白化展开，每个张量系数同时满足配对槽置换对称性和 G_m 像空间条件。对任意实正定真值 S，若第 j 阶系数在输出坐标上合计的平方范数 ≤ 9^j D_j，则同一个可测实样本多项式估计器在 S 无偏，且对任意向量 v 满足

    E_S ‖估计器 − v‖² ≤ ‖T(S) − v‖² + Σ_{j=1}^M j! (100/n)^j D_j .

[observed](TraceObserved.lean) 给出未放缩的分母 (⌊N/2⌋ − m)^j。以上常数由 [inverse_floor](TraceFactor.lean) 推出。原稿写 96/n，[real_bound](InverseFinal.lean) 在另加形状谱等假设下达到该常数。无这些假设的本轮证明仅给出 100/n。全局规则不依赖 S 或 v。定理未说明任意原始平移规则能产生所需的目标和系数。

**反向** [reverse_degree](TraceReverse.lean) 以实样本上任意可测规则 f 的各坐标平方损失可积为起点。使用全部 N 个实样本，固定正定中心、中心因子、目标 v 与阶数 j。假设张量上的实线性变换 A 保持带符号置换和的像，且在此像上的范数至多 t^j。存在响应泛函 L 和该像中的代表向量 b_i。L 在 Hermitian 纯幂上的取值是残差与真实似然系数的内积，b_i 在整个保留像上表示 L_i 与 A 的复合。对每个 w ≥ 0 有

    j! (w/N)^j Σ_i ‖b_i‖² ≤ [t² w (1 + m/N)]^j Σ_i E_S (f_i − v_i)² .

这里的界直接使用整个带符号像空间。它没有额外的形状个数因子。[signed_both](TraceForward.lean) 证明双边矩阵变换保持此像。将具体白化变换的范数、实际滤波后的局部系数和这些代表向量逐一对应仍需证明。单阶界还未给出平移观测上的最终估计器。

## 三个缺口的核对

| 证明任务 | 本轮已由 Lean 核验 | 仍需连接的部分 |
| --- | --- | --- |
| 似然与置换 Gram 公式 | [行列式系数与纯幂配对](TraceCoefficient.lean)，[每阶真实散布多项式与跨阶正交](TraceScore.lean)，[射线附近 L² 收敛](GramSeries.lean)，[实线性响应](TraceLinear.lean) | 已覆盖逐阶核等式。射线附近收敛并未给出论文所需整个复算子球上的一致解析控制。 |
| 投影、谱与收缩 | [上下二次型界](SpectrumForms.lean)，[保留像内求逆](SpectrumInverse.lean)，[子集收缩](SpectrumContract.lean)，[双边变换](SpectrumKernel.lean)，[Gram 像包含于禁用子群和的核](SpectrumBridge.lean) | 只得到单向包含。尚未证明与正文 Young 分型投影的完整对应，也未把形状及平移误差估计落实到具体滤波系数。谱界使用 a−m 与 a+m。 |
| 从统计量到另一实验的统一规则 | [实权重截取](TraceParts.lean)，[有限阶正交分量](TraceComponents.lean)，[任意真实残差](InverseResidual.lean)，以及上述两个端点 | 正向仍需从原规则推出展开、逐阶能量和可求和尾界。反向仍需统一各中心的系数、滤波偏差和逆 Hermite 构造。最后需要对论文允许的所有参数和规则给出统一风险比较。 |

[新增文件清单](degree.tsv) 按来源分为 GramAnalytic 16、GramTrace 21、GramSpectrum 20、GramInverse 15。文件数、显式公理检查数和定理声明数均不代表独立研究成果的数量。

## 如何复现

[已存核验记录](../logs/Measured.txt) 含 502 项显式公理检查，新增 140 项。本轮从空项目编译目录加载已构建的 Mathlib，按依赖编译全部 258 个源码模块，警告视为错误。[联合检查](../Inspect.txt) 遍历 2,109 个定理声明，包含自动生成项。联合传递依赖只有 propext、Classical.choice 和 Quot.sound。检查针对 Lean 中实际陈述的命题，不判定它们与论文目标是否等价。

在 reviewed/lean 目录运行以下命令。第一项核对散列与检查记录，第二项调用 Lean 复编本组。环境见[总说明](../README.md)。

```text
python -B -X utf8 Replay.py --inventory
python -B -X utf8 Replay.py Measured
```
