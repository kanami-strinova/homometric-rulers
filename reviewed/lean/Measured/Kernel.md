# 矩阵球替换引理的 Lean 核验

2026 年 12 月 20 日。后续进展见[逐阶核验](Degree.md)。本轮由 Codex 和三个并行进程完成。以[已公开的联合核验](https://github.com/kanami-strinova/homometric-rulers/commit/8f12f441f7dda9ca31aeba45f0f610f5c544ddc2)为起点。对应 finite-priors.tex 的 lem:fwd、lem:rev 及三个证明附录，母稿 SHA-256 为 81bbdd65779e2bb7d97089f3369dda6024469d274b330fe2359fe279abba1bd5。

**两条统计替换引理仍为部分验证。** 本次把原始样本、似然密度和局部估计器的关系放进了同一套证明。现在可以明确说出，给定什么样的局部多项式，就能得到一个对所有实正定协方差通用的估计器。论文要求从任意合格的原始规则得到这些多项式，这一存在性仍然待证。

## 新增证明

| 模块 | 已验证内容 | 仍需证明 |
|---|---|---|
| WishartLaw，11 个文件 | [复高斯密度的归一化](WishIntegral.lean)、[独立多列似然核](WishColumns.lean)、[白化](WishWhiten.lean)、[局部平方可积性及行列式公式](WishNearby.lean) | 将核在 Hermitian 扰动附近的积分公式逐阶展开，识别齐次系数的内积。没有给出显式邻域半径 1/4。 |
| ActualProject，10 个文件 | [复张量上的共同核正交投影](SlotProject.lean)、[子集级 Taylor 公式](SlotTaylor.lean)、[循环权重的置换和](SlotCycles.lean)及其与投影的交换关系 | 证明共同核对应所需 Young 分型，识别形状系数并取得文稿所用的分型范数估计。详见[投影说明](Projections.md)。 |
| RealStatistic，12 个文件 | [实样本与复密度](StatWish.lean)、[双向损失积分与原始样本的似然核](StatRisk.lean)、[有限阶可积性和有条件的共同极限](StatPoly.lean) | 由原始规则构造滤波和逆 Gram 多项式，证明每阶二阶矩控制及截断风险界。 |
| ScatterProof，11 个文件 | [局部完全性](ScatterPatch.lean)、[不同中心局部规则的一致性](CommonScatter.lean)、[多项式可积性](ScatterMoments.lean)、[正定协方差下的共同规则](CenteredWish.lean)、[真实样本风险等式](ScatterObserved.lean) | 需要局部无偏多项式族。对同一个目标函数，各个正定中心附近都要成立。 |

## 哪一步可以直接用在论文中

设有 N 个独立实高斯列，均值为零，协方差为实正定矩阵 S。将相邻两列组成一个复列并除以 $\sqrt 2$，得到 $a=\lfloor N/2\rfloor$ 列。N 为奇数时最后一列不参与构造。反向从 a 列复样本取 $\sqrt 2$ 倍实部只恢复 a 列实样本的分布，两方向使用的样本数有区别。

[observed_rule](ScatterObserved.lean) 的具体前提是，对于每个复 Hermitian 正定中心 A，给定散布矩阵实坐标上的向量多项式 $P_A$。在 A 附近每个正定协方差 B 下，它的期望都必须等于同一目标 $T(B)$。没有要求这个等式预先在整个正定锥上成立。

在该前提下，实际估计器仅用单位阵处的多项式 $P_I$ 和配对后的样本。它对每个 S 都无偏，而且对任意目标向量 v 满足

$$
\mathbb E_{S,\mathrm{real}}\|P_I(S_Z)-v\|^2
=\mathbb E_{S,\mathrm{complex}}\|P_S(S_Z)-v\|^2.
$$

这里 $S_Z$ 表示复列散布矩阵的实、虚坐标。左边先对原始实样本配对，右边直接使用复样本。Lean 还证明两边的积分可定义，构造无需知道真实 S。

证明从[一维指数倾斜的求导](LocalTilt.lean)出发，在精度矩阵的实坐标中逐次乘入散布矩阵的各坐标。若两个多项式在一片开邻域上期望相同，则其差与所有散布多项式正交。取差本身即可得到平方积分为零。再利用[正定参数域的开性和覆盖](ScatterCone.lean)以及凸性，在邻域交叠处传递几乎处处相等。全程在原始样本空间上积分，允许散布矩阵秩亏。此处的完全性限于多项式统计量。

## 不能从现有代码推出的结论

[似然核](WishNearby.lean)给出单位阵附近的 Hermitian 扰动 H、K 满足 $\mathbb E_I L_{I+H}L_{I+K}=\det(I-HK)^{-a}$。[置换算子](SlotCycles.lean)独立给出了以 $a^{\#\mathrm{cycles}}/k!$ 为权的置换展开。二者尚缺逐阶识别。即使完成这一步，还需谱分解、滤波后的型别与误差控制，并将它们用于具体规则的构造。已有 [filtered_shift](FilteredShift.lean) 和 [common_scatter](StatPoly.lean) 各有显式前提。全文、论文新颖性和一般相变结论不在本次验证范围内。

## 复现

[新增文件清单](new.tsv)列出 44 个模块及其散列。[当时的编译记录](https://github.com/kanami-strinova/homometric-rulers/blob/f82eb5a85f829e996be619cd894de9d32e8339a0/reviewed/lean/logs/Measured.txt)涵盖全部 186 个相关模块和 362 项显式检查。全量扫描包括自动生成的引理，共 1,703 条定理声明，依赖的公理仅有 propext、Quot.sound、Classical.choice。

在 reviewed/lean 目录下运行以下命令。第一条检查记录，第二条重新调用 Lean。工具链要求见[复编说明](../README.md)。

~~~text
python -B -X utf8 Replay.py --inventory
python -B -X utf8 Replay.py Measured
~~~
