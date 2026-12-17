# v16 · 同差采样研究进展与边界

**[一分钟速读 · 每种距离都测了一样多次，传感器怎么摆还重要吗？](quick-read.md)**

YZsx · [GitHub v16](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v16) · [SHA-256](SHA256SUMS.txt)

2026 年 12 月 17 日。收录 [v15](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v15) 之后的研究增量。推导、程序与复核由 Codex 完成，尚无人工同行评审或端到端形式化验证。审查记录中所列哈希对应审查时版本。阶段笔记中的未解决项以本页指向的较新结论为准。

## 最坏先验与完整球的区别

[混合先验定理草案](trial-mixture.md)在 $d=j^8$、$n=\lceil j^{5/2}\rceil$ 的一族完整尺上比较最多由 $N$ 个对数凹分量混成的先验。其最坏贝叶斯风险为 $d\min\{1,(\log\log j)^{-1/2}+\log(N)/(nj^3)\}$ 的量级。真实采样上界还依赖[逐先验正向比较](fwd-info.md)。[近似对数凹推广](trial-mixture-kl.md)及[后验比较](trial-poincare.md)另列。这些新推导待专项复核。两把尺的完整球风险在这族例子中同阶。

[最新进展](trial-summary.md)还包括[局部反例限制](trial-ruler.md)、[加法能量判据](trial-energy.md)、[加强与复核](trial-energy-review.md)、[正向](trial-fwd.md)和[逆向](trial-rev.md)的充分条件。一般对数缺口未解。

## 读者先看这三点

1. 在原来的完整算子球上，固定正半径时，能对全部样本量保证常数风险比的点数范围，由 $p=O(d^{4/5})$ 扩大到 $p=O(d^{5/6})$。这里 $d$ 是待估矩阵的阶数，$p$ 是每次观测的点数。这个充分条件还没有证明是最优边界。
2. 对 $d=j^8,\ p\le j^7,\ a=0,\ r=1$，旧的 $n=j^3$ 已经能给出常数比较。新的 $n=\lceil j^{5/2}\rceil$ 只能给出常数下界至对数上界。仍然没有证明原问题需要对数因子。
3. 若预先指定一个满维、中心对称的凸子模型，即使全部距离出现次数逐一相同，两把尺的最优风险比也可能任意大。进一步的构造能让两把固定尺的优劣随样本数翻转任意预定的有限次。这个结论和第一条兼容，因为两个极小极大问题的参数范围不同。

## 完整球的主要推导

令 $\mathcal M_S$ 表示观测尺 $S$ 后，允许任意有偏规则估计完整实对称 Toeplitz 协方差的最坏平方 Frobenius 风险的下确界。两尺同差指各距离的重数相同。记
$$
 \beta=\left(\frac{1+r}{1-2|a|+r}\right)^{3/2},\quad F=\max(1,dr^2/n^3).
$$
[主结论](fwd-depth-all.md)与[独立复核](rev-depth.md)给出
$$
 \frac{\mathcal M_A}{\mathcal M_B}\lesssim
 \beta+\log(1+\mathcal M_B/n^3).
$$
$\mathcal M_B$ 未除以 $d$。用中心规则给出的 $\mathcal M_B\le dr^2$，可得到更易核对的 $O(\beta+\log F)$。参见[预算相图和充分范围](sharp.md)，其中有一条独立于最强局部化结论的证明。

* [单侧比较](one-sided.md)与[逆向分组](rev-eta.md)处理怎样从高斯平移观测获得协方差估计规则的风险保证。[局部重数条件](core.md)解释哪些距离仍有困难。
* [矩形设计](fwd-rectangular.md)、[移动中心](fwd-cubic.md)、[按深度定向](fwd-depth.md)、[共用样本的估计](fwd-depth-all.md)处理另一方向。[局部费用](local-log.md)第 2 节给出其中的关键尾界。
* [最初查新](novelty.md)、[补充查新](novelty-addendum.md)、[按深度定向的先例](depth-novelty.md)说明与已有工作的关系。

在新参数上 $F\asymp j^{1/2}$。要走上面最强局部化路线，一个充分条件是 $\mathcal M_B=O(n^3)$，但尚无对所有尺成立的证明，也不能把这一条件当成必要条件。删掉低费用端点后，值得集中研究的局部重数处于 $j^{5/2}$ 至常数倍 $j^3$ 之间。需要用到完整算子球的性质，或找出该范围内完整球本身的分离例。

## 凸子模型的独立问题

[子模型分离](ruler-separation.md)证明在特定凸约束下能使两尺风险相差任意指定倍数。关键机制是点对共享端点会改变可提取的高阶矩。[平坦向量](flat.md)、[整数放置](rev-ruler.md)与[循环嵌入](fwd-ruler.md)把抽象实验放回原始高斯观测。[两个独立复核](rev-code-review.md)及[数值核查说明](fwd-ruler-review.md)给出验证范围。

[多次翻转](rev-alternation.md)结合[行列式符号](rev-parity.md)和[同差实现](rev-parity-ruler.md)得到。参数集合与两把尺在整个翻转过程中固定。允许根据所需翻转次数和倍数选择很高的维数，除首个样本数外，后续样本数由构造选择。[多尺延伸](rev-many.md)属于待进一步复核的推广。[专项查新](ruler-novelty.md)记录最接近的先例和首创性判断的边界。

两把尺在这些凸子模型上的风险比不能用作完整球上的比值下界。把同一构造恢复到完整球，并把维数取得充分大，已有小样本下界反而能保证两尺风险比有常数上界。

## 怎样核对

[先前 12 项输出](checks.txt)和[新增 3 项输出](trial-checks.txt)分别记录有限检验。可在本目录使用 Python 3、NumPy 和 SciPy 逐个运行所有 .py 文件复算。程序覆盖有限的代数、整数、概率矩和数值恒等式。它们不能判定无限构造、极限、全部上游证明或所有样本量上的结论。旧版证明以公开链接提供。
