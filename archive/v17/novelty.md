# v16 混合先验定理的独立查新

2026 年 12 月 18 日。核对对象为 [混合先验主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture.md)、[KL 变体](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)、[后验方差比较](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-poincare.md)。本报告讨论优先权边界与近邻工作，数学正确性另见 [主定理核查](audit-mixture.md) 和 [真实观测核查](audit-cov.md)。作者及时间按可检索文献版本，不推断是否已经发表。

## 1. 决策建议

**建议保留，收窄新意主张。** 公开文献已经研究高斯均值估计的最不利先验需要多少支撑点或球壳，也已将条件 MMSE 差直接写成互信息关于信噪比的导数。把“最坏先验有复杂度要求”“标签熵控制误差”单独写作首创，风险很大。在一般稀疏凸体上，相似的复杂度曲线甚至可以由标准工具迅速推出，见第 4 节。

本轮未查到以下完整命题的外部先例。在一族完整稀疏采样重数表上，真实参数允许遍历完整 Toeplitz 算子球的正定部分。在**每个实现该重数表的设计**上，允许每个混合成分本身有任意维度、方向和形状的对数凹先验，按标签熵预算 $h$ 控制最坏贝叶斯风险，并同时给出高斯平移与原始高斯协方差观测的匹配上下阶
$$
 d\min\{1,(\log\log j)^{-1/2}+h/(n j^3)\}
$$
（$d=j^8,\ n=\lceil j^{5/2}\rceil$）。特别，达到固定正比例的 $d$ 需 $\log N=\Omega(nj^3)$，并存在 $\log N=O(nj^3)$ 的等权混合达到该量级。这里是近最坏风险的量级结论，不刻画精确最不利先验，更不要求后者存在。

最值得保留的两步是，先在完整球规则下控制每个条件对数凹分量的后验投影矩并配合频带抽取，再对原始协方差观测**逐先验**比较。重数表、频带选择和原有编码需引用项目自身 v11、v13、v15，不应全列作 v16 首次成果。例子只需要有一把符合生产条件的尺就能展示先验现象，同差性让同一风险阶适用于整张表的每个实现。没有两把尺的无界风险比分离。

## 2. 最接近的原始资料

| 原文与位置 | 原结果和 v16 的差别 |
|---|---|
| Barletta、Dytso，[Fisher Information and Support Complexity of Gaussian Mixtures，定理 5](https://arxiv.org/pdf/2610.21726#page=16)、[定理 6](https://arxiv.org/pdf/2610.21726#page=18)、[式 (221) 起](https://arxiv.org/pdf/2610.21726#page=19) | 最直接的优先权风险。研究离散平移的混合熵和输出 Fisher 信息、MMSE，给出区间上精确最不利先验的支撑点数下界，以及欧氏球上占用球壳数下界。离散输入的点数、球壳数、任意对数凹分量的个数是三个不同的限制。一项对数凹分量可以有连续支撑，球壳均匀律通常也不对数凹。 |
| Dytso、Bustin、Poor、Shamai，[On the Structure of the Least Favorable Prior Distributions，命题 2](https://www.princeton.edu/~adytso/papers/LFDforMMSE.pdf#page=5) | 在条件风险解析且非常数等假设下，最优输入的支撑有零测度、无处稠密等性质。该性质本身不能推得数量级上的贝叶斯风险损失，亦不排除低维对数凹输入。 |
| Dytso 等，[Dimensionality Reduction for Finding Least Favorable Priors，定理 2](https://proceedings.mlr.press/v151/dytso22a/dytso22a.pdf#page=4) | 对有限输出与给定约束讨论可取有限原子的最优先验，给支撑点数上界。这里的原始观测连续，关注近最坏需要的分量数下界。 |
| Neykov，[高斯序列凸约束，定理 2.11](https://arxiv.org/pdf/2201.07329#page=11)、[推论 3.5](https://arxiv.org/pdf/2201.07329#page=17) | 局部堆积熵刻画普通平方损失下有界凸集的极小极大率，并给出单位 $\ell_1$ 球例子。几何堆积熵和隐标签熵含义不同。v16 平移的损失按各距离加权，实际实验还涉及随机协方差。 |
| Eldar 等，[Sample Efficient Toeplitz Covariance Estimation，定义 4.1 和定理 4.3](https://arxiv.org/pdf/1905.05643#page=14) | 已有基于距离重数的覆盖系数和指定估计器误差控制，主要为谱范数保证。未见按先验分量复杂度求最坏贝叶斯风险。 |
| Cheng、Chen，[固定阈值一比特 Toeplitz 采样，推论 5.10、5.11](https://arxiv.org/pdf/2606.11110#page=16) | 已在单位阵邻域、指定设计和样本范围给出极小极大率。该文研究量化观测和谱范数，另有谱堆积要求。不能声称首次研究单位阵邻域的稀疏尺极小极大问题。 |

## 3. 应明确引用的标准工具

* Guo、Shamai、Verdú [定理 10 式 (164)](https://arxiv.org/pdf/cs/0412108#page=13)已经给出标量马尔可夫链中互信息导数与有无侧信息的 MMSE 差。[定理 2](https://arxiv.org/pdf/cs/0412108#page=3)对向量通道给出相应基本式。v16 在半段信噪比上积分、用非负差和带内最大损失权重，得到 $4w_D h/t_0$ 项。这是短推论。Wainwright [命题 3](https://arxiv.org/pdf/2607.26285#page=13)也用随机编码、互信息及失真控制高斯平滑路径上的去噪复杂度，目标为扩散采样。
* Saumard、Wellner [命题 3.1 与定理 3.3](https://arxiv.org/pdf/1404.5886#page=13)、[命题 10.1(a),(b)](https://arxiv.org/pdf/1404.5886#page=47)涵盖对数凹性的线性像、边缘化及强对数凹时的 Poincaré 方差界。Gozlan、Léonard [第 37 页](https://arxiv.org/pdf/1003.3852#page=37)给出由 Prékopa–Leindler 推运输熵型界的经典背景。v16 的非最优 $4/t$ 常数加相对熵链式本身不应主张为新运输定理。
* Klartag、Ordentlich [定理 1.1](https://arxiv.org/pdf/2406.03427#page=5)及 Li、Zadik [定理 3.1、推论 4.1](https://arxiv.org/pdf/2611.05831#page=16)直接联系了先验 Poincaré 常数与加性高斯观测的贝叶斯下界。Aras 等 [定理 2](https://arxiv.org/pdf/1902.08582#page=5)用对数凹条件和通道 Fisher 信息给互信息上界。Zieder、Dytso、Cardone [定理 2](https://arxiv.org/pdf/2205.05848#page=3)在指数族内对条件观测分布用 Poincaré 界。v16 使用的是**平移后验**的方差界和另一协方差通道估计量均值的梯度。潜在贡献在具体跨实验比较，尤其是双角调制给出的无维数损失矩阵控制。

## 4. 一个严格的原创性压力测试

以下由本轮自行推导，未声称是现有论文中的定理。它说明只展示混合熵曲线时，审稿人为何会质疑工作深度。

取 $m$ 维普通高斯序列 $Y=X+g/\sqrt{\log m}$，$\|X\|_1\le1$，损失普通欧氏平方。取 $m$ 充分大，$s=\log m$。允许先验混合任意对数凹分量，离散标签熵不超过 $h$。则
$$
 \sup B(P)\asymp\min\{1,s^{-1/2}+h/s\}.
$$
这也适用于最多 $N$ 个分量时 $h=\log N$ 的替换。

1. 对任一对数凹分量，每个坐标有 $\operatorname{Var}(X_i)\lesssim(\mathbb E|X_i|)^2$。直接取独立副本作差，所得对称对数凹变量的绝对值尾函数在正半轴对数凹，Markov 在两倍绝对一阶矩处及其后的几何衰减给出二阶矩界。点质量时自动成立。在信噪比 $s/2\le t\le s$，逐坐标选择先验均值或直接用带噪坐标，误差之和至多
$$
 \sum_i\min\{2/s,C(\mathbb E|X_i|)^2\}\lesssim s^{-1/2}\sum_i\mathbb E|X_i|\le s^{-1/2}
$$
（最后常数吸收到 $\lesssim$）。给出标签后各分量均有此界，隐去标签用第 3 节的 I-MMSE 积分至多再收 $4h/s$。中心规则误差至多一。
2. 在 $k=\lceil\sqrt{s}\rceil$ 个固定坐标上独立取 $[-c/k,c/k]$ 的均匀变量，其他取零。各格揭示其他坐标及本坐标标准化后模一的值，剩余两个等概率点的高斯 KL 为 $sc^2/(2k^2)$。取小常数 $c$，二点检验给出总误差至少常数乘 $1/k$。
3. 取 $l=\min(m,\lfloor e^h\rfloor)$，在 $l$ 个点 $c\sqrt{\log l/s}\ e_i$ 上等权。各点相对于零的观测 KL 为 $c^2\log l/2$。当 $l\ge4$，Fano 检验给出误差至少常数乘 $\log l/s$。较小时前一项已足够。取两下界的较大者即得。

标准 $\ell_1$ 球已有无限制极小极大风险的文献，见上表。这个压力测试并没有把标准球嵌入完整 Toeplitz 约束中，更没有处理其余高重数滞后。后两点正是 v16 值得继续审查的内容。

## 5. 可以进一步检验的推论

另见 [允许运输误差的两参数结果](mixture-transport.md)。该页允许真实先验到任一至多 $N$ 成分对数凹混合的平方 Wasserstein 距离至多 $b$，推导出额外的 $b/\rho$ 匹配项。还给出满维、内部光滑正密度的下界。它依赖 v16 的原始证明，新增部分尚未独立复核。

Wasserstein 扰动与 MMSE 已有直接文献。Nguyen 等[定理 4.1、推论 4.2](https://arxiv.org/pdf/1911.03539#page=16)考虑信号与噪声的分布鲁棒估计，在正态中心下讨论鞍点与仿射规则。Cao [定理 5.2 与推论 5.4](https://arxiv.org/pdf/2609.07197#page=13)讨论从先验到后验在给定似然下的 Wasserstein 稳定性。这次用上的是给定标签、对真实数据分布平均的后验距离，并把它和 Toeplitz 频带上的风险联系起来。此附页只做初步邻近文献核对。

## 6. 范围与局限

检索覆盖公开搜索及 arXiv 全文检索，使用 least favorable / favourable prior、support cardinality、Fisher information and support complexity、MMSE mixture labels、log-concave priors、convex Gaussian sequence、conditional I-MMSE、sparse ruler Toeplitz minimax、Wasserstein prior-to-posterior stability 等组合，也用中文对照了稀疏尺、最不利先验、对数凹等关键词。上列编号以所链接 PDF 版本为准。优先核对原文的命题及假设，没有把标题或搜索摘要当作排除依据。

检索不能覆盖所有付费全文、数据库、非英语资料及最新未索引稿。另检出一条高斯回归后验复制的 [公开仓库索引](https://github.com/openai/math/tree/main/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026)，当前检索入口未能取得正文，不据此判断重合。没有对附页的运输推广做同等强度检索。**能支持的结论是本轮所核对原文中未见直接覆盖 v16 完整命题，不能保证首次提出。**
