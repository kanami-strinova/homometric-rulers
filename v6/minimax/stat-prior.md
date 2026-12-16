# 从逆 Fisher 信息到局部风险的统计文献核查

核查对象为 2026-12-16 的 Toeplitz-minimax-20261216-7ef5074d.html。范围限于统计理论先例。检索包括 arXiv 全文和公开网页，交叉使用 Toeplitz、linear covariance model、operator norm ball、prior Fisher、quadratic unbiased、local minimax、inverse Fisher trace、van Trees 和 sparse ruler 等检索词。未做付费引文库全量检索。

## 评审结论

建议继续研究，优先把局部风险定理与同差尺间的尖锐增长律放在一起。单独以两条不等式成稿，现有增量偏薄。已查材料中未见同时给出以下保证的先例。对每个固定完整尺，在已知中心的 Toeplitz 算子范数球上，允许任意有偏估计器，用同一个上端点 \(H=T_0+rI\) 的**加权逆信息迹**做双边控制，且在 \(nr^2/d\to\infty\) 时相对常数一致趋于 1。这里观测是固定子向量的独立实高斯样本，损失是完整矩阵平方 Frobenius 范数，方差坐标自由。优先权仍需保留。

## 最接近的可核对先例

| 先例及定位 | 原结果和本稿界限 |
|---|---|
| [Rao 1971，J. Multivar. Anal. 1, 445–456](https://doi.org/10.1016/0047-259X%2871%2990019-4) 和 [线性 Toeplitz 方差分量模型，摘要](https://www.sciencedirect.com/science/article/pii/S0024379502003257) | 局部最小方差二次无偏估计已有系统研究，也包括 Toeplitz 结构。不能将二次估计器本身列为新贡献。 |
| [Tegmark 1997，式 (24)–(30)](https://arxiv.org/pdf/astro-ph/9611174#page=5) | 线性高斯协方差参数的二次型、Fisher 逆矩阵归一化和匹配点协方差正是本稿上界的核心公式。这里可用已知的最大协方差点统一控制整球，并用下界覆盖有偏估计器。 |
| [Modified minimax quadratic estimation of variance components，1998，定理 1](https://www.kybernetika.cz/content/1998/5/535/paper.pdf#page=7) | 椭球限制下估计方差分量线性泛函，限二次型加常数，采用修正的极小极大准则。不能据此推得任意估计器的全矩阵风险。 |
| [Gassiat 与 Stoltz，定理 12，假设 11](https://arxiv.org/pdf/2402.06431#page=6) | 多元 van Trees 直接提供先验平均的矩阵风险下界。允许有偏估计器源于该通用定理。相同余弦平方密度的标量用例见 [Goldenshluger 与 Zeevi，第 1632 页](https://business.columbia.edu/sites/default/files-efs/pubfiles/3886/zeevi_woodroofe.pdf#page=30)，乘积版见[量子层析预印本，引理 6.1–6.2](https://arxiv.org/pdf/2609.23189#page=13)。 |
| [Monotone spectral density estimation，定理 4 证明](https://arxiv.org/pdf/0901.3471#page=8) | 已把 van Trees 用于 Toeplitz 高斯似然的局部极小极大问题。目标为单调谱密度的点值，采用一维局部扰动，并无完整尺的全维风险等价式。 |
| [Djehiche 与 Mazhar，§4，式 (4.4)](https://arxiv.org/pdf/2109.08582#page=22) | 矩阵 van Trees 与算子范数支撑的先验已有先例，经奇异值构造。对象为线性动态系统转移矩阵。 |
| [Minimax and Adaptive Covariance Matrix Estimation under Differential Privacy，引理 4.5，式 (4.5)](https://arxiv.org/pdf/2603.19703#page=20) | 用截断高斯在一般 \(d\times d\) 矩阵的算子单位球上把先验信息**迹**控制为 \(O(d^3)\)，用于分块的协方差下界。本稿在 \(d\) 维 Toeplitz 坐标控制的是整个信息矩阵的谱上界。维数和所控量不同，不能按幂次直接比较。 |
| [Eldar 等，Claim 2.3 及下界章节](https://arxiv.org/pdf/1905.05643#page=27) | 利用循环矩阵在 Fourier 坐标中独立变化构造困难子族。实对称循环子空间不能直接保留全 \(d\) 个滞后方向。本稿用半格点余弦和正半定秩至多二的原子，在压缩后仍保留全部方向。 |

## 下界的可取之处和局限

先验的有效部分是把余弦平方乘积分布经离散余弦变换送入整个 Toeplitz 算子球，同时得到 \(J_{\pi}\preceq 2\pi^2d I/b^2\)。这个阶对要求统一谱控制的先验已无法再降。若光滑紧支先验限制在任一半径 \(b\) 的 Toeplitz 算子球，第一列的欧氏半径至多 \(b\)，故 \(\operatorname{tr}\operatorname{Cov}(\theta)\le b^2\)。积分分部得 \(\mathbb E[(\theta-\mathbb E\theta)(\nabla\log \pi)^T]=-I\)，矩阵 Cauchy–Schwarz 推出 \(J_\pi\succeq\operatorname{Cov}(\theta)^{-1}\)，从而 \(\lambda_{\max}(J_\pi)\ge d/b^2\)。这只排除了以同一统一谱界改良先验阶数的路线，样本量的必要性仍待证明。

第二个小样本界值得作为制约相变的命题保留。其统计工具通用，特殊性集中在三滞后方向与 MA(1) 的消去以及预算计数。要支撑独立统计论文，最有价值的是缩小充分与必要样本量的缺口，或给出设计依赖的有效样本阈值及达到阈值的估计器。引用先前 \(3/5\) 结果时应明示依赖和预算区间，切忌把已知中心球、未知中心或固定方差三个问题混写。
