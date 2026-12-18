# v17 查新意见

2026 年 12 月 18 日。对象为公开草案 v17，按本次可读的英文原文核查。页码按链接 PDF 计。项目旧版只用于识别本次增量，不计作外部先例。本报告评估与已有文献的重合程度，不代替证明审查。

## 给作者的判断

**建议保留。最值得排在前面的是频带比较和能做出来的反例。** 若只看每个距离测了多少次，逐项相加会给出过大的风险预算。v17 更强的地方在于把满足条件的所有布局归到同一个小问题，再做出一张具体次数表，使每种布局的最优风险都比分项预算小约 $(\log j)^{2/3}$ 倍。连允许剔除例外后的局部乘积检验也会失灵。这个倍数衡量预算高估程度，两把尺的真实风险比在此例中仍然有界。

我没有在下列外部原文中找到直接包含这组结果的定理。分块上下界、高重数例外、多重数标签公式也值得保留。**最需补引的是两处已有的特殊情形**。一处是经典稀疏均值估计已给出 $B_i$ 的同噪声来源，另一处是标签成本的平方根变分式在通常密度情形可直接由率失真公式得到。后一处在 v17 原稿已经谨慎地未主张首创。

## 1. 分块、修剪和频带比较

| 外部原文和核对位置 | 已有结果及其边界 |
|---|---|
| Eldar、Li、Musco、Musco，[Sample Efficient Toeplitz Covariance Estimation，定义 4.1，第 14 页](https://arxiv.org/pdf/1905.05643#page=14)及[定理 4.3，第 15 页](https://arxiv.org/pdf/1905.05643#page=15) | 以距离出现次数的倒数和衡量尺的覆盖质量，控制逐滞后平均算法的谱范数误差。[第 4 页 §1.2](https://arxiv.org/pdf/1905.05643#page=4)还明确讨论了 Qiao 与 Pal 先前的相对 Frobenius 误差工作。不能笼统宣称首次用距离次数研究协方差误差。 |
| Sarangi 等，[Super-resolution with Sparse Arrays，定义 III.1、定理 1，第 5 页](https://arxiv.org/pdf/2301.01734#page=5) | 共阵冗余系数只需知道每个差出现几次。作者用它控制虚拟阵列的扰动及后续方向估计，未比较同一次数表下所有估计器的最坏平方损失。 |
| Cheng、Chen，[Fixed-Threshold One-Bit Toeplitz Covariance Estimation，定理 5.8，第 15 页](https://arxiv.org/pdf/2606.11110#page=15)，[推论 5.9–5.10，第 16 页](https://arxiv.org/pdf/2606.11110#page=16)及[推论 5.11 和说明，第 17 页](https://arxiv.org/pdf/2606.11110#page=17) | 最接近的直接竞争工作。已有单位阵邻域、确定稀疏尺、重数加权的观测距离与极小极大下界。下界在未量化实高斯观测下也成立，不能凭标题中的一比特排除。其目标为算子范数，匹配率另有谱堆积及样本范围要求。v17 的损失是整个矩阵的平方 Frobenius 范数，参数用算子范数限制，两者应明确分写。 |
| Golubev、Nussbaum、Zhou，[Asymptotic Equivalence of Spectral Density Estimation and Gaussian White Noise，定理 1.1–1.2，第 3–4 页](https://pi.math.cornell.edu/~nussbaum/papers/05-1.pdf#page=3)及 Klockmann、Krivobokova，[Efficient nonparametric estimation of Toeplitz covariance matrices，第 10–11 页、定理 1](https://arxiv.org/pdf/2303.10018#page=10) | 高斯平稳过程可转成白噪声实验，Toeplitz 估计也已有分箱转近似高斯回归的做法。前者要求平滑谱并远离零，后者对平滑谱类用完整样本做渐近谱范数控制。均不能直接给出 v17 稀疏观测上的有限样本双边风险比较。 |

**分块比较。** [Saker 等，式 (1)](https://link.springer.com/article/10.1186/s13662-020-03105-x) 在 $p=2$ 时已有离散正权平均值与倒数平均值的乘积。该文取前缀平均。v17 取不同宽度的局部窗口，一侧还有三角权。因此可称为“与离散 $A_2$ 条件相似”，不应声称发明了这种乘积，也不要把已有加权不等式当作统计结论。值得主张的是当 $K\le Cn$ 时，同一完整球风险同时由两个低维实验 $G(Q)$ 和 $G(P)+Ur^2$ 控制，并能据此比较同差尺。

**高重数例外。** 未见上述工作允许在下界中整批剔除任意 $|J|\le cU/\log(4d)$ 个高重数滞后。建议保留先扩大一格再差分、只需分别解码各行、给定其他行后保留固定概率的论证。这里改变的是构造难例时用到的方向，观测依旧完整。不要与上界中另有预算的低重数例外合并陈述。

**频带比较。** 在公共粗网格、带间距、带内正反重数和、半径与带外预算同时满足条件时，$\mathcal M_S\asymp dG_b$ 对所有 $n\ge1$ 成立。$b_i$ 可任意互异，仍须落在指定几何结构内。这个结论能跳过对每组载波求出 $G_b$ 的显式值，还包括三对角中心的两个谱边界。检索中未见该命题。可将它单列为主定理。

**规则的转移。** 高斯平移下的多项式无偏估计已有 [Koltchinskii、Zhilova，推论 3.1，第 18 页](https://arxiv.org/pdf/1810.02767#page=18)，协方差光滑泛函的偏差修正与 U 统计见 [Koltchinskii，定理 2.3，第 9 页](https://arxiv.org/pdf/2205.10280#page=9)及[§3，第 18 页](https://arxiv.org/pdf/2205.10280#page=18)。值得进一步单独核查的是 v17 小投影引理和频带稿 §6 对任意有界决策规则、逐真值、平方风险给出的无维数因子控制。两个方向假设不同，不能写成任意两个实验都能以小全变差互相模拟。

## 2. 多重数公式和可实现例子

1. **稀疏项有明确的经典来源。** [Donoho、Johnstone，Minimax Risk over ℓp-Balls for ℓq-error，定理 3、式 (4)，第 3 页](https://web.stanford.edu/dept/statistics/cgi-bin/donoho/wp-content/uploads/2018/08/mrlp.pdf#page=3) 取 $p=1$，维数换成 $i$，各坐标噪声标准差同为 $\sigma_i$。当 $i\sigma_i\to\infty$ 且 $\sigma_i^2\log(i\sigma_i)\to0$，单位一范数球的平方风险渐近为 $\sigma_i\sqrt{2\log(i\sigma_i)}$。这正是 v17 的 $B_i$ 在该区间的量级。普通凸集的局部堆积刻画还可参见 [Neykov，定理 2.11](https://arxiv.org/pdf/2201.07329#page=11)及[推论 3.5](https://arxiv.org/pdf/2201.07329#page=17)。把噪声逐维标准化也会改变目标损失，故不能直接套用同方差结果。
2. **排序表达式本身已有出处。** [Montgomery-Smith，The Distribution of Non-Commutative Rademacher Series，第 3 页的 Holmstedt 公式](https://stephenmontgomerysmith.github.io/preprints/non_com_rad.pdf#page=3) 取 $t=\sqrt q$，所得等价表达式就是 $A_q(v)$。随机选频来自本项目早期版本。更有内容的增量是非均匀噪声的前缀代价 $A$、尾部 $\max_{i>s}B_i$ 和稠密部分 $1/q$ 能合在一个匹配公式内，并在实际高斯协方差观测下成立。该显式公式还依赖特选载波。
3. **成对方法已有直接先例。** [Averkov、Langfeld，Homometry and direct-sum decompositions of lattice-convex sets，命题 1.1，第 3 页](https://arxiv.org/pdf/1412.7676#page=3) 对有限集给出 $P\oplus T$ 与 $P\oplus(-T)$ 同差及非平凡条件。v17 的 $\{0,2,3\}=3-\{0,1,3\}$ 正是这个构造。更值得保留的是设计基点 $P$，同时实现多种带内重数、带外覆盖和点数限制。
4. **反例的准确表述。** 在 $d=j^8,n=\lceil j^{5/2}\rceil,r=1$ 的实例上，允许的每个分块长度即使重新选例外集，仍有窗口 $Q'_k/P_k\gtrsim j^{1/2}/(\log j)^8$。不过每个实现的风险都与 $d/(\log j)^{2/3}$ 同阶。可据此排除“所有合法表都通过局部检验”的路线。没有推出两个粗实验的风险比发散，也没有解决所有同差尺的最坏风险比问题。

## 3. 混合先验和最低标签成本

### 已有公式能直接解释什么

* [Guo、Shamai、Verdú，定理 10、式 (164)，第 13 页](https://arxiv.org/pdf/cs/0412108#page=13) 给出标量有无侧信息的均方误差差与互信息导数的关系，向量基本式见[定理 2，第 3 页](https://arxiv.org/pdf/cs/0412108#page=3)。[Dalalyan、Tsybakov，定理 3、式 (16)，第 12 页](https://arxiv.org/pdf/0803.2839#page=12) 已有回归候选聚合中的 $\log N/n$ 代价。单独出现一个标签熵项不能作为主要新意。
* [Barletta、Dytso，定理 5，第 16 页](https://arxiv.org/pdf/2610.21726#page=16)和[定理 6，第 18 页](https://arxiv.org/pdf/2610.21726#page=18) 对标量区间或欧氏球的高斯均值问题给出最不利先验支撑点数或球壳数下界。任意对数凹分量可以含无穷多点，两种计数约束不能互换。[Huntsman，Topological Mixture Estimation，§1.2，式 (1)–(3)，第 1–2 页](https://arxiv.org/pdf/1712.04487#page=1) 已将最少单峰分量数和标签互信息一起研究，但在最少单峰分量的分解中最大化互信息，方向与 v17 不同。
* [Saumard、Wellner，定理 3.3](https://arxiv.org/pdf/1404.5886#page=13)、[命题 3.5](https://arxiv.org/pdf/1404.5886#page=16)和[命题 10.1](https://arxiv.org/pdf/1404.5886#page=47) 可支持对数凹边缘、卷积和强对数凹后验方差控制。平滑化本身已有标准工具。

### 平方根变分式的直接先例

以下换元是本轮对照推导。设 $P,Q_w$ 有共同支配测度下的密度 $p,q_w$，各熵和交叉熵有限，记 $H(P)=-\mathbb E\log p(X)$。由链式法则

$$
I(X;W)+\mathbb E D(P_{X|W}\Vert Q_W)
=2I(X;W)+\mathbb E[-\log q_W(X)]-H(P).
$$

这就是用负对数似然作失真的率失真目标，系数取 $1/2$，整体乘二再减去 $H(P)$。[Huang 等，命题 1(b)(c) 和 2(b)，第 4 页](https://proceedings.mlr.press/v119/huang20c/huang20c.pdf#page=4) 的最优条件分布立刻给出权重 $\lambda(dw)\sqrt{q_w(x)}$，归一化后即得最优标签核。[Yang、Eckstein、Nutz、Mandt，式 (3)–(6)，第 2–3 页](https://www.math.columbia.edu/~mnutz/docs/estimating_the_rate_distortion.pdf#page=3) 给出消去条件分布后的对数积分。代回就是 v17 混合熵稿式 (4) 的密度情形。另见 [van Erven、Harremoës，定理 30，第 17 页](https://arxiv.org/pdf/1206.2459#page=17) 中两项 KL 的几何平均变分原理。原稿处理奇异分量和扩展实数的写法有保留价值。

### 更值得继续主张的部分

* **分离条件下的精确熵代价。** 支撑分离时，精确对数凹分量有凸支撑，所需分量数的结论较直接。更强的是有序内分集 $(2C_a+C_b)/3$ 两两不交可迫使任一对数凹参考 $Q$ 满足 $\sum_a\sqrt{Q(C_a)}\le1$，因而即使允许连续替代标签和 KL 近似也至少付出 $H(p)$。上面的率失真恒等式本身没有验证这一几何条件。未找到同一分离引理的外部原文。
* **满支撑时的稳定性。** 固定规模再令平滑尺度变小，可使每个分量在同一个开球内处处为正，最低代价趋近指定熵，特定等权构造还保持精确最少分量数。应保留先固定规模的量词。不能声称平滑后最低代价恒等于指定熵，或存在不随维数缩小的重叠率。
* **多重数标签曲线。** 尚未见将每带截断项 $\max_{i>s}\min(B_i,h\sigma_i^2/U)$ 与 $A_0$、$1/q$ 同时匹配，并在原协方差样本上只计一次标签代价的外部结果。此处应明列带内最低重数或坏点预算，以及真实观测版的载波跨度 $O(n)$、条件对数凹和给定真值后标签与数据独立。真实版未一并证明一般 KL 近似。等重数曲线已有项目 v16，v17 宜突出多重数推广。

## 检索范围

使用英文网页、arXiv 全文索引和中文关键词交叉检索，重点包括 sparse ruler、homometric arrays、coarray redundancy、Toeplitz covariance Frobenius minimax、Gaussian shift comparison、heteroscedastic Gaussian sequence、log-concave mixture complexity、unimodal category、rate-distortion under logarithmic loss。上文按可读原文中的具体命题区分直接先例、工具和近邻。没有逐篇覆盖付费数据库、未索引稿件或所有语言，也未专项审查附页运输推广、后验重抽或早期选频引理的首创性。**可以写“所核对文献中未见覆盖这一整套条件与结论的定理”，不能据此保证首创。**
