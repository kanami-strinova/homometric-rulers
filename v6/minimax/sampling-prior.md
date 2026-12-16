# 稀疏采样与极小极大风险的文献核查

建议继续，主打固定同差条件下、允许任意有偏估计器的有限样本相变。单独的白噪声局部下界、稀疏尺采样下界、余弦基和阵列几何效应已有密切先例。

## 最接近的结果

* [Cheng 与 Chen，§5.2，定理 5.8 至注 5.12，特别是第 17 页](https://arxiv.org/pdf/2606.11110#page=17) 已在白噪声附近作固定稀疏尺极小极大分析。虽然标题含一比特，其下界在量化前用高斯 KL 得到，也适用于实数原始观测。平衡条件下匹配覆盖系数的是算子范数误差。它对“首个固定尺局部极小极大下界”构成直接优先权风险。这里应突出一般中心附近、平方 Frobenius 损失、完整 Fisher 逆以及同差设计间比值。
* [Eldar 等，定义 4.1、定理 4.3、4.5 与附录 B.1](https://arxiv.org/pdf/1905.05643#page=18) 已考虑所有样本采用同一把尺、任意随机算法。下界目标为高概率相对谱范数精度，证明含单位阵附近的扰动和 Frobenius 中间估计。不能以其主定理的损失不同为由忽略证明中的先例。
* [Xu 与 Yang，定理 17](https://arxiv.org/pdf/2412.12678#page=11) 给出量化稀疏尺的高概率谱范数样本下界。[第 23 页证明](https://arxiv.org/pdf/2412.12678#page=23) 从未量化高斯数据和单位阵附近连续多个滞后的两点扰动出发。这个先例说明仅将样本量作为新变量说服力有限。
* [Liu 与 Vaidyanathan，第 12 页例 1、2，式 (55)–(56)](https://systems.caltech.edu/dsp/students/clliu/CRB/CRB.pdf#page=12) 给出两组阵列，差集相同而方位估计的 Cramér–Rao 界不同。直接数点可见距离 1 的重数分别为 5 和 1。此处固定整个重数向量这一限制尤为关键。
* [Sarangi 等，定义 III.1、定理 1](https://arxiv.org/pdf/2301.01734#page=5) 用各滞后重数的倒数和控制共阵协方差误差。[Wang 与 Nehorai，定理 1、2](https://www.ese.wustl.edu/~nehorai/paper/Wang_Coarrays_TSP_2017.pdf#page=3) 分析 MUSIC 方位估计的渐近误差。阵列性能与几何有关这一动机已有基础，须保留“同一完整重数向量、自由 Toeplitz 参数、任意估计器”三项限定。
* [Klockmann 与 Krivobokova，定理 1](https://arxiv.org/pdf/2303.10018#page=11) 用离散余弦变换处理完整观测、平滑谱类的渐近谱范数风险。余弦基工具本身没有首创主张。本文用它构造始终留在算子球内的有限维先验，尤其可缩到等间隔滞后的子模型。
* [Cai 与 Zhang，第 2、3 节](https://pmc.ncbi.nlm.nih.gov/articles/PMC5074419/) 研究缺失数据下可带化或稀疏矩阵，控制最小共观测样本数。固定尺的未采坐标可完全缺失，恢复依靠对角线内参数共享，不能直接套用该界。
* [Butucea 与 Zgheib，第 3 节、定理 3](https://arxiv.org/pdf/1602.04310#page=8) 在缺失观测下研究 Toeplitz 备择相对于单位阵的检验分离率，目标为检验错误概率。这项结果与固定设计下估计整张矩阵的风险有不同量词。

检索组合涵盖 sparse ruler、sample complexity、homometric array、same coarray、Fisher information、minimax、van Trees、Toeplitz covariance、missing observations、discrete cosine transform。以上为公开原文对比，未检出同题先例，无法排除改用别种术语、未收录或未公开的工作。特别应另查一般统计决策论的先验信息界。

## 可追加的推论草案，依赖 v5 及笔记两项下界

用 \(n\) 表示样本数，\(N\) 表示 [v5 增补稿](https://github.com/kanami-strinova/homometric-rulers/blob/v5/v5/paper/addendum-review.tex) 中的低位长度。设 \(d\ge Q\) 且 \(Q\) 充分大，\((\delta+r)/(1+r)\le Q^{-2/5}\)。下述两步给出全样本量的候选定理

\[
R\asymp 1+\min\{nQr^2/d,Q^{3/5}\}.
\]

1. v5 第 3、5、6 节给 \(M\asymp p\asymp Q^{1/5}\)，\(N=pM^4\asymp Q\)。至少 \(cd/p\) 个 \(p\) 的正倍数 \(h\le d/2\) 只在 A 的孤立点上实现，重数为 \(M-2\)。取 \(D=\lceil d/p\rceil\)，在 \(H-rI/4\) 上仅扰动滞后 \(0,p,\ldots,(D-1)p\)，使用笔记中半径 \(r/4\) 的 \(D\) 维余弦先验。模 \(p\) 重排后扰动为相同 Toeplitz 块或其主子块的直和，故范数不变。支持上协方差支配 \(H/2\)，先验信息至多 \(32\pi^2D/r^2\) 倍单位阵。选中坐标的单样本信息于 \(H\) 等于 \((M-2)/(1+r)^2\)，因为其端点全是孤立点。逐坐标用 van Trees，加上损失权重至少 \(d\)，得
\[
\mathcal M_A\gtrsim \frac{d^2}{p(nM+d/(pr^2))}.
\]
而 \(\mathcal M_B\le F_B(H)/n\lesssim d^2/(nQ)\)。两式相除并用比值至少一即得下界。

2. 若 \(nQr^2/d<Q^{3/5}\)，笔记定理 2 已足够。否则设 \(\kappa=8\pi^2d/(nr^2)\lesssim Q^{2/5}\)，\(v_h=[(J_B(H)+\kappa I)^{-1}]_{hh}\)，\(\lambda=\sum_h\omega_hv_h/d^2\)。全维先验给 \(\mathcal M_B\ge d^2\lambda/(4n)\)。v5 附录 A 中三滞后向量平方范数至多 2，信息上界加 \(2\kappa\) 即可。取 \(z=Q^{1/5}\)，在二进类 \(m\le m_h<2m\) 的内部滞后，若 \(m^2x\le z^3\) 或 \(x\le z\)，原两种信息估计中至少一种至多 \(Cm z^3\)，并吸收 \(2\kappa\)。其余位置保留原来的第二项。原望远镜求和给
\[
W/d^2\lesssim z^3\lambda+1/d+z^{-2}.
\]
用 \(\mathcal M_A\lesssim W/n\)，前项贡献至多 \(Cz^3\)，后两项直接用笔记定理 2 给 \(\mathcal M_B\gtrsim d^2/(nQ)\) 即可。无需反向从风险下界推 \(\lambda\) 下界。此推论尚未形式化。
