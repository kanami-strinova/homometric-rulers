# v15 与单侧转移的文献对照

检索截至 2026 年 12 月 17 日。本页把 [v15](https://github.com/kanami-strinova/homometric-rulers/tree/v15/v15) 已公开结果与随后形成的本地推导分开。文献命题与本文推论也分开标出。下文的“未检出”仅限所查材料，不能证明首创，也不替代数学审稿。

## 1. 创新性判断

最值得单独写清楚的是[单侧转移](one-sided.md)。模型允许任意仿射跨协方差 $C(x)=C_0+A(x)$、恒等边缘、$n$ 个独立高斯样本。对每个有界 Borel 规则 $f$，用带噪平移 $x+\sigma g/\sqrt n$ 构造一个 $Q_f$，**对每个真值、每个目标向量同时**比较平方风险。代价由单侧随机设计好事件的概率控制。不要求含全部未知参数的矩阵在带噪平移处接近真值，不限参数维数低于样本数。检索中没有找到直接给出上述结论的文献。

次一级贡献是把这个引理接入高低行分解，处理相同距离重数表下的风险比较。它解决的是受样本量和半径条件限制的问题。单侧引理不自动提供任意设计的双向比较，也没有自动给出完整相变。

| 本项目陈述 | 可辩护的新增部分 | 写作边界 |
|---|---|---|
| [v15 全样本比较](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md) | 同一归一化滞后平移实验作中介，固定正半径、$p=O(d^{4/5})$ 时任意两把完整同差尺的风险比对所有 $n$ 一致有界 | 这是充分范围。$p^2\le Qd$ 下 $Q=O(d^{3/5})$ 与二阶谱零点的增长指数是两件事 |
| [v15 移动中心](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global-A-iterated.md) | $d\le K n^{3-\varepsilon}$ 时，有限次以辅助高斯设计减少特定高行子块的 Frobenius 误差，直至能作规则替换 | 此处只有从样本实现平移决策的方向。局部化、样本分割和多步纠偏都有先例 |
| [v15 矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) | 已知算子半径与 $\|X\|_F^2\le Bn$，维数 $p$ 不受 $n$ 限制，双向按平方风险替换有界规则 | 两向信号缩放、噪声条件不同，正向原式含指数余项。没有构造一个模拟所有规则的随机化核 |
| [v15 窗口](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/window.md) | 在 $d=j^8,n=j^3,p\le j^7,a=0,r=1$ 处给出假定比值增长所需的重数、点数、邻居数等条件 | 属于当时的必要条件。若[新逆向稿](reverse-cubic.md)通过复核，此点已被统一常数界覆盖，无须再称其为未决反例窗口 |
| [v15 距离带](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/bands.md) | 把已有构造放到 $j^3\ll \rho\le j^4/\log j$，一组重数为 $2\rho,3\rho$ 的带上构造完整非镜像同差对，整张表的每个实现有 $\mathcal M_S\asymp d/\log j$ | 逐距离预算 $G\asymp d$ 的松弛不能解释为两把尺的对数分离。选频、粗网格、同差构造已在本项目早期版本或文献中出现 |
| v15 后的[单侧转移](one-sided.md)、[常数补充](one-sided-constants.md) | 一个复设计事件、两次逆热等距和统一风险比较，在标量小信号区间量化最优全目标乘法常数的指数超额 | 具体构造与风险不等式值得主张。高斯条件分布、Hermite、Segal–Bargmann、加虚噪声去偏本身都是已知工具 |

## 2. 最靠近单侧证明的来源

### 2.1 整函数等距、虚噪声和 Mehler 公式

* [Hall，式 (1)–(2)、定理 1](https://arxiv.org/pdf/math-ph/0103001#page=2) 给出了标准实高斯下的 Segal–Bargmann 等距。取
  $$
  Sf(z)=E_g f(g)\exp\{\langle z,g\rangle-\langle z,z\rangle/2\}
  $$
  即是文中的变换，双线性积不取共轭。单侧稿的 $F_u$ 是对第二个观测变量施加该变换，$H_u$ 是先中心化再白化的同一变换。对较小复协方差的收缩是添独立圆高斯后用条件 Jensen 的直接推论。
* [Wu 与 Yang，式 (2.28)–(2.30)](https://arxiv.org/pdf/2104.07317#page=27) 同时列出实 Hermite 的正交、$H_j(y)=E(y+iG)^j$ 和高斯平移下对单项式的无偏性。因而对多项式，$P\mapsto E_{G'}P(y+iG')$ 的逆等距直接由正交得到。常数补充稿中增长界、可积性与两次迭代需要另行说明。
* [Stefanski 1989，期刊摘要摘录](https://www.tandfonline.com/doi/abs/10.1080/03610928908830159)及[作者单位报告索引摘录](https://repository.lib.ncsu.edu/server/api/core/bitstreams/83305d4c-ecd2-4c06-87d8-6387d46fbd16/content)早已指出正态均值的非线性函数可无偏估计须满足整性条件。[Novick 与 Stefanski 2002，期刊摘要摘录](https://www.tandfonline.com/doi/abs/10.1198/016214502760047005)及可直接复查的 [Li 与 Huang，§3.2 的 MC-1 至 MC-4](https://people.stat.sc.edu/huang/research_files/LiHuang_2019.pdf#page=4)使用实观测加独立虚高斯，取实部以校正测量误差中的整函数得分。本项目的 $f$ 只要求 Borel 有界，须先进行条件高斯平滑，再同时处理随机设计和均值平移。直接把 $C(Y)$ 当作合法协方差不成立。
* [Notarnicola，§3.3.1 及定理 3.12](https://arxiv.org/pdf/2109.13749#page=16) 研究 Mehler 型矩阵高斯耦合和矩阵 Hermite 的混合矩。实样本条件均值 $C(x)U$ 与条件协方差 $I-C(x)C(x)^\top$ 是标准高斯回归。该定理不包含从带噪参数输入到任意规则的比较。
* [Cai 与 Low，§4.1 的多项式构造](https://arxiv.org/pdf/1105.3039#page=13)用 Chebyshev 近似与 Hermite 无偏化估计正态均值的非光滑泛函。常数补充稿的标量下界使用了相近工具，选择一个固定有界样本规则，其均值是 $(2-\theta x)^{-1/2}$，再以 $j\asymp n$ 的 Chebyshev 系数检验平移规则均值的近似精度。创新候选是全目标比较常数满足 $\Lambda_n-1=e^{-\Theta(n)}$ 的特定结论。它不意味着某个固定 Toeplitz 目标也有严格风险分离。

**最宜强调的证明步骤。** 用 $U+iW$ 使 $z\mapsto A(z)(U+iW)$ 成为唯一需要截断的设计。先保留逆热平均，再把条件复高斯补到一个与 $(U,W)$ 无关的固定方差，才可在非负积分中去掉好事件指示。随后第二次逆热等距把 $X(B+iW)$ 的代价从直接 Jensen 得到的系数二降为一。连同 $R=I-XX^\top$，得到充分条件 $2\kappa^2+\sigma^2 K^2<1$ 与风险因子 $1/p_D$。不声称此门槛最优。

### 2.2 与统计实验比较和通道次序的关系

[Polyanskiy 与 Wu，命题 14–15](https://arxiv.org/pdf/1508.06025#page=18)处理 less noisy 次序、相对熵和擦除信道。[Makur 与 Polyanskiy，定理 1](https://arxiv.org/pdf/1609.06877#page=7)给出 $\chi^2$ 散度刻画。[通道次序附记](channel-order.md)说明全目标逐点风险界也可用贝叶斯均方误差表述。若 $s=1/\Lambda$，令增强平移通道以概率 $s$ 输出原平移结果，以概率 $1-s$ 直接给出参数，分支可见。该增强通道在 less noisy 意义下支配跨块样本通道。一般对偶和通道判据应归入已有理论。单侧引理提供的是一族具体的连续高斯通道与可计算的 $s$ 下界。

这里必须区别三种强度。单项极小极大风险只对一个目标取最优规则。全目标逐点界允许 $Q_f$ 依赖 $f$，但不能依赖未知参数和目标。Blackwell 支配或小 Le Cam 亏损要求由一个随机化核生成另一实验的分布或近似分布。本文构造可以使用带符号的复积分，后者没有从证明中得到。

## 3. 高斯协方差与平移实验有多接近

### 3.1 最接近的一般高斯化定理

[Butucea、Meister 与 Rohde，§2.1 式 (1)](https://arxiv.org/pdf/2410.05751#page=3)、[定理 1 式 (24)](https://arxiv.org/pdf/2410.05751#page=11)及[定理 2](https://arxiv.org/pdf/2410.05751#page=12)研究一般高斯向量的协方差实验与高斯化实验的 Le Cam 渐近等价。其高斯化比单一平方风险控制强得多。为免把论文中的向量维数与本项目样本数混同，设堆叠后总维数为 $N$。定理要求谱统一上下有界、协方差族可由已知 $K_N$ 维线性空间以白化 Frobenius 误差一致逼近到 $o(1)$，还要求 $K_N^{10}\log N/N\to0$ 等条件。原定理中的全局实验也不是自动等于本稿固定白噪声的平移模型。

**为何即使谱良好也不能直接援引该定理。** 这个维数检验由本页给出。若一族协方差含 $I\pm t V_h$，$1\le h\le D$，$V_h$ Frobenius 正交归一且 $t>0$ 固定，独立重复 $n$ 次。堆叠后 $W_h=I_n\otimes V_h/\sqrt n$ 仍正交归一。若正交投影 $P$ 的逼近误差一致为 $o(1)$，在统一谱上界下普通 Frobenius 误差也为 $o(1)$。将两个符号的误差相减有
$$
 \|(I-P)W_h\|_F=o(n^{-1/2}),\qquad
 \operatorname{rank}P\ge\sum_h\|PW_h\|_F^2\ge D(1-o(1)).
$$
在 v15 的检验点可取 $D=d=j^8$，令第 $h$ 条完整滞后上的位移为 $\pm1/(4\sqrt{c_h})$，$c_h=(2-\mathbf1_{h=0})m_h$。完整矩阵增量的绝对行和至多 $1/2$，正负均可行，样本子矩阵恰给出 $t=1/4$ 的这些方向。即便只取这个谱良好的子族，$N=np\le j^{10}$，上述 $K_N$ 门槛也不成立。在 v15 矩阵球中取 $p\times p$ 对称矩阵的全套归一化坐标，$D=p(p+1)/2$，同样能看出 $p\gg n$ 时门槛失效。这排除了该定理按堆叠原始实验的直接套用，不排除另作充分降维和不同证明。

### 3.2 一个检验单侧条件的连通矩形族

这是本页为比较假设构造的例子。它不要求 Toeplitz 结构。令 $k=n^2,\ l=n^3,\ m=\lfloor n/4\rfloor$，行列从零编号。矩形矩阵 $B(x)$ 的第 $i$ 行仅在
$$
       J_i=\{i,i+1,\ldots,i+m-1\}\pmod{k}
$$
中放置独立坐标，其余为零。参数维数 $D=lm$，限制 $\|B(x)\|_{\rm op}\le1$。取 $C(x)=A(x)=\theta B(x)$，$\sigma>0$ 固定，$\theta>0$ 取足够小的固定数。$m\ge2$ 时相邻窗口有交集，二分支撑图连通。

对 $k\times n$ 矩阵 $Z=U+iW$，独立标准实高斯作为实部与虚部。每一行只读本行的 $m$ 个参数，各行输出的 Frobenius 平方相加，故精确地
$$
 \sup_{\|z\|_2=1,\ z\in\mathbb C^D}
       \|A(z)Z\|_F=\theta\max_i\|Z_{J_i,:}\|_{\rm op}.
$$
在 $\mathbb C^m,\mathbb C^n$ 的单位球面上各用一个 $1/4$ 网，基数至多 $9^{2m}$、$9^{2n}$。固定网点对的复双线性读数模超过 $t$ 的概率为 $e^{-t^2/2}$，网格还原算子范数损失至多二。并集界故给
$$
 \Pr\{\max_i\|Z_{J_i,:}\|_{\rm op}>2t\}
 \le l\,9^{2(m+n)}e^{-t^2/2}.
$$
取 $t=5\sqrt n$，右侧充分大 $n$ 时为 $O(e^{-c n})$。于是[常数补充稿](one-sided-constants.md)的 $K=10\theta$ 可用，$2\theta^2+100\sigma^2\theta^2<1$ 即有全目标比较因子 $1+O(e^{-cn})$。

反向的输入平方和为 $\sum_h A_h^\top A_h=\theta^2nm I_k$，输出平方和为 $\theta^2m I_l$。若把矩阵转置，取一个固定输出行的全部 $nm$ 个系数，设计范数至少为一列 $nm$ 维标准高斯的长度乘 $\theta$，典型为 $\asymp\theta n$。要求两侧均为 $O(\sqrt n)$ 的直接判据不适用。再取 $B$ 前 $k$ 行为单位阵，其余为零，$\|C\|_F^2=\theta^2n^2$。零点与此信号相距 $\theta n$，故也不存在一个固定中心使整个跨块族的平方 Frobenius 半径为 $O(n)$。本例仅区分直接充分条件。它不排除按参数或观测分块的其他处理办法。

### 3.3 相似问题中的其他限制

| 可直接核对的来源 | 适用对象与缺口 |
|---|---|
| [Gao、Ma 与 Zhou，定理 3.1](https://arxiv.org/pdf/1409.8565#page=7) | 稀疏典型相关分析也使用带跨协方差的高斯模型。目标是典型方向的预测损失，需结构约束。没有通用规则转移 |
| [Bresler 与 Harbuzova，定理 1.2、1.3](https://arxiv.org/pdf/2503.02802#page=10) | 稀疏尖峰协方差与 Wigner 的平均情形计算归约。信号先验、秩和保留的性质均有特别设定 |
| [Koltchinskii，定理 2.3](https://arxiv.org/pdf/2205.10280#page=9)及 [Chang 与 Kuchibhotla，定理 2.1](https://arxiv.org/pdf/2604.01470#page=10) | 协方差或 Banach 空间均值的光滑泛函纠偏。分别涉及有效秩、导数或 Taylor 余项。不能把任意有界样本规则直接代入并获得乘法风险界 |
| [Ozminkowski、Jiang 与 Neykov，定理 4.1](https://arxiv.org/pdf/2610.10840#page=14) | 约束下鲁棒协方差的局部度量熵界，估计被观测协方差，样本量有局部熵门槛。本项目只看子矩阵，损失却在全矩阵上 |
| [Hammami，定理 5.2](https://arxiv.org/pdf/2612.01712#page=6) | 已知各向异性噪声的高斯位置族有双度量模量下界。可用于研究平移中介，不能直接替代与协方差的逆向比较 |
| [Zhu 等，§2、定理 1 和 4](https://arxiv.org/pdf/2611.02914#page=5) | 用耦合极小极大风险比研究降维后的高斯序列实验，涉及标量线性目标、绝对损失和截断。说明风险比本身已有研究 |
| [Yang 与 Wu，定理 5.1](https://arxiv.org/pdf/2612.16060#page=10) | 随机效应协方差草图中，两个实验可有相同成对 KL 而极小极大风险随重复次数改变排序。模型与本项目不同，但说明用局部 Fisher 或成对 KL 替代全规则转移需额外论证 |

### 3.4 固定维严格 Fisher 门槛的额外核对

[固定维补充稿](fixed-fisher.md)考察仿射正定高斯协方差族与固定噪声的平移族。参数域紧凸、有内点，两边维数固定。当 $\rho=\sigma^2\sup_x\|I(x)\|<1$，推导给出全目标乘法常数的指数超额。$\rho>1$ 时常数下极限至少为 $\rho$。这项草案尚未获独立核查，临界等号也未解决。

[Mu、Pomatto、Strack 与 Tamuz，定理 1](https://arxiv.org/pdf/1906.02838#page=7)刻画有界二元实验在大样本下的 Blackwell 排序，使用 Rényi 散度及一般位置条件。[Lou、Bresler 与 Pananjady，定理 1](https://arxiv.org/pdf/2402.07717#page=12)对 Laplace 位置族到高斯位置族给出总变差意义的近似归约。它们为比较强度和不同误差口径提供了对照。固定维稿允许连续参数和无界对数似然比，目标为乘法平方风险对所有真值和规则的统一控制。它用严格信息余量控制局部整函数极限，另以仿射协方差的全局相对熵界排除远参数的损失。这两步缺一不可。目前没有检出同一严格门槛和指数余量结论，仍需针对统计试验的相对亏损与信息顺序专门复核。

## 4. 从已知矩阵工具到项目中的具体断言

### 4.1 分拆、似然与设计

* [Bandeira、Banks、Kunisky、Moore 与 Wein，会议版命题 65](https://proceedings.mlr.press/v134/bandeira21a/bandeira21a.pdf#page=61)给出一般尖峰 Wishart 模型的低次似然投影与行列式生成函数。[Okounkov 与 Olshanski，定理 6.7](https://arxiv.org/pdf/q-alg/9605042#page=27)给出高阶 Capelli 算子的移位 Schur 特征值。v15 值得说明的地方在于按分拆形状保留或截断、移动中心时控制误差并转成逐点决策风险。精确的先例和参数约定见[早期分拆查新](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/literature-shape.md)。
* [Bandeira、Kunisky、Nizić-Nikolac、Pesenti 与 Wang，定理 2.1、推论 2.4](https://arxiv.org/pdf/2610.01982#page=13)给出 Fock 空间算子表示及矩阵浓度界。[Bandeira、Lucca、Nizić-Nikolac 与 van Handel，定理 2.4–2.5](https://arxiv.org/pdf/2412.18468#page=5)给出解耦矩阵混沌的系数展开界。前者是方法来源，后者直接代入可能在主项上损失维数对数，见 [v15 旧查新 §1.2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/literature.md) 的对称矩阵算例。
* [Eftekhari、Yap、Rozell 与 Wakin，定理 2](https://arxiv.org/pdf/1210.3395#page=8)研究重复块对角的次高斯随机投影。将 $A(z)$ 逐行堆叠，右乘 $G$ 的确就是这样的重复投影，不能将这一设计类型称为新发明。其定理控制给定基中的所有稀疏向量，代价涉及块相干性、稀疏度和对数。新[矩形设计稿](fwd-rectangular.md)控制一个固定子空间的 Gram 偏差，候选贡献是对每个固定整数 $k\ge2$，高阶矩界中出现
  $$
        C_k\big[b+(2s+2)c^{1/k}\big],\quad
        b=1\vee\|\textstyle\sum_h A_h A_h^*\|,\quad
        c=1\vee\|\textstyle\sum_h A_h^* A_h\|.
  $$
  $b$ 是输出端的负载，$c$ 是输入端的负载。当参数维数相对列数是任意固定多项式时，这个估计使输入端项可被吸收。
* [Xu、Fu、Qiao 与 Tao，§9 定理 9.3](https://arxiv.org/pdf/2609.14266#page=31)也讨论 Gram 误差消失的门槛，模型以固定高斯张量网络与割参数为基础。[Zhao，定理 1.1](https://arxiv.org/pdf/2607.16724#page=1)给出 Banach 值解耦高斯混沌的分拆矩估计，其中空分拆项仍含待估算子的期望范数。两者都不能只凭定理陈述立即得到上式对任意矩阵子空间的有向负载界。后续若把矩形矩界单独成文，应再核对是否存在通过其他代换直接推出上式的途径。

### 4.2 同差和采样几何

* [Averkov 与 Langfeld，命题 1.1](https://arxiv.org/pdf/1412.7676#page=3)明确给出 $S\oplus T$ 与 $S\oplus(-T)$ 同差，且刻画何时非平凡。这个构造机制早已有之。
* [Eldar、Li、Musco 与 Musco，定义 4.1 及定理 4.3](https://arxiv.org/pdf/1905.05643#page=14)讨论稀疏尺的覆盖系数和估计算法的谱范数误差。[Sarangi 等，定义 III.1](https://arxiv.org/pdf/2301.01734#page=5)的差分共阵冗余系数也是各滞后重数倒数之和。它们清楚表明重数统计量的重要性。
* [Chachlakis 等，式 (26)](https://arxiv.org/pdf/2010.11073#page=7)在互质阵列中最小化有限样本的线性合并器均方误差，并对来向参数平均。高阶乘积相关和均方误差作为设计标准都已有先例。
* [Cheng 与 Chen，定理 5.8 式 (5.5)](https://arxiv.org/pdf/2606.11110#page=15)以逐滞后重数加权的二次和控制谱打包代价，研究定阈值一比特稀疏尺的算子范数问题。它与本稿 $x_h=\sqrt{c_h}(t_h-t_h^0)$ 的信息度量很接近。定理没有比较所有实现同一重数表的未量化样本实验，也没有在完整矩阵平方 Frobenius 损失下作全规则转移。

## 5. 对继续研究的约束

1. **用同一平移中介比较两个方向。** 若 [正向三次维数稿](fwd-cubic.md) 与 [逆向三次维数稿](reverse-cubic.md) 的依赖链都通过复核，交集 $d\le K n^3$ 中已有任意点数的控制，在 $d=j^8,n=j^3$ 处更只需要 v15 迭代正向与新逆向。若用 [分组先验稿](rev-eta.md) 的 $\eta^{-3/2}$ 改进，须另核其先验支撑和分组条件。切勿仅从逆向范围推出双向范围。
2. **完整相变仍需另外的论证。** 在固定正半径下，若取两向三次方端点，和小样本上界 $1+np^2r^2/d^2$ 合用即可将全样本充分范围推进至 $p=O(d^{5/6})$，相应 $Q=O(d^{2/3})$。因为 $n<d^{1/3}$ 时附加项至多 $p^2r^2/d^{5/3}$。这只是条件推论，没有排除更密预算和更小样本中的额外几何效应。
3. **检验更强的比较命题时先看贝叶斯版本。** 若能找到先验和有界目标使两个后验均方误差的比无界，就能否定相应的全目标比较。反过来，一个两点先验或单一线性目标不能验证对所有先验的比较。反驳加强命题也未必会推翻原有的 Toeplitz 线性目标。

## 6. 检索范围和限度

通过公开网络、arXiv 标题摘要检索及全文语义检索交叉定位，以上数学陈述按原文中可读取的定义、公式或定理核对。检索词群包括 homometric sets / sparse rulers / difference coarray / risk、Gaussian covariance experiments / shift / Wishart / Le Cam、less noisy / MMSE / chi-square / erasure、Segal–Bargmann / Mehler / imaginary Gaussian / unbiased estimation、matrix chaos / repeated block diagonal / covariance sketches / tensor networks。对期刊全文访问有限的早期测量误差论文，本次只能从公开检索获得摘要或报告片段，出版商全文和大学库报告未能直接打开，并用可读后续论文的实际公式核对方法。2026 年的多项来源是预印本，检索结果不保证覆盖付费数据库、未索引论文、其他语言学位论文或同期未公开研究。各原文链接所列 PDF 页数以查阅版本为准，后续更新优先按定理和式号定位。

建议对外只主张已经给出在指定条件下成立的比较、构造与证明。可说明在所查文献中未发现相同结论，保留经典方法的明确引用。上述查新没有对整条证明链、数值常数或全部文献做形式化验证。
