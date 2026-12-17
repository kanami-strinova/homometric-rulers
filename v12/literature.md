# v11 查新与建议引用

核对对象为[四段稿](../v11/four-regimes.tex)和[实验比较札记](../v11/transfer/README.md)。检索日期为 2026 年 12 月 17 日。页码按链接 PDF 的文件页，个别文章的期刊页码另计。

**最值得保留的是整条统计结论。** 在一族指定完整重数表上，所有实现、全部样本量、全部给定半径与三对角中心同时有匹配的四段风险。仅在这类尺上，预算损失可达整整一个对数，而真实类内比值仍有界。未检出相同结论。一般同差风险比是否需要这一对数仍然开放。

**可以增强对预算的解释。** [另附短证明](low-degree.md)说明，在观测基点谱下界为正常数时，$G$ 与全部样本二次估计量的最佳风险同阶。平台中 $q^2L\le nr^2\le K$ 的那一段，次数固定的原始样本多项式也会遭受对数损失。这个推论使用现成工具，不宜包装成新的统计下界方法。

## 一、频率引理到底多了什么

记 $v_k=(\cos(2\pi kb_j/W))_{j\le K}$，$C_q=B_\infty^K\cap\sqrt q\,B_2^K$。通过支持函数和对偶性，
$$
 h_{C_q}(z)=\inf_{z=x+y}\{\|x\|_1+\sqrt q\,\|y\|_2\}
 =K(z,\sqrt q;\ell_1,\ell_2)\asymp A(z).
$$
因此 F1 可等价表述为 $\operatorname{conv}\{v_k:0\le k<W\}\supset cC_q$。这里取普通凸包。若左边换成绝对值最大值，就只需对称凸包。当前统计证明实际上只用到了后一个较弱版本。

| 已有结果及定位 | 与 F1 的关系 |
|---|---|
| [Montgomery-Smith，The Distribution of Rademacher Sums，第 2–3 页主定理及前面的 Holmstedt 公式](https://stephenmontgomerysmith.github.io/preprints/tail.pdf#page=2) | 排序后前 $q$ 项的绝对值和加上 $\sqrt q$ 倍尾部二范数，是标准插值泛函的等价式。对于独立随机符号，沿一个非零方向超过常数倍 $A(z)$ 的单侧概率至少 $c e^{-Cq}$。这给出尺度，尚未构造周期频率。|
| [Mendelson、Pajor 与 Rudelson，定理 1.4，转述此前的随机多面体结果](https://public.websites.umich.edu/rudelson/papers/random_%2B1-1_polytopes.pdf#page=4) | 令其维数为 $K$，顶点数为 $W$。因 $\log(2W/K)\asymp q$，对独立随机符号行的对称凸包，所需包含关系已有证明。F1 的所有行由同一批整数频率按模 $W$ 倍乘生成，彼此高度依赖，且要求单侧最大值。行独立的结论不能原样套用。|
| [Radomskii，§2 定理 2.1–2.2 及中间的单侧讨论](https://arxiv.org/pdf/2109.10116#page=3)，[Bourgain，Sidon Sets and Riesz Products，§2 主定理](https://www.numdam.org/item/10.5802/aif.1003.pdf#page=3)，[Asmar 与 Montgomery-Smith，定理 1.3](https://arxiv.org/pdf/math/9201235#page=3) | 间隙频率、Riesz 乘积、单侧控制、Sidon 级数与独立符号的分布比较都有前例。分布比较的常数依赖 Sidon 常数。$K\gg\log W$ 时统一的全 $\ell_1$ 控制不可能，见下文符号测试。|
| [Bourgain 与 Lewko，定理 2–5](https://arxiv.org/pdf/1504.05290#page=2)，[Bourgain 选择定理的阐释，定理 1.3](https://arxiv.org/pdf/2504.18533#page=3)，[Ryou，定义 1.3 与定理 1.4–1.5](https://arxiv.org/pdf/2110.07135#page=3) | $\psi_2$、$\Lambda(p)$、$\Lambda(\Phi)$ 关注指数可积性或 $L^p$、Orlicz 范数的上界。固定 $p$ 的选择定理中常数还依赖 $p$。F1 需要所有系数的峰值下界，不要求高阶矩满足次高斯上界。|
| [Li、Queffélec 与 Rodríguez-Piazza，§1、定理 2.5–2.6](https://arxiv.org/pdf/0912.4214#page=18)，[Fan、H. Queffélec 与 M. Queffélec，定理 1.7](https://ems.press/content/serial-article-files/47663#page=9) | 这些随机整数薄集结果包含 $p$-Rider 或 $p$-Sidon 型控制。Rider 界涉及额外随机化的平均，固定 $p>1$ 的 $\ell_p$ 下界即使逐向量成立，对恰有 $q$ 个单位项的向量也只给 $q^{1/p}$，而 F1 要求 $q$。|
| [Kashin、Konyagin 与 Temlyakov，定理 4.1、推论 4.1](https://arxiv.org/pdf/2104.01229#page=20) | 随机频谱相近，结论的量词不同。他们证明任意较小采样网格上都存在被低估的多项式，比较的是采样最大值与连续最大值之比。这里固定整个周期网格，对每个多项式统一下界其网格最大值。|
| [Burstein、Iosevich 与 Krause，定理 1.1、§1.3 及 §2](https://arxiv.org/pdf/2609.12566#page=4)，[同组另一篇，定理 1.1 与 §4 式 (4.1)](https://arxiv.org/pdf/2610.39025#page=8) | 证明手法尤其接近。已有对更新记录作联合概率估计、用势函数控制更新费用、用指数权重调整密度的工作。目标分别为 $\Lambda(p)$ 范数上界与大子系统的 $L^2/L^1$ 比较。未见这里的截断 Riesz 乘积、按系数大小控制每个前缀的失败比例、最后恢复全部系数的同一结论。两篇均按预印本看待。|

### 两条应当主动说明的短推论

**经典方法可到 $q/\log q$。** 取 $s=\lfloor c q/\log q\rfloor$。独立均匀选频后，存在非零整数关系 $\sum a_j b_j\equiv0\bmod W$ 且 $\sum|a_j|\le 2s+1$ 的概率至多 $(2K+1)^{2s+1}(2s+1)/W=o(1)$。指定关系后固定其余频率，任一非零系数对应的同余方程至多有 $2s+1$ 个解。于是可选一批频率，使所有方向的前 $2s+1$ 阶矩与独立均匀角的余弦和一致。

对独立余弦按符号取条件均值，再用 Jensen，其 $2s$ 阶范数至少为独立符号和的 $2s$ 阶范数乘 $2/\pi$。上引 Montgomery-Smith 尾界给出 $\gtrsim A_s(z)$，其中 $A_s$ 用 $s$ 代替 $q$。奇阶矩为零，故若 $X=\langle z,v_k\rangle$，均匀取 $k$，有
$$
 \max_k X\ge 2^{-1/(2s+1)}\|X\|_{2s+1}\gtrsim A_s(z).
$$
若试图把 $s$ 提到 $q$，由于 $\binom Kq>W$，两个不同的 $q$ 元子集必有相同的模和。因而精确无短关系的论证不能给出所需阶数。对平坦向量，改用 $s$ 会少 $\sqrt{\log q}$ 的幅度，平方风险控制就会少一个 $\log q$ 因子。这说明为什么要单独保留 F1 的证明。

**从稿件自身还可读出单侧尾界。** 对归一化后网格向量，末步有 $0\le w\le e^q$、$\langle w\rangle\le2$、$\langle wS\rangle\ge c_0 A(y)$ 和 $|S|\le K$。故满足 $S\ge c_0A(y)/4$ 的行比例至少 $c_0A(y)/(2Ke^q)$。按 F4 补回跳过项并去掉网格误差，对每个非零向量都有
$$
 W^{-1}\#\{k:\langle z,v_k\rangle\ge c A(z)\}\ge e^{-2q}.
$$
这使与独立符号尾界的比较更直观。它是从现稿得到的加强，未声称双侧分布等价。

再作两个量级检查。随机符号系数经 Hoeffding 与并集界可选得 $\max_k|\langle z,v_k\rangle|\lesssim\sqrt{K\log W}$，所以无法对全体方向以统一常数控制 $\|z\|_1=K$。反过来，取全一向量时第零行恰为 $K$，故 $L^q$ 范数至少 $KW^{-1/q}\asymp K\gg\sqrt{Kq}$，也排除了直接假设统一次高斯矩上界的路线。

## 二、四段风险的最接近先例

1. **同差构造。** [Averkov 与 Langfeld，命题 1.1](https://arxiv.org/pdf/1412.7676#page=3) 已给出 $R\oplus V$ 与 $R\oplus(-V)$ 的同差性。稿件值得区分的是将 $K$ 个特定低重数位置嵌进完整尺、保证其余滞后有足够多的代表，并用 $1+z+z^3$ 的负实根约束同表的每一种实现。直和翻转本身属现成方法。
2. **逐滞后覆盖与样本复杂度。** [Eldar、Li、Musco 与 Musco，定义 4.1、定理 4.3 和 4.5](https://arxiv.org/pdf/1905.05643#page=14) 研究固定尺、按相同距离平均的估计量及任意算法的相对谱范数样本下界。[Sarangi 等，定义 III.1 和定理 1](https://arxiv.org/pdf/2301.01734#page=5) 用重数倒数和研究共阵协方差误差。两者都提供直接的历史背景，覆盖量与有 Frobenius 权重和总能量限制的 $G$ 不完全相同。
3. **固定尺附近的极小极大下界。** [Cheng 与 Chen，定理 5.8、推论 5.9](https://arxiv.org/pdf/2606.11110#page=15) 用重数加权的观测距离、单位阵附近的扰动和 Fano 检验。其[注 5.12](https://arxiv.org/pdf/2606.11110#page=17) 明说有关下界也限制未量化观测。另见 [Xu 与 Yang，定理 17](https://arxiv.org/pdf/2412.12678#page=11) 及[附录 D](https://arxiv.org/pdf/2412.12678#page=23)。这些先例使“首次固定尺局部下界”很难成立。其目标是谱范数精度，未给出全样本、全同差类的平方 Frobenius 四段公式。
4. **稀疏与稠密机制。** [Donoho 与 Johnstone，定理 3](https://web.stanford.edu/dept/statistics/cgi-bin/donoho/wp-content/uploads/2018/08/mrlp.pdf#page=3) 已给出高斯序列 $\ell_p$ 球的稀疏渐近风险。取 $p=1$，维数 $K$，单位球噪声 $\sigma=1/\sqrt u$，再乘回 $r^2$，在其条件 $K/\sqrt u\to\infty$、$\log(K/\sqrt u)=o(u)$ 下得到 $r^2\sqrt{\log(K/\sqrt u)/u}$ 的量级，解释四段公式中第二段内部的尺度。该定理不直接处理端点、相关的样本乘积、Toeplitz 算子约束或 $r^2/q$ 平台。相应的线性估计局限可参照 [Cai 综述式 (12)–(17)](https://arxiv.org/pdf/1203.4911#page=5)。
5. **另一种协方差问题也有四种情形。** [Yang 与 Wu，推论 4.4、定理 5.1](https://arxiv.org/pdf/2612.16060#page=9) 研究随机效应回归中的共享子空间。高信号下分四类的变量是任务大小相对秩的关系，比较的设计甚至可有相同的两两 KL 散度而风险次序反转。v11 固定重数表，按 $nr^2$ 在同一设计上分段，且结论是类内风险同阶。两种模型和结论需分开。

**哪些步骤是短推导。** 给定 F1 和计数 (3)，联合误差集合落在常数倍 $r B_1^K+(r/\sqrt q)B_2^K$ 的思路来自上述插值对偶。严格地说，稿内出现的是半径受控二阶矩的随机集合。把头部误差用坐标最大值乘 $\ell_1$ 范数、尾部用 $\ell_2$ 范数平方控制，即得中间风险上界的形状。稀疏多重检验与稠密符号超立方体是经典工具。非平凡环节是如何在同一真实采样问题内获得限制、压住非例外项、同时实现两种下界。这些单项相似性不足以直接推出整条定理。

## 三、实验比较札记

| 位置 | 可核对的先例及判断 |
|---|---|
| [满秩 §1.1，式 (3)](../v11/transfer/full_rank.md) | **有直接前例。** [Zinn-Justin，命题 3 式 (3.1)](https://arxiv.org/pdf/0907.2719#page=5) 就是奇指标 Jucys–Murphy 乘积按配对圈数展开的恒等式。[Matsumoto，命题 3.1、定理 4.1](https://arxiv.org/pdf/1001.2345#page=8) 给出对称化版本及内容数谱。作用到 $p$ 维张量时分拆的行数至多 $p$，每格的修正内容数 $2j-i-1\ge1-p$，故乘积下界可直接推出。仍要核实 Hermite 归一化、对所有基点选同一无偏统计量和向任意有界规则的传递。|
| 满秩 §2.1，式 (6) | **可由已有框架短推。** [Jung、Schmutzhard 与 Hlawatsch，式 (10)–(12)](https://arxiv.org/pdf/1210.6516#page=7) 将似然比的内积与均值函数的再生核空间联系起来。[Roos，式 (2.2) 和 §§3.1–3.3 的 III 型域](https://arxiv.org/pdf/math/0410109#page=7) 给出对称复矩阵球的加权 Bergman 核。以概率归一，指数为权重指数加 $p+1$，代入 $a=n/2-p-1$ 正得 $\det(I-WX^*)^{-n/2}$。高斯似然比内积给出同一核，作正交投影即可。|
| 满秩 §2.2–2.3，式 (7) 及后续 | **未查到同一完整推论。** 复高斯噪声的圆对称平均、酉合同分解、正关联是经典技巧。把条件截断高斯的全纯二阶矩用矩阵球积分控制，再把任意估计规则传回另一把尺，是最需要说明的组合。它比较的是特定平方损失的风险，不推出统一的实验随机化支配。|
| [随机子尺](../v11/transfer/thinning.md) 与 [双端白化子空间](../v11/transfer/whitened_thinning.md) | 匹配抽稀、低频平滑截取、不同样本相乘均有通用原理。本轮未检出直接给出 $b_A^2 b_B\Lambda$ 或 $b_A^6 b_B\Lambda_{\rm w}$ 的现成比较定理。它们是充分上界，未说明小样本中的这些幂次必要。|

几个容易误用的先例也值得列出。

- [Golubev、Nussbaum 与 Zhou，定理 1.1–1.2](https://arxiv.org/pdf/0903.1314#page=3) 在平滑谱类上研究完整平稳序列与频域、白噪声实验的渐近等价。这里是两种固定坐标投影下的有限样本风险比较。
- [Rácz 与 Richey，定理 1.1–1.2](https://arxiv.org/pdf/1611.05838#page=2) 研究特定 Wishart 与 GOE 分布的总变差，临界自由度为矩阵边长的三次方。这个门槛不能用来否定或证明只要求样本数与观测点数同阶的风险转移。
- [Ozminkowski、Jiang 与 Neykov，定理 4.1 和注 4.2–4.3](https://arxiv.org/pdf/2610.10840#page=14) 以局部熵研究星形约束下受污染高斯协方差估计。即使考虑无污染极限，他们量度的对象仍是观测协方差本身。稀疏尺还要恢复未观测的全矩阵，观测距离权重与目标损失权重不同。

## 四、建议如何表述贡献

若篇幅只能增加一段，优先标明 $A$ 的经典来源、独立符号多面体与这里的周期行之间的差别、固定尺谱范数下界以及同差直和先例。将核心主张限定在一族具体实现的四段平方风险与独立于实现的比较上。另可将 F1 作为单独的有限循环群结果，保留其全系数、单侧、频率数和模数这四个限定。

本轮使用公开网页和可读论文，检索包括 Sidon / Rider / $\Lambda(p)$ / Orlicz、K-functional、random polytopes、Fourier quotient property、sampling discretization、homometric rulers、coarray redundancy、Toeplitz minimax、covariance sketches、Wishart、Bergman kernel、low-degree estimation 等组合。未覆盖付费引文数据库、所有非英文文献与未公开稿件。未检出相同结论不构成首创证明，近期预印本也可能改版。
