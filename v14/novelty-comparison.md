# 高斯协方差与平移实验的专项查新、维数下界和跨块核查

2026 年 12 月 17 日。核对 [comparison.md](comparison.md)、[universal-A.md](universal-A.md) 及 [cross.md](cross.md) 第 4–5 节。下文 $d$ 为独立协方差方向的个数，$p$ 为每次观测的向量维数，$n$ 为独立样本数。第 1、3、4 节包含本次由稿件和公开工具推出的补充结论，尚待独立审查。

**建议保留主比较。** 本轮未发现能直接给出所列有限样本风险比较的现成定理。最接近的通用先例是 Butucea、Meister 与 Rohde 对协方差矩阵作高斯近似的一般方案。其第 2 节比题名所说的局部平稳时间序列更广，宜主动引用。已有结论的维数要求、噪声形式和比较准则与本稿有实质差异。

**有一条可以单独核对的下界。** 若要对任意正交归一协方差方向、任意有界目标保证无损失的 $\mathcal M\le\mathcal G_\sigma$，则 $n<\lfloor\sqrt d\rfloor$ 已有反例，甚至可取凸参数集、良态协方差和多项式目标。它与 $\sqrt{d\log(4d)}$ 的充分条件只差一个平方根对数。若 [chaos.md](chaos.md) 的改进通过复核并用于第一方向，这个一般命题的样本门槛即达正确量级。该反例不限制只估计线性目标的版本，也不能推出同差尺的风险比发散。

## 1. 一般无损比较的样本量下界

取整数 $k\ge2$，$p=2k,\ d=k^2$，$0<\rho\le1/2$ 固定。令 $Q$ 遍历实 $k\times k$ 算子范数单位球，取
$$
 \Sigma_Q=\begin{pmatrix}I_k&\rho Q\\\rho Q^\top&I_k\end{pmatrix},
 \qquad x=\sqrt2\,\rho\,\operatorname{vec} Q,
 \qquad a(Q)=\det Q .
$$
这里 $V_{ij}=(e_i e_{k+j}^\top+e_{k+j}e_i^\top)/\sqrt2$，故 $\Sigma_Q=I_p+D(x)$，$V_{ij}$ Frobenius 正交归一。谱在 $[1/2,3/2]$ 内，$|a(Q)|\le1$。对任意 $1\le n<k$ 及任意固定有限 $\sigma>0$，同一目标的平方风险满足
$$
 \boxed{\mathcal M=1>\mathcal G_\sigma.}                         \tag{A}
$$

**协方差端。** 先验限制到正交群 $O(k)$ 上的 Haar 概率。等价生成方式为先取两个独立的标准实高斯 $k\times n$ 矩阵 $V,W$，再观察
$$
       (U,V),\qquad U=\rho QV+\sqrt{1-\rho^2}\,W .
$$
固定 $V$，因为 $n<k$，存在保持 $V$ 的每列不变且行列式为 $-1$ 的反射 $R$。在 $Q\mapsto QR$ 下，Haar 测度不变，$U$ 不变而 $\det Q$ 反号。故给定观测后目标的条件均值为零，Bayes 风险为一。常零规则在整个算子球上风险至多一，因而 $\mathcal M=1$。还可读出，按 $\det Q=\pm1$ 分开的两份先验诱导完全相同的协方差样本混合分布。

**平移端。** 观测等价于 $Y=Q+\sigma G/(\rho\sqrt{2n})$，其中 $G$ 各元独立标准实高斯。行列式的多线性和列独立性给出 $\mathbb E_Q\det Y=\det Q$。取
$$
 H=\sup_{\|Q\|_{\rm op}\le1}\mathbb E_Q(\det Y)^2 .
$$
由紧致性和高斯有限阶矩，$1\le H<\infty$。采用 $\widehat a=(\det Y)/(2H)$，则
$$
 \sup_Q\mathbb E_Q(\widehat a-a(Q))^2
 \le\sup_Q(1-H^{-1})(\det Q)^2+\frac1{4H}
 \le1-\frac3{4H}<1 .
$$
这证明 (A)。对非平方数 $d$ 可取 $k=\lfloor\sqrt d\rfloor$，另加 $d-k^2$ 个独立对角方向及参数，每项变动至多 $1/2$，目标忽略附加参数。下界固定附加参数为零，上界忽略相应坐标即可。这样仍有 $d$ 个自由参数。严格差值可以很小，不能把 (A) 写为无常数倍比较的结论。

**先例归属。** [Augustino 等，引理 3.4](https://arxiv.org/pdf/2609.09035#page=16)已用反射证明正交群上的行列式与低秩 Fourier 频率正交。[Zhou 与 Suzuki，事实 C.1](https://arxiv.org/pdf/2610.20492#page=26)也写明部分方向已观测后，正交补上仍保持 Haar 分布。两者分别研究查询复杂度和采样问题。本节把这一已有对称性用于跨块协方差样本，再与有独立加性噪声的行列式估计直接比较。这一步比使用全正定锥上无偏估计不存在性更切题，因为 (A) 允许任意有偏规则。

## 2. 最接近的公开定理

### 2.1 一般协方差模型的高斯近似

[Butucea、Meister 与 Rohde，第 2 节，尤其式 (8)](https://arxiv.org/pdf/2410.05751#page=5)、[定理 1 的式 (24)](https://arxiv.org/pdf/2410.05751#page=11)及[第 2.5 节、定理 2](https://arxiv.org/pdf/2410.05751#page=12)研究单个 $N$ 维中心高斯向量，协方差可用 $K_N$ 个 Frobenius 正交归一方向逼近。假设包括谱上下界、$\sup_{N,j}N\|M_j\|_{\rm op}^2<\infty$ 及 $K_N^{10}\log N/N\to0$。他们的再全局化实验 $L_N$ 具有依参数变化的协方差 $4\widetilde\Gamma_\theta^{-1}$。所得 Le Cam 渐近等价能服务于多种有界损失，强于单一损失下的渐近误差控制。

**直接代入检查。** 把本稿的 $n$ 份 $p$ 维样本堆为一个 $N=np$ 维向量。自然归一化方向是 $M_h=I_n\otimes V_h/\sqrt n$，故 $N\|M_h\|_{\rm op}^2=p\|V_h\|_{\rm op}^2$。只有一对端点的非零滞后给出 $p/2$。改选正交基可能改变单项范数，不能只凭这一计算排除所有换基。不过在全部 $d$ 个方向精确表示时，$K_N\ge d$。在本稿检验点 $n=j^5,p\le j^6,d=j^8$，于是 $K_N^{10}\log N/N$ 至少是 $j^{69}\log N$ 的量级，已经不满足原定理。若以低维逼近绕过这一点，还需证明其统一误差条件。以 $a=0,r=1$ 为例，参数集含 $x$ 空间半径 $1/(4\sqrt d)$ 的球，因为 $\|E(x)\|_{\rm op}\le\|E(x)\|_F\le\sqrt{2d}\|x\|_2$。更直接地，每条坐标轴都含 $x=\pm e_h/4$，由行和界 $\|E(e_h)\|_{\rm op}\le2$ 即得。堆叠后这 $d$ 个正交方向长度为 $\sqrt n/4$，任一 $K_N<d/2$ 维空间的最大投影余量至少为 $\sqrt{n/32}$，不可能一致趋零。

[Golubev、Nussbaum 与 Zhou，定理 1.1–1.2](https://arxiv.org/pdf/0903.1314#page=3)是 Toeplitz 舞台上更早的直接先例。其出发点是平滑、谱有界的完整平稳序列。本文允许任意固定稀疏子坐标、有限维算子球和全矩阵损失。上述工作均不足以把本稿的平移噪声直接取为已知常数倍的 $I_d/n$，也没有给出有限样本、无加性余项的 $\mathcal M\le\mathcal G_{64}$。

### 2.2 Wishart、矩阵正态和部分矩阵元

| 原文 | 与本稿的分界 |
|---|---|
| [Rácz 与 Richey，定理 1.1–1.2](https://arxiv.org/pdf/1611.05838#page=2) | 在本文符号下，标准 $p$ 阶 Wishart 与适当中心缩放的 GOE 之间，总变差的转折发生于 $n\asymp p^3$。这是特定分布的逼近，不能用作平方风险比较的必要样本量。 |
| [Ouimet，定理 6](https://arxiv.org/pdf/2104.04882#page=10)及 [Gaunt 与 Ouimet，第 2 节及 Wishart 应用](https://arxiv.org/pdf/2606.28678#page=7) | 前者给出 $O(p^{3/2}/\sqrt n)$ 的总变差上界，后者研究矩匹配矩阵正态的 Wasserstein 逼近。匹配噪声协方差本身随未知 $\Sigma$ 变化。对于 $n<p$，未加噪散布矩阵还受秩约束。 |
| [Brennan、Bresler 与 Huang，定理 2.6、3.2](https://arxiv.org/pdf/2103.14011#page=9) | 二部图掩码与跨块结构尤其接近。文中保留标准 Wishart 的部分矩阵元，比较其与独立高斯矩阵元的总变差。平衡完全二部图边长为 $k$ 时相关阈值是自由度 $k^2$ 的量级。这里 [cross.md](cross.md) 允许未知跨块信号，比较完整数据上任意有界规则与平移数据上的平方风险，较短一边 $k\le n$ 即可，长边任意。 |
| [Yang 与 Wu，定理 5.1](https://arxiv.org/pdf/2612.16060#page=10) | 随机效应模型的协方差压缩观测能具有相同的逐对 KL 散度并发生风险排序反转。它提示逐对信息相等的局限。其未知量为子空间，目标为平方弦距，未给出本稿的比较或同差尺反例。 |
| [Ozminkowski、Jiang 与 Neykov，定理 4.1](https://arxiv.org/pdf/2610.10840#page=14) | 约束协方差估计的局部熵方法直接研究观测协方差的 Frobenius 风险。其各尺度局部对数打包数上确界的样本条件，在有 $d$ 维内点的模型中至少要求 $n\gtrsim d$。此外，完整尺的目标和观测坐标的损失权可能很不相同。 |

[Bandeira 等的 Fock 空间研究](https://arxiv.org/pdf/2610.01982)是改进矩阵集中门槛的直接工具先例。高斯混沌到确定性算子的转换应引用该文。这里只查比较定理，未就 [chaos.md](chaos.md) 的两项新范数估计作完整优先权判断。

## 3. 第一方向还蕴含信息论中的 less noisy 次序

这一节针对 [universal-A.md](universal-A.md) 的任意正交归一方向、$0\prec I_p+D(x)\preceq2I_p$ 和该稿样本条件。令 $W$ 为给定 $x$ 时 $n$ 个协方差样本的通道，$V$ 为 $x+64g/\sqrt n$ 的通道。输入取参数集的 Borel 结构。对任意两个输入分布 $P,Q$，有
$$
 \chi^2(PV\|QV)\le\chi^2(PW\|QW),\qquad
 {\rm KL}(PV\|QV)\le{\rm KL}(PW\|QW).                             \tag{B}
$$
关键在于 **任意混合分布**，只取两点先验会遗漏这个结论。它使用多项式转移的逐点均值和二阶矩，不能只从两个最坏风险的排序读出。

事实上，对任意有界实测试函数 $h$，该稿式 (12)–(13) 及一致收敛提供一列只使用 $W$ 数据的统计量 $h_j$，使
$$
 \mathbb E_{W_x}h_j\to\mathbb E_{V_x}h,\qquad
 \mathbb E_{W_x}h_j^2\le\mathbb E_{V_x}h^2+o(1)
$$
一致于 $x$。故若 $\chi^2(PW\|QW)$ 有限，则
$$
 |\mathbb E_{PV}h-\mathbb E_{QV}h|^2
 \le\chi^2(PW\|QW)\,\mathbb E_{QV}h^2.
$$
对有界 $h$ 取上确界即得第一式，使用截断似然比可包括发散情形。第二式即 [Makur 与 Polyanskiy，定理 1，第 7 页](https://arxiv.org/pdf/1609.06877#page=7) 的一般可测空间刻画。该文将这一关系记为 $W\succeq_{\rm ln} V$。刻画本身已有明确先例，本稿的可取之处是为这两个具体通道验证其条件。第 1 节的两份 Haar 先验在 $n<k$ 时使右侧为零，左侧严格为正，因为平移端的行列式期望异号。

**不应改称精确的数据随机化。** 随机化的定义见 [Mariucci 的 Le Cam 理论综述，第 2 节](https://arxiv.org/pdf/1605.03301#page=3)。已有一维例子可以说明本稿结论的边界。取 $\theta\in[1/2,3/2]$，一端观测 $n$ 个独立 $N(0,\theta)$，另一端观测 $N(\theta-1,s^2)$，$0<s<\infty$。若 $\theta_2>\theta_1$，前端两个样本律之比处处至少 $(\theta_1/\theta_2)^{n/2}>0$，这一测度不等式经任何 Markov 核仍成立。后端两个等方差平移律的似然比下确界为零，因此前端不能精确生成后端数据。反向也不行。若能生成第一个 $N(0,\theta)$ 样本，则对其取固定 $u\ne0$ 的特征函数，应有一个模至多一的函数在 $N(\theta-1,s^2)$ 下的均值等于 $e^{-u^2\theta/2}$。左端作为 $\theta$ 的函数整延拓且在实轴有界，右端沿负实轴无界，与解析唯一性矛盾。这个例子不排除渐近意义的近似随机化。

## 4. 一般双向比较可以说到哪里

第一方向允许任意有界目标。反向 [comparison.md 第 3 节](comparison.md) 利用了把参数移向已知内部点以及最后将线性目标缩放回来的步骤。不能直接宣称对任意参数集、任意有界目标均有同噪声下的双向常数比较。例如只含两个固定分离真值的参数集，改变噪声常数就可能改变最优判错概率的指数。

**可由现稿短推的版本。** 取 $p\le d$，$I_p+D(x)\succ0$，$\|D(x)\|_{\rm op}\le1$，$D$ Frobenius 等距，参数集关于零星形，目标为固定线性像 $Ax$。令 $R=\sup_x\|Ax\|$。在 $n\ge C\sqrt{d\log(4d)}$ 下，现稿方法给
$$
 \mathcal M\le\mathcal G_{64}\le C'\mathcal M .
$$
对于反向，中心取 $I_p$，用 $\alpha x$ 为内部点，星形性保证可行。取原估计器投影到输出半径 $R$ 的球。三个块替换时将低块拒绝概率从 $O(1/n)$ 进一步压到 $O(1/(np))$ 即够。确实其尾界为 $4p\exp[-c n/\min(b,p)]$，其中 $b=n/(C_0\log(4d))$，常数 $c>0$ 固定。若 $n\le d^2$，增大 $C_0$ 可得到任意固定的 $d$ 负幂。若 $n>d^2$，则 $n/p\ge\sqrt n$，指数同样足够。另两块的 $O(e^{-cn})$ 也满足要求。因而余项只需吸收 $O(R^2/(np))$。取 $\|Ax\|\ge R/2$，比较 $0$ 与 $t x$，其中 $t=c_0/\sqrt{np}$。由 $\|D(x)\|_F\le\sqrt p$，两样本律的总相对熵至多 $C n t^2p$，小常数 $c_0$ 给出 $\mathcal M\gtrsim R^2/(np)$，完成吸收。$R=0$ 平凡。此段保留 $p\le d$，没有把基于 $p$ 的拒绝概率界沿用到任意巨大的环境维数。

## 5. 对跨块证明第 4–5 节的核查

在第 3 节的积分变形及其 Jacobian 界成立的前提下，未发现这两节阻断证明的错误。以下是三个建议写清的细节。

1. 式 (5) 的 $G$ 与 $V$ 都是实标准高斯，先在固定 $S,B$ 后按 $V$ 做 Cauchy–Schwarz，再用 Jensen 将 $G$ 放入平方内。$G+\mathrm iV$ 的复协方差是 $2I$。因此矩阵变换后的上界是 $2\lambda^2\|T\|^2/n$，若 $\lambda K\le1/(12\sqrt2)$，即可补到 $1/36$。处理 $f$ 的因子保留 $\mathbf1_{\mathcal A}$，处理 $h$ 的因子可用全部 $V$ 积分。
2. 从 $Z_{A_*}$ 到 $Z_T$ 的确定平移 $u$，可取独立标准复高斯 $g_0,g_1$，用 $g_0/6+g_1/\sqrt{12}$ 表示 $g/3$。对固定 $g_0$，将 $g_1/\sqrt{12}$ 平移 $u$，由全纯平均、似然比和 Cauchy–Schwarz，平移付出的平方根因子至多 $e^{12\|u\|_F^2}$。再对 $g_0$ 积分即得所用不等式。均值性质作用在 $h$ 上，若直接作用在 $|h|^2$ 上会失去该等式。
3. 式 (8) 可取 $c_5=9/256$。对每个 $b_j>\eta R$， $\mathcal A$ 要求 $u_j^\top XVv_j\le-3b_j/8$。这些量在给定 $B$ 后独立，因右奇异向量正交，方差至多 $\kappa^2$。用单侧高斯尾再取平方根即得该系数，退化方差项也成立。式 (9) 拆开后的第一项由 [quad-Fock.md 第 2 节](quad-Fock.md) 和 $E_\eta\ge E_B$ 控制，第二项平方的 $q_S$ 系数只占尾界指数的四分之一。按 $q_S=1,2,\ldots$ 求和保留 $O(e^{-cn})$。$q_S=0,E_\eta>0$ 时直接用 $E_\eta\ge\eta^2K^2n$。参数选择顺序与原稿相容。

**检索限制。** 本轮检索公开网页、arXiv 题名及正文，包括 Gaussianization、Le Cam covariance experiments、Gaussian shift、masked Wishart、GOE、matrix normal approximation、Gaussian covariance sketches、cross-covariance、less noisy、quadratic risk、Haar determinant 和 Fourier rank 等词。对高相关候选核到原始定理。未覆盖全部付费数据库和非公开论文。未发现直接重合不等于确认首创。第 1 节的反射工具、第 3 节的通道次序刻画均应明确归给既有文献。
