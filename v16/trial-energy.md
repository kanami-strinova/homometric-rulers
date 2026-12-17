# 用困难距离本身的加法结构排除完整球反例

2026 年 12 月 17 日，限时研究稿。本文处理[完整算子球](sharp.md)。同差性在最后比较两把尺时才使用。先证明一个单尺下界。组合部分使用已有定理，统计部分在 [v7 的截断先验](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)上修改。

## 1. 一个不要求连续段或等差数列的判据

沿用 $T_0,a,r,n,d,m_h,\mathcal M_S$ 的原模型。$\beta=((1+r)/(1-2|a|+r))^{3/2}$。记 $s_h=d-h$。考虑任意非空正滞后集 $I$，任何有限非空整数集 $U$，以及正整数 $l$。$lI$ 表示 $l$ 份集合的和，允许重复。置
$$
 D=lI-U,\quad b=(|D|/|U|)^{1/l},\quad q=|D-D|,\quad
 N=|I|,\quad B=b\,[1+\log(q/N)] .
$$
由于平移可嵌入，$b\ge1,\ q\ge N$。有一个绝对常数 $c_0>0$ 对所有这些选择同时成立，满足
$$
 \boxed{\displaystyle
 \mathcal M_S\ \ge\ c_0
       \sum_{h\in I}\frac{s_h}{BN/r^2+n\beta m_h}.}                 \tag{1}
$$
若实际单样本 Fisher 对角有更小上界，可相应替换 $\beta m_h$，只需对本稿先验支持上的真值一致。例如所有选中代表的两端都落在连续段端点时，可以用常数乘 $m_h$，见[端点计算](trial-ruler.md)。

特别地，若 $s_h\ge s$，$m_h\le M$ 在 $I$ 上成立，则
$$
   \frac{\mathcal M_A}{\mathcal M_S}
       \lesssim \frac d{s}
           \left(B+\frac{n\beta r^2 M}{N}\right).                 \tag{2}
$$
分子用中心估计。还可在右边用平均重数替代 $M$，因为 $1/x$ 凸。若两尺同差，可重复一次得到反方向。若 $I$ 被含于更大集合 $J$，则 $D$ 也可换成 $lJ-U$，公式中 $N$ 不变。

## 2. 有限个频率采样点控制整个符号

把圆周测度归一为一。令 $S_F(x)=\sum_{f\in F}e^{ifx}$。存在 $v\le q$ 个节点 $t_j$ 和非负权重 $w_j$，使 $\sum_j w_j=1$，并对所有频率属于 $D-D$ 的三角多项式精确积分。确实原点是所有非零正频率的正弦、余弦值向量的平均，置于其紧凸包内。实维数为 $q-1$，逐次消去仿射相关的多余点即可。$U-U\subset D-D$，故同一组点也对 $U-U$ 精确。

对于 $P(x)=\sum_{h\in I}z_he^{ihx}$，$P^l$ 的频率在 $lI$ 内。将 $P(t)^l S_U(x-t) S_D(x-t)$ 视作 $t$ 的函数，其频率均落在 $lI-U-D\subseteq D-D$。对每个 $h\in lI$ 和每个 $u\in U$，存在唯一的 $d'=h-u\in D$。因此
$$
 P(x)^l=|U|^{-1}\sum_j w_j P(t_j)^l S_U(x-t_j) S_D(x-t_j).
$$
两项平方模的离散均值分别为 $|U|,|D|$。由 Cauchy 得
$$
                   \|P\|_\infty^2\le b\max_{j\le v}|P(t_j)|^2. \tag{3}
$$
只需要存在这组节点，无需从未知协方差选择。$U$ 可随频率集合自由变化。此处只用了两次平方模的精确积分，不要求全部平移后的求积网都能嵌入整数循环群。

## 3. 在原参数集中构造先验

写 $T(z)$ 为仅在 $I$ 上有实系数 $z_h$ 的对称 Toeplitz 位移。乘以测试向量对应的三角多项式模平方再积分得 $\|T(z)\|_{\rm op}\le 2\|P\|_\infty$。考虑
$$
             T=T_0+3rI_d/4+T(z).
$$
设 $b_0=r/4$。在各个节点取两个实线性形式 $4\sqrt b\,\mathrm{Re}\, P(t_j)$ 和 $4\sqrt b\,\mathrm{Im}\,P(t_j)$，分别记为 $L_\nu(z)$。若均不超过 $b_0$ 的绝对值，则由 (3) 可得 $\|T(z)\|_{\rm op}\le b_0$。因此真值可行，且 $T\succeq T_0+rI_d/2$。

取方差 $v_0=r^2/(2^{18}BN)$ 的独立高斯底测度，乘上 $\prod_\nu\psi(L_\nu(z))$ 后归一化。这里 $\psi=1$ 于 $|y|\le b_0/2$，当 $b_0/2<|y|<b_0$ 时为 $\cos^2(\pi(|y|-b_0/2)/b_0)$，其余点为零。此先验有内点，支撑紧。每行系数绝对值至多 $4\sqrt b$，高斯底测度下的行方差至多 $16 b N v_0$。

固定一行，先去掉它的截断。其余截断的乘积为偶对数凹函数，对标准高斯沿该行的正交补积分后仍为偶对数凹权重，于是该行绝对值尾概率不超过原高斯的尾概率。此为 [v7 第 3 节](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)的逐行计算。记 $L=1+\log(q/N)$，则行绝对值超过 $b_0/2$ 的概率至多
$$
  2\exp[-b_0^2/(128 b N v_0)]\le 2 e^{-4L}.
$$
又 $\psi(-\log\psi)''=2\pi^2/b_0^2$ 在过渡带成立，重新乘回该行时归一化分母至少一半。逐行求和，每坐标先验 Fisher 信息不超过
$$
   v_0^{-1} + C bq e^{-4L}/r^2\lesssim BN/r^2 .
$$
密度与其一阶导数在外边界均为零，因此该负对数二阶导期望等于得分平方期望。

每个观测坐标的单份 Fisher 信息对角至多 $8\beta m_h$，见 [v7 式 (6)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)。将估计投影至 Toeplitz 空间，对先验与数据的联合密度逐坐标分部积分，得 $E[(\widehat t_h-t_h)\partial_{z_h}\log p]=1$。条件得分均值为零，观测信息与先验信息相加。由 Cauchy 并乘完整矩阵损失权重 $2s_h$，求和得 (1)。这里无需 $n m_h r^2/N\le1$。

## 4. 差集大小与加法能量

定义 $\mathcal E(I)=|\{(u,v,w,z)\in I^4:u-v=w-z\}|$，$\delta=\mathcal E(I)/N^3\in(0,1]$。以下两条组合事实均引自文献。

* 取 $U=I,l=1$，记 $K=|I-I|/N$。由 [Plünnecke–Ruzsa 不等式，Petridis 定理 1.2](https://arxiv.org/pdf/1101.3507#page=2)用于 $I,-I$ 得 $q=|2I-2I|\le K^4 N$。故 $B\le K(1+4\log K)$。
* [Reiher 与 Schoen 定理 1.2](https://arxiv.org/pdf/2308.10245#page=2)取 $\varepsilon=1/4$，给出 $J\subset I$ 满足 $|J|\ge(3/4)\sqrt\delta N$ 和 $|J-J|/|J|\lesssim\delta^{-4}$。在 $J$ 上用第一条。

于是对任何均有 $s_h\ge s,\ m_h\le M$ 的 $I$，有
$$
 \boxed{\displaystyle
 \mathcal M_S\gtrsim
    \frac{s r^2}{\delta^{-4}(1+\log(1/\delta))+
                     n\beta r^2 M/(\sqrt\delta\,N)}.}              \tag{4}
$$
尤其对单位中心，若 $s\gtrsim d,\ N\gtrsim nr^2 M$，且 $\mathcal E(I)\gtrsim N^3$，则完整球上每把实现尺均有 $\mathcal M_S\asymp dr^2$。这个判据只需一批低重数距离，无须其余距离易估计，无须证明它们本身是等差段。每个大子集都可以重新独立应用，所得下界取最大，不能径直相加。

**边界。** 对 $\delta$ 很小的集合，式 (4) 可能弱于 v7 的一般截断先验。这里没有证明每把尺都能找到合适的 $I$。以下把它和另一种几何条件结合，得到对任意潜在反例的新限制。

## 5. 在新检验点上同时限制数量和结构

令 $d=j^8,\ n=\lceil j^{5/2}\rceil,\ a=0,\ r=1$，两尺 $A,B$ 完整同差，$p\le j^7$。写 $R_A=\mathcal M_A,R_B=\mathcal M_B,\ \rho=R_A/R_B$。以下对 $j$ 和 $\rho$ 足够大时成立。存在绝对常数 $c_1,c_2>0$，置 $t=\lfloor c_1 R_A\rfloor$，有
$$
 W_t=\sum_{h:\ d-h\ge t}\frac{1}{m_h\vee n}
       >n^2/F^3\asymp j^{7/2},\qquad F=d/n^3\asymp j^{1/2}.        \tag{5}
$$
继而存在一个 $M$ 以及一批正滞后
$$
 I\subseteq\{h:d-h\ge t,\ M/2<m_h\vee n\le M\},\quad
 n\le M\lesssim j^{9/2},\qquad
 |I|\ \ge\ c_2\, M j^{7/2}/\log j .                               \tag{6}
$$
**同时**，对每个 $J\subseteq I$，只要 $|J|\ge nM$，都有
$$
 \boxed{\quad
 \frac{\mathcal E(J)}{|J|^3}
       \lesssim \left(\frac{1+\log\rho}{\rho}\right)^{1/4}. \quad} \tag{7}
$$
还可将 $I$ 换成 $\{h\ge1:d-h\ge t,\ m_h\le M\}$ 并保留 (7)。事实上 (7) 对每个 $M$ 都成立，无须它满足 (6)。

**证明。** 由 [v14 小样本界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)，$R_B\gtrsim d\min(1,d^2/(np^2))\gtrsim j^{15/2}$，这里用 $p\le j^7$，若 $d^2/(np^2)\ge1$ 则直接用 $R_B\gtrsim d$。因此 $t\asymp R_A$，取 $c_1$ 足够小有 $4t<d$。若 (5) 不成立，则 [两窗比较](fwd-no-loglog.md)及[逆向双层](rev-logF.md)即[相图稿](sharp.md)第 3 节式 (4)、(5) 可在该 $t$ 上直接使用。它们要求 $W_t$ 的上界，不要求该 $t$ 为符合费用约束的首个整数。这里 $F\le\sqrt n,\ d\le n^5,\ H=1$。因而 $R_A\le C(R_B+t+d/n)$，取 $c_1<1/(2C)$，且 $d/n\lesssim R_B$，与 $\rho$ 足够大矛盾。

删去零滞后只减少至多 $1/n$。再删去 $m_h>4d F^3/n^2$ 的项，它们的贡献合计至多 $n^2/(4F^3)$。对剩余的 $m_h\vee n$ 按上界 $M=2^k n$ 作二进分档，只有 $O(\log j)$ 档，至少一档对 $W_t$ 的贡献达到 $c j^{7/2}/\log j$。单项贡献不超过 $2/M$，得到 (6)。特别地，$|I|\gtrsim j^6/\log j$，且 $|I|/(nM)\gtrsim j/\log j$，所以 (7) 非空。

对任一合格 $J$，置 $\delta_J=\mathcal E(J)/|J|^3$。以 $s=t$ 对分母尺用 (4)，得到
$$
 \rho\lesssim \delta_J^{-4}(1+\log(1/\delta_J)).
$$
若 $\delta_J\le\rho^{-1/4}$ 已足够，否则 $\log(1/\delta_J)\le(\log\rho)/4$，得 (7)。

## 6. 这一步具体排除了什么

若 $\rho$ 能发散，则 (6) 那一大批距离中，即使挑出只有 $nM$ 个，也不能有保持正比例的加法能量。以直接差集判据还可知，对每一个这样的 $J$，有 $|J-J|/|J|\gtrsim \rho/(1+\log\rho)$。故这些距离不能含有大小足够的固定秩、固定密度的广义等差数列片段。若宣称 $\rho\gtrsim\log j$，(7) 的右边进一步为 $O((\log\log j/\log j)^{1/4})$。

一个新覆盖的简单情形是二维方阵状的整数距离 $I=b+\{0,\ldots,L-1\}+D\{0,\ldots,L-1\}$，其中 $D\gg L$，$d-h\gtrsim d$。$|I-I|\le4L^2$，只要 $m_h\lesssim L^2/n$ 且 $a=0,r=1$，即有完整球风险 $\asymp d$。这不要求单行的 $L$ 个距离就足够，且可允许 $D/L$ 发散。如果两维均有缺口，保留固定比例的点也有同一结论。

这项证明将上个阶段只按重数和点数筛查的困难范围进一步缩小。它没有证明稀疏低能量的距离集合不可能来自完整尺，也没有证明它们会导致风险分离。

## 7. 放大必须出现的困难集合

主判据可用[固定多轮比较第 6 节](fwd-logF-review.md)代替两窗比较。对每个预先指定的 $0<\gamma<1/2$，令该节 $\varepsilon=2\gamma$。本例 $H=1$，若 $W_t\le n^2/F^{2\gamma}$，则 $R_A\le C_\gamma(R_B+t)$。在第 5 节取 $c_1=c_1(\gamma)$ 足够小，重复同样的反证，在 $\rho$ 充分大时有
$$
 W_t>n^2/F^{2\gamma}\asymp j^{5-\gamma}.
$$
将丢弃门槛改为 $4d F^{2\gamma}/n^2$，得到
$$
 \boxed{\quad
 n\le M\lesssim j^{3+\gamma},\quad
 |I|\gtrsim_\gamma \frac{M j^{5-\gamma}}{\log j}
       \gtrsim_\gamma\frac{j^{15/2-\gamma}}{\log j}.
 \quad}                                                         \tag{8}
$$
式 (7) 仍对每个 $|J|\ge nM$ 的子集成立，允许常数依赖 $\gamma$。这里的 $M$ 是原表重数连同下限 $n$ 的分档上界，并不声称其中每一条滞后的真实重数都至少为 $n$。本节与第 5 节是两种证明强度，不能将 $\gamma$ 随 $j$ 取为零。选 $\gamma=1/4$ 时，需要至少常数乘 $j^{29/4}/\log j$ 条距离，而每个含至少 $nM$ 条的子集均需满足 (7)。
