# 随机子尺与混合阶数估计

2026-12-17，接 [full_rank.md](full_rank.md)。以下是独立推导，尚待复核。

## 1. 对全部样本量的比较

沿用该稿的模型。置 $k_A=|A|,k_B=|B|$，$b_A=\max(1,k_A/n)$，$b_B=\max(1,k_B/n)$。有
$$
 \boxed{\displaystyle \mathcal M_A\lesssim b_A^2 b_B\,\Lambda\,\mathcal M_B .} \tag{8}
$$
特别地，同差时 $k_A=k_B=k$，若 $n\ge c k$，其中 $c>0$ 任意固定，则 $\mathcal M_A/\mathcal M_B\lesssim_c\eta^{-2}$。第 4 节的差分方案仍允许把 $\eta^{-2}$ 换成 $\chi$。当 $k/n$ 发散时 (8) 损失三次方，不能据此宣称全样本的常数比较。优势在于即使 $d/n$ 发散也可获得仅与测点数、样本量之比有关的转移。

这里只需 $n\ge32$，否则由 v10 第 4 节的 $\mathcal M_B\gtrsim d\min(r^2,1/n)$ 及中心上界即可。把 $A$ 的样本分成两组，组大小分别为 $N_1=\lfloor n/2\rfloor,N_2=n-N_1$。

## 2. 随机子尺与依赖真实参数的好事件

取 $p=1/(256 b_A)$，以概率 $p$ 独立保留 $A$ 的每个点，所得子尺记为 $S$。对于固定子尺，令
$$
 H=H(S)=\{h:m_h(S)\ge p^2m_h(A)/8\},\qquad J=H^c .
$$
每个正滞后的表示边组成若干条路径，故至少一半的边可取为匹配。在这些边上，两端均保留的事件相互独立，概率为 $p^2$。零滞后直接用单点保留。因此
$$
 \Pr(h\in J)\le \exp(-c p^2 m_h(A)).
$$
这里 $c>0$ 为绝对常数。因为 $x=D(t-t^0)$，且 $\|D^{-1}x\|_2\le r$，
$$
 \mathbb E_S\|x_J\|^2
 \le 2\sum_h m_h(A)e^{-cp^2m_h(A)}(t_h-t_h^0)^2
 \le C r^2/p^2 .
$$
另一方面 $\mathbb E |S|\le n/256$。所以对每个固定的 $x\in K$，至少 $7/8$ 的子尺概率满足
$$
        |S|\le n/8,\qquad \|x_J\|\le C_0/p . \tag{9}
$$
第一项用 Markov 的失败概率至多 $1/32$，第二项取足够大的 $C_0$ 即可。没有要求单个子尺对所有 $x$ 同时满足 (9)。

在第一组样本上只取 $S$ 的坐标。若 $|S|>n/8$ 直接给出中心估计。否则可写 $x_H=R_H\Sigma_S-b_H$，其中 $\Sigma_S=T(t)_{SS}$，且 $\|R_H\|\le\sqrt8/p$。实际上采用该子尺各滞后的经验均值映射再乘 $D$，其各行两两正交，行范数平方为 $m_h(A)/m_h(S)$。若 $H$ 为空，涉及其正阶的全部项略去。第二组用原始全尺 $A$ 的标准化滞后乘积 $Z_i$ 取 $J$ 坐标，均值为 $x_J$，协方差不超过 $18 I$。两组独立。

## 3. 对高坐标全阶反演，对剩余坐标有限阶估计

设平移数据 $Y=x+\sigma g/\sqrt n$，$g\sim N(0,I_d)$，$\sigma=C_*/p$，其中 $C_*$ 取足够大的绝对常数。取该平移实验的有界决策规则 $f$，并假设它已投影在目标 $T_0$ 的 Frobenius 半径 $\sqrt d\,r$ 的闭球内。设
$$
 F(x)=\mathbb E f(Y),\qquad
 R=\sup_{x\in K}\mathbb E\|f(Y)-T_0-E(x)\|_F^2 .
$$
记 $F_{u,v}$ 为对 $H,J$ 块分别求 $u,v$ 阶导数，除以 $u!v!$。独立 Hermite 展开给出
$$
 \|F_{u,v}(z)\|_{\rm HS}^2
 \le \frac{\lambda^{u+v}}{u!v!}{\rm Var}_{z} f,\qquad
 \lambda=n/\sigma^2,\quad u+v>0. \tag{10}
$$
任意实 $z$ 处右端的方差均不超过 $dr^2$，在真实 $x$ 处不超过 $R$。

对给定 $S$，将 $F$ 在 $J$ 的零点展开到 $m=\lfloor n/8\rfloor$ 阶，保留 $H$ 的整函数依赖，记为 $P$。第一组样本对 $H$ 的整函数用前稿 (1) 全阶反演，第二组对 $J$ 的多项式用不同样本乘积估计。所得估计量在以下意义下有效，
$$
 \mathbb E\widehat P=P(x),\qquad
 {\rm Var}\,\widehat P\le
 \sum_{\substack{u\ge0,0\le v\le m\\u+v>0}}
 u!v!\left(\frac{C_1}{np^2}\right)^u
       \left(\frac{C_1}{n}\right)^v
       \|P_{u,v}(x)\|_{\rm HS}^2 . \tag{11}
$$
严格说可先在 $H$ 零点截断到次数 $M$，再令 $M\to\infty$，理解为方差上极限和均值极限。对有限 $M$，只需先对 $H$ 的多项式系数取前稿的无偏估计，再条件于第一组对剩余 $J$ 多项式取无偏估计。全方差公式的第一部分由前稿 (1) 给出 $v=0$ 项，因为 $N_1-|S|+1\gtrsim n$ 且 $\|R_H\|^2\le 8/p^2$。第二部分对每个 $v\ge1$ 用 v10 式 (5)，其权重为 $18^v/\binom{N_2}{v}\le v!(C_1/n)^v$。对随机 $v$ 阶系数的均值平方及方差再用前稿 (1)，得到余下各项。按 $H$ 截断的一致收敛用前稿第 1.3 节同一论证，固定模型时 $v$ 范围有限，每个 $H$ 阶数的主项公比至多 $2C_1/C_*^2$。子尺总数有限，故最后统一选取足够大的 $M$ 即可。该构造不需要知道 $x$。

把 (11) 中的 $P$ 暂换成 $F$，由 (10) 在真实点和 $C_*$ 足够大，求和至多 $C R$。接着对 (9) 中的好子尺控制被截断的项。对固定的 $u,v$，其中 $0\le v\le m$，允许 $u=v=0$，从 $(x_H,0)$ 平移，
$$
 \begin{aligned}
 \|(F-P)_{u,v}(x)\|_{\rm HS}
 &\le \sqrt d\,r\sum_{\ell>m}\binom{\ell}{v}
       \frac{\lambda^{(u+\ell)/2}}{\sqrt{u!\ell!}}\|x_J\|^{\ell-v}\\
 &\le \sqrt d\,r
 \frac{\lambda^{u/2}(2\lambda)^{v/2}}{\sqrt{u!v!}}\,
 \sum_{j>m-v}\frac{(\sqrt{2\lambda}\|x_J\|)^j}{\sqrt{j!}} .
 \end{aligned} \tag{12}
$$
第二步用了 $\binom{v+j}{v}\le2^{v+j}$。任意固定 $a>1$，令 $t=\sqrt{2\lambda}\|x_J\|$。尾和至多
$$
 a^{v-m}\sum_{j\ge0}\frac{(at)^j}{\sqrt{j!}}
 \le \sqrt2\,a^{v-m}\exp(a^2t^2),
$$
最后一步对权重 $2^{-j/2}$ 作 Cauchy–Schwarz。取 $a=2$，(9) 给 $t^2\le2C_0^2 n/C_*^2$。将 (12) 的平方乘 (11) 权重，补入零阶项后求和，得到
$$
 2dr^2 4^{-m}e^{16 C_0^2 n/C_*^2}
 \sum_{u\ge0}(C_1/C_*^2)^u
 \sum_{v=0}^m (8 C_1 p^2/C_*^2)^v
 \lesssim dr^2 e^{-c_2 n} .
$$
这也同时控制了截断偏差平方。故每个满足 (9) 的子尺有风险至多 $C(R+dr^2 e^{-c_2 n})$，统一截断 $M$ 带来的任意小误差略去。

## 4. 汇总子尺，接入 B 实验

对全部子尺估计量按其原抽样概率取加权几何中位数，可先将每个估计投影入目标球。可测性可用可数稠密点近似极小值处理。设真值为 $t$，中位数为 $z$，好子尺集合的权重为 $q\ge7/8$。对中位目标在 $z,t$ 两点作差，用三角不等式即得
$$
 (2q-1)\|z-t\|_F\le2\sum_{S\ {\rm good}}\Pr(S)\|\widehat P_S-t\|_F .
$$
所以即便好事件依赖真值，平方后取数据期望仍给出 $C(R+dr^2e^{-c_2 n})$ 的风险界。估计量本身无需知道哪些子尺是好的，也无需对子尺之间作独立性假设。

最后在前稿第 2 节中将 $B$ 上 $n$ 个样本的规则看作 $m'=\max(n,2k_B+2)$ 个样本的规则，忽略最后 $m'-n$ 个输入。仅矩阵球证明使用 $m'$，不增加实际样本量。取
$$
       \alpha=c_3\sqrt{n/m'}\,/(\sigma\sqrt{\Lambda}).
$$
则相对复扰动的各部协方差仍不超过 $\tau^2 I/m'$，前稿 (6)–(7) 原样适用。由前稿第 2.3 节构成的平移规则，在目标球上作投影后满足
$$
 R\lesssim \sigma^2(m'/n)\Lambda\mathcal M_B
 \lesssim b_A^2 b_B\Lambda\mathcal M_B .
$$
由于 $dr^2e^{-c_2 n}\lesssim\mathcal M_B$，这就证明了 (8)。对 v10 第 4 节的两个差分目标分别应用上述证明，只需把目标球半径常数放大到 4，并由 $Q+RQR=2I$ 重构。
