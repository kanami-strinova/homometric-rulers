# 完整算子球上，最坏先验需要多少混合成分

2026 年 12 月 17 日。限时研究草案。此处区分两种实验。真实观测的上界用到本地 v15 后的逐先验比较，详见第 5 节。只对构造的表声称精确阶，未作专项查新或完整形式化核验。

## 1. 结论

取整数 $j$ 充分大，
$$
 d=j^8,\quad n=\lceil j^{5/2}\rceil,\quad r=1,\quad a=0,\quad
 q=\lfloor(\log j)/20\rfloor,\quad K=\lceil q^{5/2}\rceil,\quad L=\log(2K).
$$
存在 $p\asymp j^7,\ p\le j^7$ 的非镜像完整同差尺对。对共同的重数表，在[前文](trial-poincare.md)的归一化坐标中令 $X$ 支撑在 $\|E(x)\|_{\rm op}\le1,\ I_d+E(x)\succ0$ 内。考虑两种观测。

* 高斯平移 $Y=X+\sigma g/\sqrt n$，$g$ 为独立标准高斯，$\sigma>0$ 任意固定。
* 真实的 $n$ 份中心高斯向量，协方差为 $(I_d+E(X))_{SS}$，$S$ 可取任一实现该表的完整尺。

对每种观测 $\mathcal Y$ 定义
$$
 \mathcal B_{\mathcal Y}(h)=\sup_{\pi}
 \mathbb E_\pi\|E(X)-\mathbb E[E(X)\mid \mathcal Y]\|_F^2,
$$
其中 $\pi$ 存在一种离散混合表示，标签 $W$ 的熵 $H(W)\le h$，且每个条件分布 $X\mid W$ 都对数凹。允许点质量、低维凸域及其上的对数凹分布。$h$ 用自然对数计，标签不提供给估计者。令 $\rho=j^3$，则对任意 $h\ge0$，一致有
$$
 \boxed{\quad\mathcal B_{\mathcal Y}(h)\asymp
 d\min\left(1,\frac1{\sqrt L}+\frac{h}{n\rho}\right).\quad}               \tag{1}
$$
平移实验的常数可依赖固定的 $\sigma$。若改用一般标准 Borel 空间的随机标签和 $I(X;W)\le h$，仍有 (1)。两种实验不限制先验时的最坏贝叶斯风险和极小极大风险都为 $\asymp d$。

只取对数凹先验会漏掉 $\asymp\sqrt{\log\log j}$ 倍的风险。要达到固定正比例的 $d$，标签熵至少为 $\Omega(n\rho)$，且有 $O(n\rho)$ 熵的构造。限制至多 $N$ 个成分时，(1) 亦成立，只需令 $h=\log N$，因为下界用等权混合且成分数不超过 $e^h$。这只说明一类证明策略的局限，不能作为两把同差尺之间风险分离的证据。

## 2. 完整同差尺及参数核查

在 [v15 频带构造第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/bands.md)取新的
$$
 U=\lfloor n\rho/L\rfloor,\qquad H=\lfloor d/(4U)\rfloor-1.
$$
只复用其构造及计数，不套用其中固定 $n=j^3$ 的风险结论。这里 $U\asymp j^{11/2}/L\gg j^5$，$\rho=o(U)$，$KU=o(j^7)$，$H\asymp j^{5/2}L$。因此 $K^2\lceil e^{12q}\rceil=o(H)$，$K^{21}=o(H)$，$\log H=o(K^{13})$，$H\gg j$，$\sqrt U=o(U/j)$。特殊位置的低位长度仍为 $\rho$，右端两块均放满。前述计数原样给出 $p$ 的上下界、完整性与非镜像性。

用 [v11 的选频](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v11/all-coefficients.md)得到 $b_i$，令
$$
 p_i=4U(\lfloor2H/3\rfloor+16K^2 b_i),\qquad
 E_i=p_i+[0,4U],\qquad D=\bigcup_{i\le K}E_i .
$$
这些整数区间互不相交，在 $[7d/12,3d/4]$ 内。重数为 $m_s=3\rho$（$4\mid s$）或 $2\rho$（其余），$s\in D$。区间外满足
$$
 S_0=\sum_{s\notin D}1/m_s\lesssim K^2 j^2(\log d)^2+\log U,\qquad
 S_0\log d/n=o(1/L).                                            \tag{2}
$$
特别留意 $j^2/n\le j^{-1/2}$ 吸收所有固定次对数。在此处 $\rho$ 不满足 v15 为使某些判据失灵而设置的额外渐近条件，本文不作那些判据失灵的主张。

## 3. 单个对数凹分量的上界

考虑任意 $t\in[n/(2\sigma^2),n/\sigma^2]$，观测 $Y_t=\sqrt t X+g$。设 $X',X''$ 为给定 $Y_t$ 的两份条件独立后验样本，令 $Z$ 表示其半差还原到未归一化的滞后坐标，
$$
 Z_s=\frac{X'_s-X''_s}{2\sqrt{(2-\mathbf1_{s=0})m_s}}.
$$
$T(Z)$ 表示以这些滞后构成的矩阵。则 $\|T(Z)\|_{\rm op}\le1$，贝叶斯风险等于 $2\mathbb E\|T(Z)\|_F^2$。给定 $Y_t$ 时两个归一化向量的联合密度在其仿射支撑上是模量 $t$ 的强对数凹分布。故每个实线性形式 $v^\top Z$ 的条件方差至多 $C_\sigma\sum_s v_s^2/(nm_s)$，均值为零。无条件也有相同尺度的次高斯尾界。后一条无需对数凹性，用 $X'-Y_t/\sqrt t$ 与 $X''-Y_t/\sqrt t$ 各自的无条件高斯分布和并集界即可。

对固定角度 $\theta$ 令
$$
 P_i=\sum_{b=0}^{4U}(1-(p_i+b)/d) Z_{p_i+b}e^{ib\theta},\qquad
 z_i=e^{64\mathrm i UK^2 b_i\theta}P_i.
$$
对 $v=\Re z$ 和 $v=\Im z$ 分别处理。由 [v13 频带风险第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v13/review-lift-risk.md) 的式 (3)–(5) 之间的确定性估计，
$$
 A_q(v)=\sum_{i\le q}v_i^*+\sqrt q\left(\sum_{i>q}(v_i^*)^2\right)^{1/2}
 \le C M,\qquad \mathbb E M^2\le C_\sigma.                             \tag{3}
$$
星号为绝对值递减重排。具体地 $M$ 可取 $1$ 加上该节平滑截取的带外部分的上确界的固定倍数。那一部分至多含 $d$ 阶频率，系数由带外 $Z_s$ 乘以不超过一的固定乘子并平移而得。在 $8d$ 个等距点插值，结合无条件高斯尾界，其上确界的平方期望为 $O_\sigma(S_0\log d/n)$。载波间隔单位 $64UK^2>12U$，故 (3) 使用的抽取恒等式无混叠。

记 $\mathbb E_y$ 为给定 $Y_t=y$ 的期望。关键在于**先取每个分量的条件一次矩，再排序**。令 $a_i=\mathbb E_y|v_i|$。每一 $v_i$ 的条件分布是对称对数凹分布，因为它是对数凹分布的线性像。于是
$$
 \mathbb E_y v_i^2\le C a_i^2,\qquad
 \max_i a_i\lesssim_\sigma \sqrt{U/(n\rho)}\lesssim 1/\sqrt L.
$$
第一式可直接证明。非退化时对称性和半空间概率的对数凹性给出 $s\mapsto\Pr_y(|v_i|>s)$ 在 $s\ge0$ 上对数凹，在零取一。由 Markov 在 $2a_i$ 处至多为 $1/2$，此后按指数衰减，积分即得。退化情形显然。第二式逐个使用条件方差界，带内有 $4U+1$ 个系数，重数至少 $2\rho$。

不能径直假设 $A_q$ 凸。用范数
$$
 K_q(u)=\inf_{u=b+c}\{\|b\|_1+\sqrt q\|c\|_2\}.
$$
有 $K_q\le A_q\le2K_q$。前者取前 $q$ 项及余项分解。后者的前 $q$ 项由三角不等式控制，尾部取 $b$ 的前 $q$ 项作稀疏逼近并用 $\sqrt q\|b^*_{>q}\|_2\le\|b\|_1$。故 Jensen 给 $A_q(a)\le2\mathbb E_y A_q(v)$。由 (3) 得
$$
 \sum_i\mathbb E_y v_i^2
 \lesssim \|a\|_\infty A_q(a)+A_q(a)^2/q
 \lesssim_\sigma L^{-1/2}\mathbb E_y M+q^{-1}\mathbb E_y M^2.
$$
对 $Y_t$ 积分并把实虚部相加，再对角度积分。Parseval 和 $1-s/d\ge1/4$ 给出 $\sum_{s\in D}\mathbb E Z_s^2\lesssim_\sigma 1/\sqrt L$。带外直接逐坐标用观测，风险至多 $C_\sigma d S_0/n$。这就证明了单一分量下的 $O_\sigma(d/\sqrt L)$，且对上述整个信噪比区间一致。

## 4. 不知道混合标签的代价

在[逆向比较第 4 节](trial-poincare.md)的积分证明中，取第 2 节的 $D$。带内最大损失权重至多 $d/(2\rho)$，带外之和至多 $dS_0$。已知标签的风险用第 3 节的上界替换。即使标签连续也有 $I(W;Y_t)\le I(W;X)$，且逐条件的积分可由 Tonelli 定理取平均。故平移实验总风险至多
$$
 C_\sigma d\left(\frac1{\sqrt L}+\frac{h}{n\rho}+\frac{S_0}{n}\right).
$$
中心估计的风险至多 $d$。由 (2) 即得 (1) 上界。

## 5. 真实协方差实验的上界

此处需要[正向比较稿](fwd-info.md)第 4 节式 (7) 的逐先验形式，不能直接引用那篇的极小极大结论。取其中的困难集为 $D$，其余为 $D^c$，取
$$
 w'_s=\min\{(d-s)/m_s,\ d/\rho\}.
$$
在 $D$ 上不截断且 $d/(12\rho)\le w'_s\le d/\rho$，可取 $\Gamma=12$。每条滞后指示阵每行至多两个一，故标准化后的 $V_s$ 满足 $\|V_s^2\|\le4/m_s$。因此 $b_{D^c}\le1+4S_0=o(n)$，又 $\log^2(4dn)=o(n)$。对任意固定先验 $\pi$，有某个固定的 $\sigma_*>0$ 使
$$
 B_{{\rm cov},w'}(\pi)\ \lesssim\
 B_{{\rm shift}(\sigma_*),w'}(\pi)+2d(4dn)^{-4}.                       \tag{4}
$$
为清晰起见，说明这个版本的取得与闭合。对有限先验，在正向稿第 4 节使用**这一先验的平移贝叶斯规则**，其余步骤不变。第 3 节后验复制比较是对固定先验作的，代入该贝叶斯规则经平滑、反演和投影后的风险，给出 (4)。平移估计量可投影至 $w'$ 半径平方至多 $2d$ 的球，因为 $\max_s w'_s(2-\mathbf1_{s=0})m_s\le2d$。保留失败事件的余项，不能在逐先验情形用两点检验吸收。

下面给出不用延拓反演算子的连续先验论证。固定 $j$ 和一个先验，在其合法真值集合上，把最小特征值小于 $1/k$ 的部分移到零位移。其余部分为紧集，用在该紧集内取值的有限网映射，误差至多 $1/k$。所得有限值 $X_k\to X$ 几乎处处。两种实验给定真值的分布都随真值在正定域内按全变差连续，故积分后的条件全变差趋零。对输出投影到同一有界球的任意规则，两风险之差一致地趋零，因为目标向量同时收敛且损失有界。于是贝叶斯风险收敛，得到 (4)。有限网先验无需保持混合标签性质，先传递 (4)，再对原始先验用第 4 节。

带内真实风险至多为 (4) 左端，右端至多为前面平移完整风险的常数倍加余项。带外直接平均样本二阶矩。真实观测谱范数至多二，故每条滞后的均方误差至多 $C/(nm_s)$，共至多 $Cd S_0/n$。分开估计可以使用同一组观测，平方损失逐坐标相加。由 (2) 及中心规则即得真实实验上界。

## 6. 两种观测的共同下界

沿用 [v13 频带风险第 4 节](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v13/review-lift-risk.md) 的实偶窗口。令 $J=\lfloor(U-1)/2\rfloor$，
$$
 F_U(\theta)=U^{-1}\left|\sum_{b=0}^{U-1}e^{ib\theta}\right|^2,\qquad
 B_\ell(\theta)=\frac{F_U(\theta-2\pi\ell/U)+F_U(\theta+2\pi\ell/U)}{2U}
 \quad(1\le\ell\le J).
$$
非负且 $\sum_\ell B_\ell\le1/2$。对实矩阵 $\gamma$，取位移滞后为以下函数的非负频率 Fourier 系数：
$$
 2\lambda\sum_{\ell=1}^J B_\ell(\theta)\sum_{i=1}^K
                   \gamma_{\ell i}\cos((p_i+2U)\theta).
$$
只要 $\lambda\max_\ell\sum_i|\gamma_{\ell i}|\le1/4$，位移算子范数至多 $1/4$，故满足严格正定。设完整矩阵位移为 $T_\gamma$。在每条带的中心取连续的 $U$ 个频率，Fejér 乘子至少为 $1/2$，离散余弦正交给
$$
 \|T_\gamma-T_{\gamma'}\|_F^2\ge \frac{d\lambda^2}{16U}
                    \|\gamma-\gamma'\|_F^2.                         \tag{5}
$$
若只改变一个格子，差为 $\Delta$，则未归一化滞后中至多 $2U-1$ 项变化，每项至多 $\lambda|\Delta|/U$。带内 $m_s\le3\rho$，故两种实验的相对熵均至多
$$
             C_\sigma n\rho\lambda^2\Delta^2/U .                       \tag{6}
$$
条件协方差的谱下界为 $3/4$，直接用 $-\log\det$ 二阶展开即可。平移实验用标准高斯公式。对任意矩阵输出先正交投影到全部模板张成的线性空间，由 (5) 取唯一逆得到系数估计，原损失至少为 (5) 右端对应的系数损失。这样不需要假定窗口占据互不相交的频率。

**一个对数凹分量。** 令 $k=\lceil\sqrt L\rceil$。每行前 $k$ 格独立均匀分布于 $[-1,1]$，其余为零，取 $\lambda=c/k$。线性像仍对数凹。对每一格可给出其余格及该格模一的值。条件于此，两个相距一的候选等概率。由 (6)，相对熵至多 $C_\sigma c^2 L/k^2$ 乘绝对常数，选固定的 $c$ 足够小。Pinsker 不等式和最近点解码得每格均方误差至少为正常数。对 $Jk$ 格求和并用 (5)，得到 $\gtrsim d/k$。

**混合标签。** 令 $m=\min(J,\lfloor h/\log K\rfloor)$，取前 $m$ 行，每行独立均匀选一个格子置一，其余为零。取 $\lambda=c$。标签熵为 $m\log K\le h$。给出其他所有行，以删除本行作为共同参考分布，由 (6) 该行标签的条件互信息至多 $C_\sigma c^2 n\rho/U\lesssim_\sigma c^2 L$。取 $c$ 足够小，Fano 不等式给出固定正错误率。用每行最近单位向量解码和 (5)，得到 $\gtrsim d m/U$。当 $h\ge\log K$ 这至少为常数乘 $d\min(1,h/(n\rho))$，较小的 $h$ 已由上一段覆盖。两种先验各自合法，取较大者足够。最终选 $m=J$ 可见不限制先验时风险为 $\asymp d$。

## 7. 适用范围

这里的增长出现在同一个实验中两类先验的最坏风险之间。真实的两把尺风险都与 $d$ 同阶。对这个例子，即使已知所有对数凹先验的平移风险都受真实风险控制，也不能单靠它们逼近无需限制先验的平移风险。一般逆向比较是否成立仍然开放。
