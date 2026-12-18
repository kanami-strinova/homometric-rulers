# 单尺预算上界恰好可以损失整个对数

2026 年 12 月 17 日。研究草案，尚未经过人类审稿或形式化验证。用 [v7](../v7/upper.md) 的实高斯局部极小极大模型。这里证明的紧性只涉及预算松弛。两把同差尺之间的风险比是另一个问题。

## 定理

令 $q$ 为充分大的整数，$K=\lceil q^{5/2}\rceil$。存在维数 $d$ 和一张至少由两把非镜像完整尺实现的重数表，使得
$$
 \log d\asymp q,\qquad n=K,\qquad a=0,\qquad r=1 .
$$
对该表的**每一把**实现尺 $S$，有
$$
 G\asymp d,\qquad \mathcal M_S\asymp d/q,\qquad
 \boxed{\displaystyle\frac{G}{\mathcal M_S}
 \asymp\log\left(1+\frac d{nr^2}\right).}                      \tag{1}
$$
这里 $\mathcal M_S$ 是允许有偏估计量的全矩阵平方 Frobenius 风险的极小极大值，
$$
 G=\max\left\{\sum_{h=0}^{d-1}\omega_h u_h:\;
 0\le u_h\le\frac1{nm_h},\quad\sum_hu_h\le r^2\right\},
 \qquad \omega_h=(2-\mathbf1_{h=0})(d-h).
$$
因为 $\beta=1$，这正好达到 v7 式 (3) 的一般上界。同时，在此同差类中任意两把尺的真实最优风险之比有常数上界。

## 1. 随机频率的统一下界

**引理。** 取 $W=\lceil e^{12q}\rceil$。存在互异整数 $1\le b_j\le W$，$1\le j\le K$，对任意实单位向量 $z$ 满足 $\max_j |z_j|\le1/\sqrt q$，都有
$$
 \max_{0\le k<W}\sum_j z_j\cos(2\pi kb_j/W)\ge c\sqrt q.       \tag{2}
$$
向量的正负号不限。关键在于频率选好后这一结论同时成立，不假设 $z$ 和频率选择相互独立。

**证明。** 独立均匀地从 $1,\ldots,W$ 抽取 $b_j$。以下以 $\langle f\rangle$ 表示 $k=0,\ldots,W-1$ 上的均匀平均。先在有限网格上处理系数 $y_j\in[-1,1]\cap q^{-5}\mathbb Z$。依绝对值递减顺序逐个揭示其对应频率，平局时任取一个次序。记 $\varepsilon=1/100$，本步 $\lambda=\varepsilon\sqrt q\,y_j$，$x_k=\cos(2\pi kb_j/W)$。只考虑满足 $|\lambda|\le1/8$ 的前缀。

### 1.1 每一步只检查四个数

从 $w_k=1$ 开始，始终保持 $0\le w_k\le e^q$。取 $0\log0=0$。若以下四个条件中任一不满足，称这步失败，保持 $w$ 不变，
$$
 |\langle f_k\cos(2\pi lkb_j/W)\rangle|\le \delta=q^{-6},
 \qquad f=w,\ w\log w,\qquad l=1,2.                            \tag{3}
$$
若全部满足，称该步成功，令
$$
 P_\lambda(x)=1+\lambda x+\frac{\lambda^2}2(x^2-1/2),
 \qquad w'_k=w_k P_\lambda(x_k).
$$
将 $w'_k>e^q$ 的位置全部改为零，其他位置不变，作为下一步的 $w$。全程不重新归一化。对 $|\lambda|\le1/8$ 及 $|x|\le1$ 有
$$
 P_\lambda(x)>0,\qquad \log P_\lambda(x)\le\lambda x-\lambda^2/8.     \tag{4}
$$
第一条由直接估计可知。第二条用 $e^t\ge1+t+t^2/2-e^{1/8}|t|^3/6$ 于 $t=\lambda x$，得 $e^t-P_\lambda(x)\ge(1/4-e^{1/8}/48)\lambda^2\ge e^t\lambda^2/8$。

给定一个**预先指定**的索引、系数前缀，当前频率与此前所有权重独立。由离散正交性，
$$
 \mathbb E_{b_j}|\langle f_k e^{2\pi i lkb_j/W}\rangle|^2
 \le \frac{2}{W}\langle |f|^2\rangle,
$$
因为每个 $lk\bmod W$ 有至多两个原像。由 $|f|\le q e^q$，条件失败概率至多
$8q^{14}e^{2q}/W\le e^{-9q}$，只需 $q$ 充分大。

### 1.2 一次选取控制所有前缀

长度为 $i$ 的有序互异索引、网格系数前缀总数不超过
$[K(2q^5+1)]^i\le q^{9i}$。每个指定前缀有至少 $s$ 次失败的概率至多 $2^i e^{-9qs}$，用条件概率逐次计算即可，不要求不同失败事件独立。取 $s=\lfloor 3i\log q/q\rfloor+1$，对 $1\le i\le K$ 求和，失败总概率趋于零。频率相撞概率至多 $K^2/(2W)$。因此可同时固定互异频率，令每个前缀都满足
$$
 \#\{\text{前 } i\text{ 步的失败}\}\le \gamma i,\qquad
 \gamma=3\log q/q.
$$
对非负递减数列作分部求和，若 $J$ 是失败位置的原索引集，则
$$
 \sum_{j\in J}|y_j|\le\gamma\|y\|_1,\qquad
 \sum_{j\in J}y_j^2\le\gamma\|y\|_2^2.                        \tag{5}
$$

### 1.3 截断不会耗尽质量

以下限于 $1/2\le\|y\|_2\le2$，$\|y\|_\infty\le2/\sqrt q$。记 $m=\langle w\rangle$，$D=\langle w\log w\rangle$。在成功步，(3) 与 $x^2-1/2=\cos(4\pi kb_j/W)/2$ 给出
$$
 |\langle w'-w\rangle|\le2\delta,\qquad
 |\langle (w'-w)\log w\rangle|\le2\delta.
$$
第二式在 $w=0$ 处以零解释。因为删除只会减小质量，全程 $m\le1+2K\delta\le2$。由 (4) 和 $|P_\lambda-1|\le2|\lambda|$，
$$
 \begin{aligned}
 \langle w'\log w'\rangle-D
 &\le 2\delta+\lambda\langle w P_\lambda(x)x\rangle\\
 &\le 3\delta+2\lambda^2m\le 3\delta+4\lambda^2 .
 \end{aligned}
$$
删除的质量记为 $u=\langle w'\mathbf1_{\{w'>e^q\}}\rangle$，熵因此下降至少 $qu$。初始熵为零且终值至少 $-1/e$。求和得到
$$
 \sum u\le\frac{3K\delta+4\varepsilon^2q\|y\|_2^2+1/e}{q}<1/4.
$$
所以最终的平均质量至少 $1-2K\delta-\sum u\ge1/2$。存在一行 $k$ 的最终权重至少 $1/2$，该行从未被删。取它的对数用 (4)，得
$$
 \varepsilon\sqrt q\sum_{j\notin J} y_j\cos(2\pi kb_j/W)
 \ge \frac{\varepsilon^2 q}8\sum_{j\notin J}y_j^2-\log 2.
$$
由 (5)，右侧至少为常数倍的 $q$。补上失败项仅损失
$\gamma\|y\|_1\le 2\gamma\sqrt K=O(q^{1/4}\log q)=o(\sqrt q)$
（已除以 $\varepsilon\sqrt q$）。对任何符合 (2) 的 $z$，四舍五入至网格即得所需范围内的 $y$，且任一行的线性形式改变至多 $Kq^{-5}=o(1)$。引理得证。

## 2. 把频率嵌入完整同差尺

采用 [前一份构造第 2 节](lower/budget-gap.md) 的整数掩码，改用本稿的 $K,W,b_j$。具体取
$$
 B=64W,\quad d=12B^6=6Q,\quad D=4Q,\quad
 E=\{e_j=D+3+16b_j:1\le j\le K\}.
$$
那一节只用到 $1\le b_j\le W$、互异、$K^{20}=o(B)$ 和 $\log d=o(K^{13})$，不依赖无短关系条件。这四点在新参数下均成立。具体地，例外相隔至少 16，所强制的差 $e_j-3$ 为四的倍数，强制端点段长度 $t=4K^{20}$，坏事件并集界仍为 $O(d)\exp(-ct/K^7)=o(1)$。因此存在两把非镜像完整同差尺，公共计数满足
$$
 \begin{aligned}
 m_h&=1 &&(h\in E),\\
 m_h&\gtrsim d/K^2 &&(|h-D|\le32B,\ h\notin E),\\
 m_h&\gtrsim\min(d-h,|h-D|)&&(|h-D|>32B).
 \end{aligned}                                                    \tag{6}
$$
接下来的估计仅使用这张表，对任何实现都有效。

## 3. 真实风险的上界

任取有限先验。给定样本后独立抽两次后验，记滞后向量的半差为 $X$。由 [后验差尾界](lower/recombination.md) 第四节和半差恒等式，
$$
 \|T(X)\|_{\rm op}\le1,\qquad
 \Pr(|X_h|>u)\le 2e^{-c n m_h u^2},\qquad
 \text{Bayes risk}=2\sum_h\omega_h\mathbb E X_h^2.
$$
由 (6)，非例外项总贡献至多 $C(B K^2+d\log d)/n=O(d/q)$。这里远带只需求和 $1+d/|h-D|$。

置 $z_j=(1-e_j/d)X_{e_j}$，$P(v)=\sum_j z_j e^{16 i b_j v}$。有
$\mathbb E\|P\|_\infty^2\lesssim 1$。为核对，令单位向量 $u(v)_k=e^{ikv}/\sqrt d$，从
$|u(v)^*T(X)u(v)|\le1$ 出发，乘以 $e^{-iDv}$ 后用 $2F_{2B}-F_B$ 卷积，其中 $F_l(v)=l^{-1}|\sum_{j=0}^{l-1}e^{ijv}|^2$，积分按圆周归一化。所得多项式上确界至多 3，例外项合为 $e^{3iv}P(v)$，其余各项只涉及 $|h-D|<2B$，乘子模至多一。由柯西不等式，这些剩余项的上确界平方的期望至多 $C B^2K^2/(nd)=o(1)$。

若 $\|z\|_\infty\le\|z\|_2/\sqrt q$，在 $v=2\pi k/(16W)$ 上取实部，由引理得 $\|z\|_2^2\le C\|P\|_\infty^2/q$。否则直接有 $\|z\|_2^2<q\|z\|_\infty^2$。故无条件地
$$
 \mathbb E\|z\|_2^2
 \lesssim q^{-1}\mathbb E\|P\|_\infty^2
       +q\,\mathbb E\max_j|X_{e_j}|^2
 \lesssim q^{-1}+\frac{q\log(2K)}{n}=O(q^{-1}).                 \tag{7}
$$
末步由单坐标尾界作并集积分。因 $1-e_j/d\ge1/4$，例外项对风险的贡献至多 $C d/q$。对有限先验取上确界（[极小极大过渡](posterior.md) 第四节）即得 $\mathcal M_S\lesssim d/q$。

## 4. 匹配下界及含义

取 $u_e=1/n$ 对所有 $e\in E$，其余为零，用满预算，得 $G\ge d/2$。显然 $G\le2d$。由 [v7 式 (3)](../v7/upper.md) 得 $\mathcal M_S\gtrsim G/(1+\log(1+d/n))\gtrsim d/q$。于是 (1) 成立。

这说明用 $G$ 估计每把尺的风险，再把两个估计相除，在最坏情形下会无端丢掉整个对数。任何能消除一般风险比中对数的证明都需要比逐尺上下夹住 $G$ 更精细的信息。式 (1) 没有给出同差风险比增长的例子。

## 5. 另一条直接证明，给出估计量和相配下界

以下只用 (2)、(6) 和原始观测，可替代第 3、4 节的后验差与 v7 风险下界。给定 $S$，从 $n$ 个独立、零均值、协方差为 $T(t)_{SS}$ 的实高斯样本估计 $T(t)$，真值满足 $T(t)\succ0$、$\|T(t)-I\|_{\rm op}\le1$。记 $\tilde t_h$ 为该滞后在所有样本和点对上的乘积平均。设 $A_h$ 是单次平均的对称二次型系数，正滞后时在两条相应对角各取 $1/(2m_h)$，零滞后时取 $I/m_0$。于是 $\|A_h\|_F^2\le1/m_h$。真协方差算子范数至多 2，故
$$
 \mathbb E(\tilde t_h-t_h)^2\le8/(nm_h),\qquad
 \mathbb E\max_{e\in E}|\tilde t_e-t_e|^2
 \lesssim \log(2K)/n .
$$
第二式中，单次中心化二次型可写成 $\sum_i\lambda_i(g_i^2-1)$，独立标准正态 $g_i$，$\sum\lambda_i^2\le4$。用 $-\log(1-u)-u\le u^2$（$|u|\le1/2$），在 $|s|\le1/8$ 时对数矩母函数不超过 $8s^2$。对样本平均用 Chernoff 界即有双尾 $2\exp[-c n\min(u^2,u)]$。并集积分得到 $C(\log(2K)/n+\log^2(2K)/n^2)$，这里 $n=K$。

取以下已知范数的平方
$$
 J(y)=\sum_{h\notin E}\left(\frac{\omega_h}{d}
       +B\,\mathbf1_{\{|h-D|<2B\}}\right)y_h^2
       +q\max_{e\in E}y_e^2 .
$$
在闭球 $\|T(u)-I\|_{\rm op}\le1$ 上选使 $J(u-\tilde t)$ 最小的 $\hat t$。可取极小点中欧氏范数最小者，它是加入 $\epsilon\|u\|_2^2$ 后唯一极小点在 $\epsilon\downarrow0$ 时的逐点极限，故可测。由三角不等式和真值可行，对 $y=\hat t-t$ 有
$$
 \mathbb E J(y)\le4\mathbb E J(\tilde t-t)
 \lesssim \frac{\log d+BK^2/d+B^2K^2/d+q\log(2K)}{n}=O(1/q).
$$
这里分别使用 (6) 的远带、近带、附加近带权重及单点例外。用第 3 节的卷积于 $y$，因为 $\|T(y)\|_{\rm op}\le2$，相应多项式的上确界至多 $6+2\sqrt{J(y)}$。再用 (2) 与 (7) 的确定性分类得
$$
 \sum_{e\in E}y_e^2\lesssim (1+J(y))/q+J(y).
$$
加上非例外项，得到 $\sup_t\mathbb E\|T(\hat t)-T(t)\|_F^2\lesssim d/q$。计算乘积平均之后，投影权重只需要重数表及其例外区间。

反向只在 $E$ 上放置独立等概率符号，令
$$
 T_\sigma=I+\alpha\sum_{e\in E}\sigma_e T(e^{(e)}),
 \qquad \alpha=\frac{\epsilon_0}{\sqrt{Kq}},
$$
其中 $e^{(e)}$ 是第 $e$ 个坐标向量。若扰动的算子范数至多 $1/2$，称该符号串合法。嵌入 $2d$ 阶实对称循环矩阵后，每个特征值为 $2\alpha\sum_e\sigma_e\cos(\pi j e/d)$，由符号矩母函数和并集界，非法比例至多 $4d\exp[-1/(32K\alpha^2)]$。因 $\log d=O(q)$，取充分小且固定的 $\epsilon_0$，此比例小于 $1/8$。

对每个坐标，其翻转配对中至少 $3/4$ 两端均合法。两端的观测协方差特征值在 $[1/2,3/2]$ 中，且差的 Frobenius 平方恰为 $8\alpha^2$，因为 $m_e=1$。由高斯相对熵公式，沿两端连线对 $-\log\det$ 取二阶余项，得到 $n$ 样本相对熵至多 $8n\alpha^2$。Pinsker 不等式给出总变差不超过 $1/2$。任何矩阵估计都可先正交投影到对称 Toeplitz 空间，再取各例外滞后的符号。每对合法端点的两侧误判概率之和至少为 $1/2$，误判至少损失该滞后的 $\omega_e\alpha^2$。以 $2^{-K}$ 为权，只对合法端点求和，再对 $K$ 个坐标相加，极大风险至少为 $cKd\alpha^2\gtrsim d/q$。整个论证只在合法端点使用高斯分布。
