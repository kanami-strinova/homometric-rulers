# 从先导误差和条件信息量比较同差尺的完整风险

2026 年 12 月 18 日，v18 发布后研究稿。无需对尺形状或 $d,n$ 的相对大小加限制。证明依赖 [v15 矩阵球的两条替换引理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/matrix-ball.md) 和 [v16 余数组白化估计](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/rev-eta.md)，没有在本轮从头核验这些上游结论。这里使用共同的先导中心，以独立验证选择缩放比例，再由额外观测提供的信息控制先导误差。

## 1. 结论

沿用 [v16 的模型](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/sharp.md)。完整同差尺 $A,B$ 在 $d$ 个位置中各取 $p$ 点，距离重数 $m_h$，$m_0=p$。三对角中心 $T_0$ 主对角为一，相邻项为 $a$，$|a|\le1/2$。$T=T_0+E(x)\succ0$，实对称 Toeplitz 位移满足 $\|E(x)\|_{\rm op}\le r\le1$，$r>0$。滞后位移为 $x_h/\sqrt{(2-\mathbf1_{h=0})m_h}$。故
$$
 D_L(x)=E(x)_{LL},\quad \|D_A(x)\|_F=\|D_B(x)\|_F=\|x\|_2,\qquad
 \|E(x)\|_F^2=\|x\|_w^2=\sum_h\frac{d-h}{m_h}x_h^2.
$$
每把尺 $L$ 上有 $n$ 份独立 $N(0,T_{LL})$。令 $\mathcal M_L$ 为完整球上估计整个矩阵的平方 Frobenius 极小极大风险，$B_L(\pi)$ 为给定先验的贝叶斯风险。写
$H=\sqrt{(1+r)/(1-2|a|+r)}$，$\beta=H^3$。

取任意有限合法先验 $X\sim\pi$。将 A 的前 $m=\lfloor n/4\rfloor$ 份样本依次分成 $S,Y$ 两批，$S$ 含 $\lfloor m/2\rfloor$ 份。令 $q_*=\mathbb E[X\mid S,Y]$。对数取自然底。

**命题。** 设 $n\ge4$，以下隐含绝对常数。分母是 B 在整个球的风险。
$$
 \boxed{\quad
 \frac{B_A(\pi)}{\beta\mathcal M_B}
 \lesssim 1+\frac{\mathbb E\|X-q_*\|^2}{n}
 \lesssim 1+\frac{I(X;Y\mid S)}{n^2}.
 \quad}                                                           \tag{1}
$$
末项还可换成
$$
 1+\inf_{U\mid X,S}\left\{\frac{\mathbb E\|X-U\|^2}{n}+
                            \frac{I(X;U\mid S)}{n^2}\right\}.       \tag{2}
$$
代理 $U$ 可以随机，只用于分析，不交给估计器。投影至先验支撑凸包只会降低两项。

若 $R=\mathcal M_A/\mathcal M_B$，$B_A(\pi)\ge\mathcal M_A/2$，则
$$
 \log|\operatorname{supp}\pi|\ge I(X;Y\mid S)\ge n^2(cR/\beta-1).   \tag{3}
$$
若给定早期数据 $S$ 后，可用 $N$ 个中心在平均观测平方距离 $O(n)$ 内逼近真值，则取最近中心为代理，同样有 $R\lesssim\beta(1+\log N/n^2)$。该判据不要求候选布局满足任何分块几何。当 $1\le n\le3$ 时，风险比本身有绝对常数上界，不主张 (1) 的先导误差能由空数据的信息量控制。

## 2. 先构造不同精度的候选

[v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v14/main.md) 给
$\mathcal M_B\gtrsim d\min(r^2,d^2/(np^2))$。若 $nr^2<1$ 或 $n$ 在固定常数内，中心规则已足够。以下 $nr^2\ge1$，$n$ 充分大，故 $\mathcal M_B\gtrsim d/n$。在先验凸包的有限欧氏 1-网上舍入后验均值得 $q$，误差至多一。固定 $q$ 和非负整数 $j$，置 $\kappa=2^{-j/2}$。我们用中间 $n-2m$ 份新样本构造 $f_{q,j}$，使
$$
 \|x-q\|^2\le n2^j\quad\Longrightarrow\quad
 \mathbb E_x\|f_{q,j}-x\|_w^2\lesssim \beta 2^j\mathcal M_B.        \tag{4}
$$

**由 A 到平移。** 将新样本乘 $\sqrt\kappa$，加独立协方差 $(1-\kappa)(T_0)_{AA}$ 的中心高斯噪声。以 $(T_0)_{AA}+\kappa D_A(q)$ 为基点。位移 $\kappa D_A(x-q)$ 在 (4) 内算子范数至多二，平方 Frobenius 范数至多 $n$。实际协方差范数至多三。用滞后正交基的伴随作收缩，v15 式 (1) 允许按固定风险倍数使用
$$
                    y=\kappa(x-q)+\sigma g/\sqrt n                 \tag{5}
$$
上的任意有界规则，$\sigma$ 为足够大的固定常数。该替换在下面拼好规则并投影至半径 $\sqrt d r$ 的完整位移球后只调用一次，余项 $O(e^{-cn}dr^2)$。所有辅助噪声可在输出处条件平均。

**由平移到 B。** 以 $h\bmod\lceil H\rceil$ 的相反剩余类并组，至多 $2H$ 组 $J$。$z_J$ 只在组内非零，是某一合法位移的坐标投影，故 $\|E(z_J)\|\le2r$。该界由对角相位酉共轭的加权平均分别截取两个有向剩余类得到。每组参数再限于 $\kappa\|z_J-q_J\|\le\sqrt n$。取 $\theta=\alpha\kappa H^{-3/2}$，$\alpha\le1/16$ 固定充分小。各组任意独立选择均使
$$
                 T'=T_0+3rI/4+\theta\sum_J E(z_J)
$$
合法，因最后一项范数至多 $4\alpha r$。揭示其他组后，从 $n$ 份协方差 $C+\theta D_B(z_J)$ 的样本加已知独立噪声即可得到 $T'_{BB}$ 样本，其中 $C=(T_0+rI/2)_{BB}$，所加协方差为 $rI/4+\theta\sum_{L\ne J}D_B(z_L)\succeq0$。

置 $C_q=C+\theta D_B(q_J)\succeq3C/4$。v16 余数组稿式 (7) 表明 $H^{-3/2}C^{-1/2}D_B(u_J)C^{-1/2}$ 的欧氏到 Frobenius 映射范数有固定上界。用 $C_q^{-1/2}C^{1/2}$ 左右夹乘至多放大 $4/3$ 倍。于是对固定大常数 $L$，
$$
 U_J(u)=H^{-3/2} C_q^{-1/2} D_B(u_J) C_q^{-1/2}/L
$$
是收缩。取 $u=\kappa(z_J-q_J)$，其像平方 Frobenius 范数至多 $n$，算子范数 $O(H^{1/2}r)=O(1)$，因为 $\|C_q^{-1}\|\lesssim H^2$ 且 $H^2r\le2$。白化协方差正是 $I+\alpha L U_J(u)$。先定 $\sigma,L$ 再取 $\alpha$ 足够小，即符合 v15 式 (2)。故可将每组给定其他组的 B 规则按固定风险倍数转移到 (5) 的本组。

**组数不会重复计费。** 令 $G_J$ 为从本组平移读数估计 $\theta z_J$ 的加权平方极小极大风险。各组取平均最优风险任意逼近 $G_J$ 的有限先验，独立组成乘积先验。存在性可由投影至有界球、平移分布全变差连续性和有限网得到。用同一项 B 完整球近最优规则，减去已知中心并取各组输出，逐组固定其他组，应用上述逆向替换。给定其余组时本组先验不变。积分后将各组正交损失相加，得 $\sum_J G_J\lesssim\mathcal M_B$。这里各组只用于证明，估计器没有额外参数信息。

各组平移近最优规则拼接再除以 $\theta$，投影至完整位移的 Frobenius 球。满足 (4) 的真值在每组均符合半径界。一次正向替换给出 (4)。全部中心和使用的尺度均为有限多个，不需不可测的规则选择。

## 3. 留出验证选择尺度

取 $0\le j\le J_*$，$J_*$ 为使 $n2^{J_*}\ge4pr^2$ 的最小非负整数，因 $\|x\|,\|q\|\le\sqrt p\,r$ 必有好候选。所有候选可复用同一批中间样本。以最后 $m$ 份的二阶矩减中心并取正交滞后系数，得无偏 $\tilde x$。选使 $\|f_{q,j}-\tilde x\|_w^2+P_j$ 最小的 $\hat j$，其中 $P_j=2^j d/n$。

条件于真值、先导与所有候选，写 $e_j=f_{q,j}-x$，
$\xi_j=\langle e_j,\tilde x-x\rangle_w/\|e_j\|_w$，分母为零则置零。单份二次型的系数平方 Frobenius 范数为 $\sum w_h^2 e_{jh}^2/\|e_j\|_w^2\le d$。协方差范数至多三，中心化独立平均给 $\mathbb E\xi_j^4\lesssim(d/n)^2$。于是
$$
 Z=\max_j(4\xi_j^2-P_j/2)_+,\quad
 \mathbb E Z\le\sum_j32\mathbb E\xi_j^4/P_j\lesssim d/n .
$$
对每个 $j$ 同时有 $2|\langle e_j,\tilde x-x\rangle_w|\le\|e_j\|_w^2/4+P_j/2+Z$。放入得分最小不等式得到
$$
 \tfrac34\|e_{\hat j}\|_w^2+P_{\hat j}/2
       \le\tfrac54\|e_j\|_w^2+3P_j/2+2Z .
$$
仅在分析时取满足 (4) 的最小 $j$，其 $2^j\le1+2\|x-q\|^2/n$。条件于 $x,q$ 应用 (4) 再平均，舍入只增加固定倍数，得 (1) 第一界。实际选择从未读取真值。

## 4. 后验误差与信息

条件于 $S,Y$ 另抽独立后验复制 $X'$。取 $V$ 为按给定 $X',S$ 的代理核抽出的近似，条件于 $X',S$ 与其他变量独立。投影至支撑凸包。写 $D^2=\mathbb E\|X-X'\|^2=2\mathbb E\|X-q_*\|^2$，$e=\mathbb E\|V-X'\|^2$。以 $\tilde X$ 记只用 $Y$ 的无偏读数。设 $L=\langle V-X,\tilde X-X\rangle$。
由 $(X',S,Y)$ 与 $(X,S,Y)$ 同律，$\mathbb E[\tilde X\mid X',S]=X'$，且 $\mathbb E[\tilde X\mid X,S]=X$，所以
$$
 \mathbb E L=\mathbb E\langle V,X'-X\rangle
          \ge D^2/2-\sqrt{eD^2}\ge D^2/4-e.
$$
参考律保持 $(S,X)$ 不动，把 $V,Y$ 改为条件边缘独立。给定 $V,X,S$，$L$ 为中心化二次型平均，系数 $D_A(V-X)$ 算子范数至多二、平方 Frobenius 范数为 $\|V-X\|^2$。由高斯矩母函数，对小常数 $\lambda>0$，
$$
 \mathbb E_{\rm ref}\exp\{\lambda |Y| L-C\lambda^2|Y|\|V-X\|^2\}\le1,
$$
其中 $|Y|$ 是样本数。熵不等式及 $\mathbb E\|V-X\|^2\le2D^2+2e$ 给
$D^2\lesssim e+I(V;Y\mid X,S)/n$，因固定 $\lambda$ 足够小可吸收含 $\lambda D^2$ 的项。由条件马尔可夫关系，$I(V;Y\mid X,S)\le I(V;X,Y\mid S)\le I(V;X'\mid S)$，即得 (2)。取 $V=X'$ 又有
$$
 I(X';Y\mid X,S)=I(X;Y\mid S)-I(X;X'\mid S)
                       \le I(X;Y\mid S)
$$
因为 $X,X'$ 给定 $S,Y$ 后独立。这给出 (1) 第二界。

## 5. 反向检验，为什么不能对所有近最坏先验强行压低信息量

取单位阵中心和 $r=1$。只要求 $p\ge16$ 且 $np\ge C d\log(4d)$。对每把完整尺，**存在**满足 $B_A(\pi)\ge\mathcal M_A/2$ 的有限先验，同时
$$
 \mathbb E\|X-q_*\|^2\gtrsim p/n,\qquad I(X;Y\mid S)\gtrsim p.
$$
这甚至对 $A=B$ 成立。以下给出构造。取 $n$ 充分大，使两批先导样本非空。

由 $\sum_{h>0}m_h=p(p-1)/2$ 及 $m_h\le p$，重数至少 $p^2/(8d)$ 的正距离有至少 $\lfloor p/4\rfloor$ 个。选其中 $l=\lfloor p/4\rfloor$ 个，独立均匀取 $x_h=\pm \epsilon/\sqrt n$，其他取零，$\epsilon>0$ 是足够小的绝对常数。由重数下界，$\sum_h\delta_h^2\le \epsilon^2 d/(np)$。把完整位移嵌入 $2d$ 阶循环矩阵，其特征值为 $2\sum_h\delta_h\cos(\pi k h/d)$。独立符号尾界和对 $2d$ 点求并给
$$
 \Pr(\|E(x)\|>1/2)\le 4d\exp[-np/(32\epsilon^2 d)]\le1/16.
$$
将先验条件于 $\|E(x)\|\le1/2$，得到 $\nu$。逐坐标揭示其他符号。按原积测度，至少 $7/8$ 的其他符号配置使当前两种取值都合法，在条件先验下这些配置的总概率只会更大。此时当前两种符号仍等概率，观测协方差特征值在 $[1/2,3/2]$，差的平方 Frobenius 范数为 $4\epsilon^2/n$。由高斯 KL 公式，至多 $n$ 份观测的二点 KL 为 $O(\epsilon^2)$。二点检验给坐标均方误差至少 $c\epsilon^2/n$，相加得观测度量下的平均误差至少 $c' p/n$。

取任一 $B_A(\pi_0)\ge3\mathcal M_A/4$ 的有限先验，令 $\pi=(2\pi_0+\nu)/3$。两种损失的贝叶斯风险都对先验凹，故完整风险至少 $\mathcal M_A/2$，先导观测风险至少 $c'p/(3n)$。第 4 节即给信息下界。取更接近最坏值的 $\pi_0$ 并把混合比例换成相应的固定小正数，可让完整风险更接近最坏值，常数相应改变。额外符号自身的完整位移平方 Frobenius 范数至多 $2\epsilon^2d^2/(np)$，在 $d=j^8,n=\lceil j^{5/2}\rceil,p\asymp j^7$ 时只有 $O(d j^{-3/2})$，低于完整球基线 $d j^{-1/2}$。

由第 4 节，构造的先验甚至使式 (2) 下确界中的两项之和至少为 $c p/n^2$。因此不能要求每个近最坏先验都满足信息上界。若想用 (1) 封闭相图，需要找到**至少一个**信息量小的近最坏先验，或者在比较中消去对目标贡献很小的坐标。这个反向检验也不排除其中任何一条。

## 6. 止损线

在 $a=0,r=1,d=j^8,n=\lceil j^{5/2}\rceil,p\le j^7$，若 $R\gtrsim\log j$，每个半最坏有限先验的新增信息都必须达到 $\Omega(j^5\log j)$。有限先验可由有界决策与有限先验极小极大对偶逼近。逐距离二阶矩平均只保证先导误差 $O(d/n)$，比所需的 $O(n)$ 大得多。现有证明未能保证总存在复杂度小的半最坏先验，未把无条件风险比降至 $o(\log j)$，也未取得发散下界。
