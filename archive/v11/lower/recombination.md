# 后验差的分块重组与同差尺风险比较

独立推导，2026 年 12 月 17 日。沿用 [v10 主稿](../../v10/main.tex) 的模型。下面给出任意多组滞后同时比较的一个充分条件。没有证明每张重数表都满足它。

## 一、同一个零点兼顾所有幅度

在有限维实 Hilbert 空间中设正测度 $\mu$ 的总质量至多一，任意单位向量 $u$ 和 $t>0$ 满足
$$
 \mu\{x:\langle x,u\rangle\ge t\}\le \exp(-nt^2/72). \tag{1}
$$
设 $P_x$ 为观测分布，且在任意给定的可测集 $F$ 上
$$
 D(P_x\Vert P_0)\le \delta n\|x\|^2,\qquad \delta=1/4096. \tag{2}
$$
对任意估计量 $Y$，有
$$
 \boxed{\int_F\|x\|^2\,d\mu(x)
 \le32\int_F\mathbb E_x\|Y-x\|^2\,d\mu(x)+16\mathbb E_0\|Y\|^2.} \tag{3}
$$
证明只看 $x\ne0$。若 $A_x=\{y:\|y-x\|\le\|x\|/4\}$ 的命中概率在 $P_x$ 下不超过二分之一，则 $\|x\|^2\le32\mathbb E_x\|Y-x\|^2$。否则对二元事件使用相对熵的数据处理，并以 $\log2$ 界二元熵，得到
$$
 P_0(Y\in A_x)\ge\tfrac14\exp(-2\delta n\|x\|^2).
$$
对后一类 $x$ 的贡献先对零点下的输出 $y$ 积分。给定 $y\ne0$，若 $y\in A_x$ 则
$\|x\|\le 2\|y\|$ 且 $\langle x,y/\|y\|\rangle\ge\|y\|/2$。所以
$$
 \int_{\{x:y\in A_x\}}4\|x\|^2\exp(2\delta n\|x\|^2)\,d\mu(x)
 \le16\|y\|^2\exp[(8\delta-1/288)n\|y\|^2]\le16\|y\|^2.
$$
$y=0$ 的贡献为零。这就证明了 (3)。限制到 $F$ 只缩小积分域，不重新归一化。

## 二、辅助试验

完整同差尺 $A,B$ 的共同计数为 $m_h$。记 $a_h=(2-\mathbf1_{h=0})m_h$、$\omega_h=(2-\mathbf1_{h=0})(d-h)$、$s_h=\omega_h/a_h$，用下标 $a,\omega$ 表示相应的加权内积和范数。另记
$$
 K=\{z:\|T(z)\|_{\rm op}\le r\},\quad
 \beta=\left(\frac{1+r}{1-2|a|+r}\right)^{3/2},
 \qquad H=T_0+rI .
$$
$T(z)$ 为首列为 $z$ 的对称 Toeplitz 矩阵，$|a|\le1/2$ 是中心的一阶副对角。对 $R\ge1$、$z\in R K$，使用 [后验差稿](../posterior.md) 的双角度试验。独立抽取并公开均匀角 $\varphi$，条件于它，分别在两角 $\theta=\varphi,2\varphi$ 下用 B 尺观察 $n$ 个独立样本，两个样本组条件独立。协方差为
$$
 H-rI/4+\alpha T(C_\theta z),\qquad
 (C_\theta z)_h=z_h\cos(h\theta),\qquad \alpha=(256R\sqrt\beta)^{-1}.
$$
余弦调制是两次酉对角共轭的平均，算子范数不增。全协方差在 $H/2$ 和 $H$ 之间，距中心不超过 $r$。记该辅助试验的分布为 $P_z$，有
$$
 D(P_z\Vert P_{z'})\le 16n\alpha^2\beta\|z-z'\|_a^2
 \le \delta n\|z-z'\|_a^2,\qquad z,z'\in R K. \tag{4}
$$
协方差高斯相对熵为 $-\log\det$ 的一阶余项乘 $n/2$。沿线段的逆矩阵张量积至多为 $H_B^{-1}\otimes H_B^{-1}$ 的四倍，余项积分权重为 $1/2$。单角相对熵至多 $2n\alpha^2(C_\theta(z-z'))^\top J_B(H)(C_\theta(z-z'))$。用 [v7 第 4 节](../../v7/upper.md) 的 $J_B(H)_{hh}\le2\beta m_h$，对均匀角积分消去全部非对角项，再加两角即可。

在每组样本上分别用一个风险至多 $2\mathcal M_B$ 的规则。投影回对称 Toeplitz 空间，减掉已知平移，每个坐标取两角中余弦绝对值较大的一路，除以该余弦和 $\alpha$。由 $\cos(2x)=2\cos^2 x-1$，所用绝对值至少为 $1/2$。得到同一估计量 $Y$ 满足
$$
 \sup_{z\in RK}\mathbb E_z\|Y-z\|_\omega^2
 \le16\alpha^{-2}\mathcal M_B \lesssim R^2\beta\mathcal M_B. \tag{5}
$$

## 三、可行重组的总能量下界

取两两不交的任意滞后块 $J_i$，块数任意。块内满足
$$
 b_i\le s_h\le D b_i \qquad (h\in J_i),\qquad b_i>0.
$$
块间的 $b_i$ 可相差任意倍数。每组可任意指定在该块的 $a$ 内积中满足 (1) 的正测度 $\mu_i$，质量至多一。独立抽取
$$
 Z_i\sim \nu_i=\tfrac12\mu_i+(1-\tfrac12\mu_i(\mathbb R^{J_i}))\delta_0,
 \qquad Z=\sum_i Z_i
$$
（向量在其余坐标补零）。记 $Z_{-i}=Z-Z_i$。则
$$
 \boxed{\quad
 \sum_i\mathbb E\!\left[\|Z_i\|_\omega^2
 \mathbf1_{\{Z\in RK,\ Z_{-i}\in RK\}}\right]
 \ \lesssim\ D R^2\beta\mathcal M_B .\quad} \tag{6}
$$
证明时固定 $Z_{-i}=w\in RK$。以 $P_w$ 为 (3) 的零点，$F=\{x:w+x\in RK\}$，用 $Y_{J_i}$ 作为估计量。块外的平移不影响该块的真值。(4) 给出 (2)。把 (3) 乘 $Db_i/2$，左侧上界了所需的条件贡献。右侧第一项由 $\nu_i\ge\mu_i/2$ 控制，零点项由 $\nu_i(\{0\})\ge1/2$ 控制。两项之和不超过
$$
 48D\,\mathbb E\!\left[\mathbf1_{\{w+Z_i\in RK\}}
 \mathbb E_{w+Z_i}\|Y_{J_i}-Z_i\|_\omega^2\mid Z_{-i}=w\right].
$$
再对 $w$ 积分并求和。丢掉右侧的 $Z_{-i}$ 可行条件，所有块的代价都由同一个完整输入 $Z$ 下的总风险 (5) 支付。无须在不可行输入上定义试验。

## 四、从 A 尺后验得到可核查的条件

对原模型任意有限先验，给定 A 尺数据后独立取两个后验副本 $t,t'$，记 $X=(t-t')/2$。有 $X\in K$，$\mathbb E\|X\|_\omega^2=B_A/2$，$B_A$ 是其贝叶斯风险。$X$ 的每个块边缘都满足 (1)。

令 $\widetilde t$ 是 A 尺的滞后乘积平均。对 $v\in K$，$n\langle v,\widetilde t-t\rangle_a$ 是 $n$ 个高斯居中二次型之和，单次系数矩阵的算子范数至多三、Frobenius 范数至多 $3\|v\|_a$。对角化并使用 $-\log(1-z)-z\le z^2$ 得 $|\lambda|\le1/12$ 时
$$
 \mathbb E e^{\lambda n\langle v,\widetilde t-t\rangle_a}
 \le e^{18n\lambda^2\|v\|_a^2}.
$$
$t'$ 与数据有同样联合分布。对半差用柯西不等式，$X$ 也满足该指数界。对任一正概率事件 $E$ 取 $v=\mathbb E[X\mid E]\in K$，由 Jensen 不等式及 $\lambda=1/36$ 得
$n\|v\|_a^2\le72\log(1/\Pr(E))$。取 $E$ 为任一块上任一单位向量的正向尾事件即得 (1)，向量本身不必属于 $K$。

**推论一。** 若对一族趋近最坏风险的先验，存在固定 $R,D,\kappa>0$，按上述方法取各块的后验差边缘（允许按事件删去一部分质量），使 (6) 左侧至少为 $\kappa B_A$，则
$\mathcal M_A\lesssim DR^2\beta\mathcal M_B/\kappa$。反之，无界反例在任何固定 $R,D$ 下都须使每一种此类重组的可行能量占比趋于零。有限先验的极小极大过渡可用 [后验差稿第 4 节](../posterior.md) 的弱紧性论证。

**推论二。** 对任意事件 $E$，若其上
$$
 \sum_i\|T(X_{J_i})\|_{\rm op}\le Lr,\qquad L\ge1, \tag{7}
$$
则
$$
 \mathbb E\Big[\mathbf1_E\sum_i\|X_{J_i}\|_\omega^2\Big]
 \lesssim D L^2\beta\mathcal M_B . \tag{8}
$$
取 $\mu_i$ 为 $X_{J_i}$ 限制在事件 $E$ 上的未归一化边缘。每个样本块的算子范数不超过 $Lr$，且 $\mathbb E\sum_i\|T(Z_i)\|_{\rm op}\le Lr/2$。对每个固定 $Z_i$，其余块的范数和不超过 $Lr$ 的条件概率至少一半，由独立性和 Markov 不等式得到。取 $R=2L$ 即可。若只有 $\mathbb E\sum_i\|T(X_{J_i})\|_{\rm op}\le Lr$，但各块的范数逐个确定性地不超过 $Lr$，同一证明也适用。特别是所有块为单点时，每项确定性地不超过 $2r$，只需 $\mathbb E\sum_{h\in J}|X_h|\lesssim r$，允许各重数任意不同。

条件 (7) 也可以换成各块非负费用 $c_i(X_{J_i})$ 的和不超过一，只要各 $c_i(0)=0$，且费用和不超过二的任何拼接都属于 $RK$。证明完全相同。使用费用 $c_i$ 时，式 (8) 中的 $L^2$ 换成 $R^2$。

## 五、一个仅需计数及确定性算子范数的版本

设 $J=\bigcup_i J_i$、$P=J^c$，块内 $s_h$ 可比倍数为 $D$。令
$$
 \Gamma=\sup_{\substack{\operatorname{supp}z\subseteq J\\ z\ne0}}
 \frac{\sum_i\|T(z_{J_i})\|_{\rm op}}{\|T(z)\|_{\rm op}},
 \qquad A_P=\frac{\log(4d)}{nr^2}\sum_{h\in P}\frac1{m_h}.
$$
则
$$
 \boxed{\displaystyle
 \mathcal M_A/\mathcal M_B\lesssim
  D\left[\beta+\Gamma^2(1+A_P)\right].}                                   \tag{9}
$$
此处 $J$ 非空，$P$ 允许为空。不要求全空间投影算子有界。因此在 $D=O(1)$、$\Gamma^2(1+A_P)=O(\beta)$ 时已得所需的无对数比较。

证明中先注意 (4) 及 (5) 可加强。给定任意 $R\ge1$，取
$\alpha=1/(256\max(R,\sqrt\beta))$，仍有 $\alpha R\le1/256$ 且 $16\alpha^2\beta\le\delta$。因此 (5)、(6) 中的 $R^2\beta$ 可换成 $\beta+R^2$，(8) 中的 $L^2\beta$ 可换成 $\beta+L^2$。

令 $E$ 是 $\|T(X_P)\|_{\rm op}\le C r\sqrt{A_P}$。循环嵌入的 $2d$ 个特征值是系数绝对值至多二的线性组合，在 $a$ 内积中的对偶范数平方至多 $4\sum_P1/m_h$。用 (1) 和并集界，取绝对常数 $C$ 足够大得 $\Pr(E^c)\le d^{-4}$。在 $E$ 上，$\|T(X_J)\|_{\rm op}\le r(1+C\sqrt{A_P})$，故可用加强版 (8)，取 $L=\Gamma(1+C\sqrt{A_P})$。其余贡献用 (1) 的单坐标四阶矩界及柯西不等式，
$$
 \mathbb E[\mathbf1_{E^c}\|X_J\|_\omega^2]
 \lesssim d^{-2}\sum_{h\in J}\omega_h/(nm_h)\lesssim 1/n .
$$
若 $nr^2\ge1$，主文第 4 节给出 $\mathcal M_B\gtrsim d/n$。若 $nr^2<1$，同节给出 $\mathcal M_B\gtrsim dr^2$，中心估计即够。

最后在 $P$ 上由后验单坐标尾界，$\mathbb E\|X_P\|_\omega^2\lesssim\sum_P\omega_h/(nm_h)$。在 B 端以 $H-rI/4$ 为中心，在每个 $h\in P$ 加独立公平符号乘 $\lambda_h=c/\sqrt{nm_h(\beta+A_P)}$。循环嵌入和 Hoeffding 不等式给出算子扰动超过 $r/4$ 的概率至多 $4d\exp(-c_1 r^2/\sum_P\lambda_h^2)\le1/16$，取绝对常数 $c$ 足够小即可。逐坐标翻转至少 $7/8$ 的边有两个合法端点，沿合法边按 (4) 之前的单角信息估计（取角零，直接用对角信息）相对熵为 $O(n\beta m_h\lambda_h^2)=O(c^2)$。二点配对的错误概率下界得 $\mathcal M_B\gtrsim\sum_P\omega_h\lambda_h^2$。合并并对有限先验取上确界，得到 (9)。

例如 $J$ 为一组内点滞后，$h\le(1-\epsilon)d$，且对所有实数 $z_h$，有
$$
 \sum_{h\in J}|z_h|\le C_S\left\|\sum_{h\in J}z_h\cos(h\theta)\right\|_\infty
 \quad (0\notin J).
$$
取单点分块，$D=1$。以单位指数向量测试 $T(z)$，得到
$\|2\sum (1-h/d)z_h\cos(h\theta)\|_\infty\le\|T(z)\|_{\rm op}$，所以 $\Gamma\le C_S/\epsilon$。此时只要 $A_P=O(\beta)$，无论这些滞后的重数相差多大、样本数如何，都有 $\mathcal M_A\lesssim_{C_S,\epsilon}\beta\mathcal M_B$。这类充分条件与 [v8 多组界](../../v8/groups.md) 的不同，在于此处用投影范数的总和代替最大值，结论不再乘组数。对于 $\Gamma$ 很大的集合，原来的分组方法仍可能更强。

## 六、两把尺同时白化的版本

沿用 [联合度量稿](../joint.md) 的 $N_A,N_B$，令 $\Lambda=\max(1,\sup_{z\ne0}N_B(z)^2/N_A(z)^2)$。这里允许两尺不同差。把滞后空间按 $N_A$ 正交归一化，再选一组对角化损失二次型的正交基。此基下把 $\omega$ 的特征值分成块，块内最大与最小值之比至多 $D$。记 $\Pi_i$ 为各块的 $N_A$ 正交投影。若所有块覆盖全空间并且
$$
 \sum_i\|T(\Pi_i z)\|_{\rm op}\le \Gamma\|T(z)\|_{\rm op}
 \qquad\hbox{对所有 }z,
$$
则对所有 $n\ge1$，
$$
 \mathcal M_A/\mathcal M_B\lesssim D(\Lambda+\Gamma^2). \tag{10}
$$
这里可检验的代价是投影后的算子范数总和。该条件不由同差性自动推出。

证明如下。A 端以 $C_A=(T_0+3rI/4)_{AA}$ 白化，真实白化协方差至多 $4I/3$。对 $v\in K$，用于测量原型的矩阵 $C_A^{-1/2}D_A(v)C_A^{-1/2}$ 的算子范数至多 $4/3$，Frobenius 范数为 $N_A(v)$。取白化经验协方差在该线性像上的正交投影，再逆变回滞后空间。所得无偏估计量在 $N_A$ 内积下重复第四节的二次型证明，单次算子范数上界 $16/9\le3$、Frobenius 上界 $(4/3)N_A(v)\le3N_A(v)$，故 (1) 对新坐标仍成立。

B 端直接用 $T_0+3rI/4+\alpha T(z)$，$z\in RK$，$\alpha=1/(256\max(R,\sqrt\Lambda))$，没有余弦调制。样本协方差至少为 $2C_B/3$，故成对相对熵至多 $(9/16)n\alpha^2N_B(z-z')^2\le\delta n N_A(z-z')^2$。相应的重构风险至多 $2\alpha^{-2}\mathcal M_B$。重复 (6) 及 (8) 的重组证明，选 $R=2\Gamma$ 即得 (10)。
