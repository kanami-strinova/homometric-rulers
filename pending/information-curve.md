# 多少信息才能支撑最坏风险

2026 年 12 月 18 日 · 公开研究稿 · [有限支撑的补充证明](support.md) · YZsx 项目 · OpenAI Codex 推导与复核

**结论。** 对任意完整尺，给先验设置不超过 $n^2$ 纳特的信息预算后，最坏贝叶斯风险可以同一个局部高斯平移问题作双向比较。单位阵中心时同阶。这部分依赖项目中 [v15 的矩阵球替换引理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/matrix-ball.md)。第二个结论不依赖这个引理。对一类覆盖均匀的尺，全部信息预算下的风险曲线都可确定到常数倍。它排除了普遍存在低信息量近最坏先验的设想。**完整球的无条件最坏风险比仍未闭合。**

## 1. 同一张表给出的局部问题

维数 $d\ge2$，完整尺 $L$ 有 $p$ 点，各滞后重数为 $m_h$。定义
$$
 c_h=(2-\mathbf1_{h=0})m_h,\quad w_h=(d-h)/m_h,\quad
 E(x)_{ij}=x_{|i-j|}/\sqrt{c_{|i-j|}},\quad D_L(x)=E(x)_{LL}.
$$
于是 $\|D_L(x)\|_F^2=\|x\|^2$，$\|E(x)\|_F^2=\|x\|_w^2=\sum_h w_hx_h^2$。无下标的向量范数为欧氏范数，矩阵范数为算子范数。真实参数 $T=T_0+E(x)\succ0$，$\|E(x)\|\le r$，其中 $0<r\le1$，$T_0$ 为主对角一、第一副对角 $a$ 的三对角 Toeplitz 矩阵，$|a|\le1/2$。记
$$
 H=\sqrt{(1+r)/(1-2|a|+r)},\qquad\beta=H^3.
$$

真实数据 $Z$ 为 $n$ 份独立 $N(0,T_{LL})$。$S,Y$ 是前后相邻的两批各 $\lfloor n/8\rfloor$ 份先导样本。风险总用全部 $n$ 份，目标是完整矩阵的平方 Frobenius 损失。$B_L(\pi)$ 表示先验 $\pi$ 的最优平均风险，$\mathcal M_L$ 是完整球极小极大风险。对有限合法先验取上确界，信息用自然对数，
$$
 F_L^{\rm all}(J)=\sup_{I(X;Z)\le J} B_L(\pi),\qquad
 F_L^{\rm inc}(J)=\sup_{I(X;Y\mid S)\le J} B_L(\pi).
$$
两边各自选先验。给任一固定先验比较两种观测的风险，是另一种要求。

令 $K_J=\{x:\|E(x)\|\le r,\ \|x\|^2\le J/n\}$。记 $G_J$ 为在 $K_J$ 上观察 $x+g/\sqrt n$ 后估计 $x$ 的 $\|\cdot\|_w^2$ 极小极大风险，$g$ 为标准高斯。这里不用正定性限制 $K_J$。该风险只依赖共同重数表和 $d,n,r$。

**命题 1。** 对充分大的 $n$、任意 $d,p,a,r$ 以及 $0<J\le n^2$，若接受 v15 矩阵球的两个替换引理，则有绝对常数使
$$
 \boxed{\quad c\,G_J/\beta\ \le F_L^{\rm all}(J)
       \le F_L^{\rm inc}(J)\ \le C\,G_J .\quad} \tag{1}
$$
因此任何有序同差尺对都满足 $F_A^{\rm inc}(J)\lesssim\beta F_B^{\rm all}(J)$。上界只需先导的平均观测平方误差至多常数倍 $J/n$。这将[先前的单侧比较](https://github.com/kanami-strinova/homometric-rulers/blob/v19/pending/information.md)的分母从整个模型改为有同一总信息预算的模型，并给出共同基准。中间的不等式是信息链式法则。

## 2. 先导、权重和上界

令 $q_*=\mathbb E[X\mid S,Y]$。先记
$$
 \mathbb E\|X-q_*\|^2\lesssim I(X;Y\mid S)/n. \tag{2}
$$
为核对，给定 $S,Y$ 独立重抽 $X'$，记 $D^2=\mathbb E\|X-X'\|^2$。只用 $Y$ 的经验二阶矩减中心后投到正交归一滞后基，得无偏 $\widetilde X$。由后验复制，
$\mathbb E\langle X'-X,\widetilde X-X\rangle=D^2/2$。
参考律固定 $(X,S)$ 后令 $X',Y$ 条件独立，保留各自边缘。给定 $X,X',S$，配对的单样本噪声为中心高斯二次型，系数矩阵 $D_L(X'-X)$ 的算子范数至多二，平方 Frobenius 范数为 $\|X'-X\|^2$，真实协方差范数至多三。对角化后用 $-\log(1-u)-u\le u^2$（$|u|\le1/2$），参考律下
$$
 \mathbb E_{\rm ref}\exp\!\left(|Y|[\lambda\langle X'-X,\widetilde X-X\rangle-
 C\lambda^2\|X'-X\|^2]\right)\le1
$$
对小常数 $\lambda>0$ 成立。指数倾斜和相对熵非负给出 $|Y|(\lambda/2-C\lambda^2)D^2\le I(X';Y\mid X,S)\le I(X;Y\mid S)$。最后一步用条件独立 $X'\perp X\mid(S,Y)$ 和复制同律。因 $D^2=2\mathbb E\|X-q_*\|^2$ 得 (2)。

令 $u=\min(1,J)$。对第 $h$ 个坐标单独取半径 $\frac18\min(\sqrt{u/n},r\sqrt{c_h})$ 的正负两点。单滞后矩阵的行绝对和至多两倍系数，两点在 $K_J$，平移实验的二点 KL 至多 $1/32$。故各个 $h$ 均有
$$
 G_J\gtrsim w_h\min(u/n,c_h r^2). \tag{3}
$$
删去集合 $D=\{h:c_h r^2<u/n\}$，其上始终输出零位移。总损失至多 $\max_{h\in D}(w_h c_h)r^2\lesssim G_J$，用了首列界 $\sum_h x_h^2/c_h\le r^2$。若无保留坐标则已完成。否则保留坐标最大权重 $w_*\lesssim n G_J/u$。当 $J\le1$，直接在保留部分输出 $q_*$，由 (2) 得证。

下设 $1<J\le n^2$。把 $q_*$ 舍入至先验凸包内半径 $\sqrt{J/n}$ 的有限网，得 $q$，则 $\mathbb E\|X-q\|^2\lesssim J/n$。在中间样本上对每个 $j\ge0$ 构造候选，只需取到 $2^j J/n\ge4pr^2$。对 $\|x-q\|^2\le2^jJ/n$，令 $\kappa=2^{-1-j/2}$。把实际样本乘 $\sqrt\kappa$ 后加独立协方差 $(1-\kappa)I$ 的噪声。取已知基点 $(1-\kappa)I+\kappa((T_0)_{LL}+D_L(q))$。位移为 $\kappa D_L(x-q)$，算子范数至多一，平方 Frobenius 范数至多 $J/(4n)\le n$。

v15 式 (1) 取归一滞后基的伴随为收缩，允许使用 $\kappa(x-q)+\sigma g/\sqrt n$ 上的规则，$\sigma\ge1$ 为大固定常数。除以 $\sigma$ 后，真值 $v=\kappa(x-q)/\sigma\in K_J$。使用 $G_J$ 的近最优规则，只取保留坐标，按加权范数投到半径 $\sqrt{w_*J/n}$ 的球中。真值也在其中。替换引理的指数余项至多 $C e^{-cn}w_*J/n\lesssim G_J$。把结果乘 $\sigma/\kappa$ 后加回 $q$ 的保留坐标，得到
$$
 \mathbb E_x\|f_j-x\|_{w,\mathrm{keep}}^2\lesssim 2^jG_J
 \qquad(\|x-q\|^2\le2^jJ/n). \tag{4}
$$
可把候选再投影到保留坐标的公共有界凸包。所有候选可以共用中间批次。

用最后 $\lfloor n/4\rfloor$ 份独立样本的无偏读数 $\bar x$ 最小化 $\|f_j-\bar x\|_{w,\mathrm{keep}}^2+P_j$，$P_j=2^j w_*/n$。下文只看保留坐标。给定真值和候选，$e_j=f_j-x$，
$\xi_j=\langle e_j,\bar x-x\rangle_w/\|e_j\|_w$（零分母时取零）。相应单样本系数平方 Frobenius 范数至多 $w_*$。中心高斯二次型对角化和独立平均给 $\mathbb E\xi_j^4\lesssim (w_*/n)^2$。所以 $Z_0=\max_j(4\xi_j^2-P_j/2)_+$ 的期望至多 $Cw_*/n$，用 $\sum_j32\mathbb E\xi_j^4/P_j$ 即可。展开最小化不等式得
$$
 3\|e_{\hat j}\|_w^2/4+P_{\hat j}/2
 \le 5\|e_j\|_w^2/4+3P_j/2+2 Z_0.
$$
分析时取 (4) 中第一个合格的 $j$，则 $2^j\le1+2n\|x-q\|^2/J$。先在给定 $x,q$ 下用 (4)，再平均即得上界。

## 3. 总信息预算内的下界

取 $K_J$ 上使平移贝叶斯风险至少 $G_J/2$ 的有限先验 $\mu$。这可由有界行动球、紧参数集的有限网、平移分布的全变差连续性和有限参数极小极大对偶得到。将先验与其负像等混合，风险的凹性和反射不变性保证风险不减。故可令 $\mu$ 对称。

按模 $M=\lceil H\rceil$ 的相反余数合并为组 $g$，至多 $2H$ 组。从 $\mu$ 的各组边缘**相互独立**地抽 $z_g$，并在组外补零。两个关键界为
$$
 \|E(z_g)\|\le2r,\qquad
 \sum_g\mathbb E\|z_g\|^2=\mathbb E_\mu\|x\|^2\le J/n. \tag{5}
$$
第一式对有向对角线按剩余类投影，写为对角相位酉共轭的离散 Fourier 平均即可。第二式是期望界，并不要求每次拼出的向量都在 $K_J$ 中。

置 $C=(T_0+rI/2)_{LL}$。组内线性映射满足
$$
 \|C^{-1/2}D_L(v_g) C^{-1/2}\|_F\lesssim H^{3/2}\|v_g\| . \tag{6}
$$
具体可参照 [v16 式 (5)–(7)](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/rev-eta.md)。简证如下。交替符号共轭后取 $a\le0$。令 $b=|a|,u=1+r/2,\Delta=\sqrt{u^2-4b^2}$。非负 Neumann 级数按路径逐项由整条整数线的逆核支配，即 $|(C^{-1})_{ij}|\le\Delta^{-1}(2b/(u+\Delta))^{|i-j|}\lesssim H e^{-c|i-j|/H}$。对两个归一距离基 $h,k$ 的白化 Gram 项，固定第一条有向边 $(i,j)$，把第二条边 $(s,t)$ 求和。由 $|i-s|+|j-t|\ge|h-k|$ 提出一半指数，另一半对 $s$ 求和，每个 $s$ 至多有两个 $t$，得到 $CH^3e^{-c|h-k|/(2H)}$，这里 $C$ 表示数值常数。交换两边再取小值消去重数比。组内至多两条公差 $M$ 的等差列，行绝对和 $O(H^3)$，即得 (6)。

取 $\theta=\alpha H^{-3/2}$，$\alpha>0$ 为足够小的绝对常数，设
$$
 T_*=T_0+3rI/4,\qquad T'=T_*+\theta\sum_g E(z_g).
$$
由 (5) 及三角不等式，扰动范数至多 $4\alpha r\le r/4$，所以始终合法。相对 $(T_*)_{LL}$ 白化后扰动算子范数至多 $1/3$。用到该中心高斯分布的平均 KL 控制总信息，利用独立居中消去交叉项，再用 $C\preceq(T_*)_{LL}$ 和 (6)，有
$$
 I(T';Z)\lesssim n\theta^2\sum_g\mathbb E
 \|C^{-1/2}D_L(z_g)C^{-1/2}\|_F^2
 \lesssim n\alpha^2\sum_g\mathbb E\|z_g\|^2\le C'\alpha^2J .
$$
选小 $\alpha$ 即可满足总预算。若对每组各用一次整个预算，这里会多出组数。

真实实验取此有限先验的有界后验均值规则。对每组先减去 $T_*$，只计该组 $\theta z_g$ 的加权误差。固定其他组后，由 $n$ 份协方差 $C+\theta D_L(z_g)$ 的观测添加独立已知噪声就可得到真实数据，所加协方差为 $rI/4+\theta\sum_{f\ne g}D_L(z_f)\succeq0$。在所加噪声上取条件平均不增风险。按 $C$ 白化，写
$$
 U(v_g)=H^{-3/2}C^{-1/2}D_L(v_g)C^{-1/2}/L_0 .
$$
取 $L_0$ 为足够大的固定常数，由 (6) 为收缩，每个 $\|U(z_g)\|_F^2\le J/n\le n$。算子范数由 $\|C^{-1}\|\lesssim H^2$ 和 $\sqrt H\,r\lesssim1$ 一致控制。白化协方差为 $I+\alpha L_0 U(z_g)$。v15 式 (2) 可将规则转移到 $z_g+g_{\rm noise}/\sqrt n$，至多付固定倍数。因此该组真实风险至少为常数乘 $\theta^2$ 乘原边缘先验下只看本组平移的贝叶斯风险。由于其他组独立，给定后本组边缘不变。把各组边缘规则拼接也是原相关先验 $\mu$ 的一个合法平移规则，故各组边缘风险之和至少为 $G_J/2$。汇总即得下界。

## 4. 不用矩阵球引理的全预算界

令 $W=d^2/p^2$，$w_{\max}=\max_h w_h$。对所有 $J>0$ 和 $n\ge8$，有
$$
 c\min\{dr^2,W\min(J,d)/n\}
 \le F_L^{\rm all}(J)\le F_L^{\rm inc}(J)
 \le C\min\{dr^2,w_{\max}\min(J,d)/n\}. \tag{7}
$$
上界来自中心规则、(2) 和逐坐标无偏读数的方差 $O(1/n)$。对整个模型也有同样的上界，去掉 $J$ 即可。

下界沿用 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v14/main.md) 的循环投影，补上信息控制。$d\ge3$ 时将 $T_0$ 的两远角补为 $a$ 得 $C_a$，$2T_0-C_a$ 对称对角占优且对角非负。选出 $a\cos(2\pi k/d)\ge0$ 的共轭频率类，实正交投影记作 $P_i$，则 $\sum_iP_i\preceq C_a\preceq 2T_0$，各投影实对称 Toeplitz、秩为一或二。至少 $d/8$ 类，$d=2$ 时可直接用 $I_2$。写 $C_0=(T_0)_{LL}$，$A_i=C_0^{-1/2}(P_i)_{LL}C_0^{-1/2}$，则 $\sum_i\operatorname{tr}A_i\le2p$。保留 $\operatorname{tr}A_i\le32p/d$ 的类，仍至少 $d/16$ 类。

取独立均匀符号 $\varepsilon_i$，令
$$
 T=T_0+\lambda\sum_i\varepsilon_i P_i,\qquad
 \lambda^2=c_0\min\{r^2,W/n,WJ/(nd)\}.
$$
选足够小 $c_0$，则扰动算子范数至多 $r$，且 $T\succeq T_0/2$。总信息用到固定 $T_0$ 的平均 KL 作上界，
$$
 I(T;Z)\lesssim n\lambda^2\sum_i\|A_i\|_F^2
 \lesssim n\lambda^2p^2/d\le J .
$$
翻转一位的 KL 至多 $Cn\lambda^2 p^2/d^2$，可取小于 $1/8$。实际两点协方差均与 $C_0$ 在常数倍内，且白化差为 $2\lambda A_i$，故上述界由高斯 KL 的二次上界得到。即便揭示其余位，每位判错率仍至少 $1/4$。用估计矩阵减 $T_0$ 在各个 $P_i$ 上的内积符号作判断，正交性给出总损失至少常数倍 $d\lambda^2$，证毕。

因此对所有满足 $m_h\ge c'(d-h)p^2/d^2$ 的完整尺，两条风险曲线在**全部**信息预算下同阶，且总风险为 $\mathcal M_L\asymp\min(dr^2,W d/n)$。若 $B_L(\pi)\ge\eta\mathcal M_L$，必有
$$
 I(X;Y\mid S)\gtrsim_{c',\eta} \min\{d,n p^2 r^2/d\}. \tag{8}
$$
这对每个近最坏先验都成立。它与“可以混入多余信息”有实质区别，后者仅限于某些近最坏先验。

## 5. 原检验点排除普遍的低信息先验选择

取充分大的 $j\equiv7\pmod{23}$，$d=j^8,\ n=\lceil j^{5/2}\rceil,\ p\le j^7,\ a=0,\ r=1$。写 $D=(j^8-12)/23$，$t=4j$，$q=t^2$。在模 $q$ 的整数中取
$$
 R=\{0,\ldots,t-1\}\cup\{0,t,\ldots,(t-1)t\}.
$$
其差集覆盖所有剩余类，因为对 $v\bmod q$，向上取最近的 $t$ 倍数再减去小于 $t$ 的余数即可。令 $S$ 包括 $[0,D]$ 内所有模 $q$ 属于 $R$ 的点、整个初段 $[0,q-1]$ 和 $D$。若 $D-k+1\ge q$，长度 $D-k+1$ 的起点区间每个完整周期至少提供一对差 $k$。较短时用 $(D-k,D)$。于是
$$
 m_k(S)\ge (D-k+1)/(2q),\quad |S|\sim 2D/t.
$$
取低位尺 $P=\{0,1,2,6,8,11\}$，$P'=\{0,1,6,7,9,11\}$，两者正滞后重数同为 $(2,2,1,1,2,2,1,1,1,1,1)$，互非镜像。令 $A=23S+P,\ B=23S+P'$。每个非负滞后唯一写作 $23k+e$，$0\le k\le D,-11\le e\le11$。重数为高低位有向重数之积，故二者完整同差，且相等或反射将迫使低位相等或反射，不可能。两尺点数 $p=6|S|\sim 3 j^7/23$，跨度 $d-1$。又 $d-h\le23(D-k+1)$，故 $w_{\max}\le46q=O(j^2)=O(W)$。

由 (7)，对任一把尺，
$$
 F_L^{\rm all}(J)\asymp F_L^{\rm inc}(J)
 \asymp j^{-1/2}\min\{J,j^8\},\qquad
 \mathcal M_L\asymp j^{15/2}.
$$
因此信息预算 $J=n^2\asymp j^5$ 只能达到完整风险的 $\Theta(j^{-3})$。**任意**达到固定比例完整风险的先验都需要 $\Omega(j^8)$ 新增信息。由 (2) 和 $w_{\max}\lesssim j^2$，先导误差本身也至少为 $c d/n$（直接用完整风险不超过先导目标误差）。这种先验不可能满足先导误差 $O(n)$，也不可能仅根据 $S$ 选出 $\exp(O(n^2))$ 个中心，使真值到最近中心的平均平方距离达到 $O(n)$。若能，则以最近中心为代理，v19 式 (2) 证明中的换测度计算给出的先导误差上界为 $O(n)+O(n^2)/n=O(n)$，矛盾。若改为允许中心依赖 $(S,Y)$，可再另外留出独立的一批 $\lfloor n/8\rfloor$ 观测，在给定 $(S,Y)$ 后重做同样论证。

## 6. 结论的边界

* (1) 的上界和下界主线已由不同 Codex 进程核对。小 $J$ 和小 $nr^2$ 的删权处理是补充推导。(7)–(8) 与整数构造另经一个 Codex 进程审读。未完成全链形式化或人工评审，也未作首创性认定。
* (7) 与构造否定了对所有布局都能抽取低信息量近最坏先验的说法。该例本身的真实风险比有常数上界。仍可能只在具有大风险比的候选布局中找到低信息先验，或用另一条论证比较它们。未得到一般界 $o(\log j)$、真实比值发散下界或新的全样本点数幂次。
* 本轮另有三份方法障碍草稿，分别讨论[总信息与率失真](method-limits.md#entropy)、[单侧线性分解](method-limits.md#linear)及[导数惩罚](method-limits.md#derivatives)。这些是各自带条件的论断，不用于 (1) 或 (7) 的证明。

## 有限核查

[程序](../reviewed/information-curve-check.py)使用 Python 3 和 NumPy。[运行结果](../reviewed/information-curve-check.txt)包括五个小型直积的精确点对计数、五组原参数的整数剩余类证书、$j=7$ 时以 FFT 高位重数和精确低位表核对全部 5,764,801 个非负滞后，以及 120 组投影白化检验。它们不测量真实极小极大风险，也不替代渐近证明。
