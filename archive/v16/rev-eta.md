# 按距离剩余类取乘积先验，把逆向谱因子降到三次方

2026 年 12 月 17 日，v15 后推导。上游为 [v15 矩阵球比较](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 式 (2)、[单侧高斯设计](one-sided.md)、[矩形矩界](fwd-rectangular.md) 和 [v14 高斯级数估计](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md)。以下证明改进[三次维数逆向稿](reverse-cubic.md) 中的谱参数因子。此为 AI 研究草案，尚待独立审查。

## 1. 结论与切分理由

沿用[三次维数逆向稿](reverse-cubic.md)第 1 节的实高斯 Toeplitz 模型。$\mathcal M_S(n)$ 的损失是完整 $d$ 阶矩阵的平方 Frobenius 误差，$\mathcal G_\sigma(n)$ 观察 $x+\sigma g/\sqrt n$，其中 $x_h=\sqrt{c_h}\delta_h$，$\delta_h$ 是第 $h$ 条滞后的位移，$c_h=(2-\mathbf1_{h=0})m_h$。记 $E(x)$ 为完整位移，$D(x)=E(x)_{SS}=\sum_h x_h V_h$，$V_h$ 为观测子阵的滞后指示阵除以 $\sqrt{c_h}$。记
$$
 \eta=\frac{1-2|a|+r}{1+r},\qquad H=\eta^{-1/2}\ge1,\qquad
 H^2 r\le1+r\le2 .
$$

**逆向命题。** 给定固定 $K,L,\sigma>0$。若 $d\le K n^L$ 且 $dr^2\le K n^3$，则有与 $a,r,d,n,p,S$ 无关的常数 $C=C(K,L,\sigma)$ 使
$$
 \boxed{\quad\mathcal G_\sigma(n)\le C H^3\mathcal M_S(n).\quad}   \tag{1}
$$
若再接受[同范围的正向比较](fwd-cubic.md)，则每对完整同差尺的风险比满足 $\mathcal M_A(n)/\mathcal M_B(n)\lesssim_{K,L}\eta^{-3/2}$。结合列明适用条件的旧预算界及相配下界，可以在这一范围按其条件拼接。这里没有对 $dr^2/n^3$ 任意发散且 $\beta=H^3$ 远小于既有对数项的一切参数证明相同上界。

直接把全体滞后一起白化，两个逆平方根的乘积使平方信息的粗比较损失 $H^4$。本稿将相邻距离分到不同组。单组只需承受 $H^3$ 的平方信息因子，所有组同时使用独立先验，合法性由局部球的缩放余量保证。**在分母下界中给估计者额外揭示其余组的参数**，避免误把各组边缘风险下界直接相加。没有给原实验的真实样本作分组，也不要求各组真实样本独立。

## 2. 组投影及可同时取值的子模型

令 $M=\lceil H\rceil$，以 $h\equiv\pm j\bmod M$ 将 $0,\ldots,d-1$ 分为非空类 $J$，$0\le j\le\lfloor M/2\rfloor$。共 $s\le\min(d,M)\le2H$ 组，且每组至多 $2+2d/M$ 个滞后。设 $P_J$ 是对应的坐标投影，$\mathcal X$ 为原位移坐标集，$\mathcal X_J=P_J\mathcal X$，组坐标延拓到整向量时在其余位置补零。对 $x_J\in\mathcal X_J$ 有
$$
 \|E(x_J)\|_{\rm op}\le2r,\qquad
 \sum_{h\in J}\delta_h^2\le r^2.                                \tag{2}
$$
第一式由循环群正交性。令 $U_t$ 为对角酉阵，第 $b$ 项为 $e^{2\pi i t b/M}$。在 $U_t E(x) U_t^*$ 上乘 $e^{-2\pi i t j/M}$ 后对 $t=0,\ldots,M-1$ 平均，即保留有向差属于一个剩余类的部分，故算子范数至多 $r$。合并 $\pm j$ 两类，重合时只取一次，即得实对称矩阵 $E(P_Jx)$。第二式直接用原位移的第一列，甚至各组分别选取不同母参数时仍逐组成立。

取 $T_*=T_0+3rI/4$，固定 $0<\alpha\le 1/16$，令 $\theta=\alpha H^{-3/2}$。对任意独立选择的 $x_J\in\mathcal X_J$，
$$
          T'=T_*+\theta\sum_J E(x_J)                              \tag{3}
$$
都合法，因为 $\|\theta\sum_J E(x_J)\|\le 2s\theta r\le4\alpha r/\sqrt H\le r/4$。从而 $T'\succeq T_0+rI/2$ 且 $\|T'-T_0\|\le r$。

固定一组 $J$，把其余所有 $x_{J'}$ 告知估计者。估计时可从协方差
$$
                 C+\theta D(x_J),\qquad C=(T_0+rI/2)_{SS}         \tag{4}
$$
的 $n$ 列样本加独立已知高斯噪声，得到 $T'_{SS}$ 样本。所加协方差为 $rI_p/4+\theta\sum_{J'\ne J}D(x_{J'})\succeq0$，由上面的同一三角估计保证。式 (4) 本身也正定。这样每组可用同一个白化中心 $C$，无需控制未知其余组造成的白化变化。

## 3. 单组白化及矩形负载

通过交替符号共轭可假设 $a\le0$，滞后位移只会逐个变号，所有损失、重数及等方差平移实验不变。以下 $W=C^{-1}$，矩阵行列以 $S$ 中的原位置标记。存在绝对常数 $C_1,c>0$，有
$$
        0\le W_{uv}\le C_1 H \exp(-c|u-v|/H),\qquad
        \|W\|\le C_1 H^2 .                                     \tag{5}
$$
事实上写 $b=|a|,\ c_0=1+r/2,\ \Delta=\sqrt{c_0^2-4b^2}$。$c_0-2b\ge(1+r)\eta/2$，$\Delta\ge 1/(\sqrt2 H)$。$W$ 的非负 Neumann 展开只计算在 $S$ 相邻图内的路径，逐项至多是全整数线上路径的和。后者的逆元为 $\Delta^{-1}\rho^{|u-v|}$，$\rho=2b/(c_0+\Delta)$，由二阶差分方程与原点归一化直接核对。$b=0$ 时逐点解释。因 $1-\rho\ge\Delta/(c_0+\Delta)\gtrsim H^{-1}$，即得 (5)。

后面反复用到同一事实。对于每个固定位置 $v$ 和组 $J$，整数集 $\{u:|u-v|\in J\}$ 至多落在公差 $M$ 的两条等差数列中，因 $J$ 已同时包含正负剩余类。因此对任意 $c'>0$，
$$
 \sup_{t\in\mathbb R}\sum_{h\in J}e^{-c'|h-t|/H}\le C_{c'},\qquad
 \sup_{i,v\in S}\sum_{u\in S:|u-v|\in J}W_{iu}\le C_2 H .        \tag{6}
$$
若 $M>d$ 也成立。

**单组 Frobenius 收缩。** 对任意矩阵族 $A_h$，只要 $|(A_h)_{uv}|\le2(V_h)_{uv}$，令
$$
    B_h=H^{-3/2}W^{1/2}A_h W^{1/2},\qquad h\in J .
$$
则 $\|\sum_{h\in J}z_h B_h\|_F\le C_3\|z\|_2$。为证此式，令 $D_h=\{(u,v)\in S^2:|u-v|=h\}$，其势为 $c_h$。Gram 矩阵满足
$$
 \begin{aligned}
 |\langle B_h,B_g\rangle|
 &\le\frac{4}{H^3\sqrt{c_hc_g}}\!
       \sum_{(u,v)\in D_h}\sum_{(s,t)\in D_g} W_{us}W_{vt}\\
 &\le C_4 e^{-c|h-g|/(2H)}
                   \min\{\sqrt{c_h/c_g},\sqrt{c_g/c_h}\}.
 \end{aligned}                                                  \tag{7}
$$
给定第一对后，$|u-s|+|v-t|\ge|h-g|$，先提取一半的指数衰减。每个 $s$ 至多有两个 $t$，用余下的 $e^{-c|u-s|/(2H)}$ 求和，内层至多常数乘 $H^3 e^{-c|h-g|/(2H)}$。交换两个距离再取小值。由 (6) 的第一式和绝对行和界得所求。函数的收缩常数可用固定缩放吸收，不能对没有分组的 Gram 矩阵使用同样的常数。

**低行及其交叉项。** 若 $H\le d$，定义
$$
 w_u=\sum_{v\in S:|u-v|\in J}\frac1{m_{|u-v|}},\quad
 B=\{u:w_u>n/H\},\quad k=|B|,\quad P=\operatorname{proj}_{S\setminus B},
 \quad P'=I_p-P .
$$
这里 $B$ 指一组点，和带下标的系数 $B_h$ 不同。由 $\sum_u w_u\le2|J|$ 及 $H\le d$，
$$
                 k\le 2H |J|/n\lesssim d/n .                     \tag{8}
$$
对 $h\in J$ 取
$$
       A_h=P V_h(P+2P'),\qquad M_h=H^{-3/2}W^{1/2}A_h W^{1/2}.
$$
设 $R=\sum_{h\in J} A_h W A_h^\top$。它对称半正定且逐元非负。$A_h$ 任何行的和至多 $4/\sqrt{c_h}$，其中非零数至多二。由 (5) 的行和界，
$$
             (R\mathbf1)_u\le C_5 H^2\mathbf1_{u\notin B} w_u.
$$
因此
$$
   \big\|\textstyle\sum M_h M_h^\top\big\|
     =H^{-3}\|W^{1/2}R W^{1/2}\|
     \le C_6 H \max_{u\notin B}w_u\le C_6 n .                    \tag{9}
$$
空低块的左端为零。真实信号
$M(x_J)=H^{-3/2}W^{1/2}P D(x_J)(P+2P')W^{1/2}$
的算子范数至多 $C_7 H^{1/2} r\le 2C_7$。此处必须先对信号的未遮罩点块取范数，不能由各个 $V_h$ 的范数直接相加。

**高主块。** 令
$$
 D_h'=P' V_h P',\qquad B_h'=H^{-3/2}W^{1/2}D_h'W^{1/2},
 \qquad I=\{h\in J:m_h>\tau n/r^2\},\quad J_0=J\setminus I,
$$
其中 $\tau\ge1$ 是随后取大的固定常数。由 (7)、(2) 及点投影，
$$
 \|B'(x_{J_0})\|_F^2\le C_8\tau n,\qquad
 \|B'(x_J)\|\le C_9 H^{1/2}r\le2C_9.                             \tag{10}
$$
为估计高重数项，置 $R'=\sum_{h\in I} D_h' W D_h'$。和上面相同，逐行有
$$
 (R'\mathbf1)_u
 \le\frac{C_{10}H^2 r^2}{\tau n}\mathbf1_{u\in B}
                  \sum_{v\in B}\mathbf1_{\{|u-v|\in J\}} .
$$
这里**不可直接乘以 $\|W\|$ 再取最大行和**，那会多出 $H$。先按 (6) 对每个 $v$ 固定求和，得
$$
 \max_i(WR'\mathbf1)_i\le C_{11} H^3 k r^2/(\tau n).
$$
$WR'$ 逐元非负，与半正定矩阵 $W^{1/2}R'W^{1/2}$ 相似。谱半径至多最大行和，结合 (8)，
$$
 \boxed{\quad
  \big\|\textstyle\sum_{h\in I}(B_h')^2\big\|
     \le C_{11} k r^2/(\tau n)
     \le C_{12} d r^2/(\tau n^2)
     \le C_{12}K n/\tau .\quad}                                  \tag{11}
$$
整个组的白化信号为
$$
 H^{-3/2}W^{1/2}D(x_J)W^{1/2}
          =\operatorname{sym} M(x_J)+B'(x_J).                    \tag{12}
$$

**当 $H>d$。** 每组至多两个距离，(7) 给每个白化系数 Frobenius 范数为常数量级以下，输出平方和范数直接为 $O(1)$。取 $M(x_J)=H^{-3/2}W^{1/2}D(x_J)W^{1/2}$，$B'=0$，不用 (8)。真信号的算子范数仍由 (2)、(5) 控制。所以不需要在 $H$ 和 $d$ 之间另设关系。

## 4. 单组规则替换

去掉目标的已知中心，现要估计 $v_J=\theta E(x_J)$，其范数至多 $R_0=2\theta r\sqrt d$。将规则正交投影到该组支持的 Toeplitz 子空间内半径 $R_0$ 的球，风险不会增加。记 $Z$ 为 (4) 的 $n$ 列独立样本。对每条有界 Borel 规则 $f$，下文得到只使用 $Y=x_J+\sigma g/\sqrt n$（仅 $J$ 坐标）的规则 $Q_f$，使
$$
 \mathbb E\|Q_f-v_J\|_F^2
 \le C_{13}\mathbb E\|f(Z)-v_J\|_F^2
       + C_{13}R_0^2(4dn)^{-3}.                                  \tag{13}
$$
规则可依赖已知的其余组真值，常数与其无关。以下只要求 $n$ 超过固定门槛，末尾再处理有界 $n$。

将平移观测复制四份，加协方差 $\sigma^2(4I_4-\mathbf1\mathbf1^\top)\otimes I_{|J|}/n$ 的高斯，得到四份独立平移 $Y_i$，噪声系数均为 $\sigma_1=2\sigma$。取
$$
 P_0=B'((Y_1)_I),\qquad
 P_1=\operatorname{proj}_{\|\cdot\|\le 2C_9+1} P_0 ,
$$
投影在实对称空间中按 Frobenius 距离进行。令 $\mathcal E=\{\|P_0-B'(x_I)\|\le1\}$。由 (7)、(11) 和 v14 实高斯乘法矩界，在 $q=\lceil 10\log(4dn)\rceil$ 时，失败概率至多 $(4dn)^{-3}$。确切地，先把线性映射按 $C_3$ 归一为收缩，平方和界 $b\le\max(1,C K n/\tau)$，范数阈值为固定常数乘 $\sigma_1\sqrt{(b+(q+1)\sqrt b)/n}$。先增大 $\tau$，再利用 $d\le K n^L$ 取 $n$ 充分大，阈值至多一。矩界的 $p e^{-2q}$ 充分吸收失败概率。

好事件中设
$$
 U_1=B'(x_I)-P_0,\qquad U_2=B'(x_{J_0})+P_0-P_1 .
$$
则 $P_0+B'(x_{J_0})=B'(x_J)-U_1$ 在投影球内，因而
$$
 \|U_1\|\le1,\quad \|U_2\|\le 4C_9+2,\quad
 \|U_2\|_F^2\le \|B'(x_{J_0})\|_F^2\le C_8\tau n .               \tag{14}
$$
第三式为投影不增距。没有把 $B'(x_I)$ 和 $B'(x_{J_0})$ 各自视为算子有界。

固定第一份好预备值。用四组独立的 $n$ 列实高斯样本，各自的协方差为
$$
 I_p+4\alpha\operatorname{sym} M(x_J),\qquad
 I_p+4\alpha U_1,\qquad I_p+4\alpha U_2,\qquad I_p+4\alpha P_1 .
$$
逐列相加除以二再左乘 $C^{1/2}$，由 (12) 即得 (4) 的样本。

- 第一组用 $Y_2$ 替换。[矩形矩界](fwd-rectangular.md)由 (7)、(9) 在 $d\le K n^L$ 下给 $\|z\mapsto M(z)G\|\le C_{14}\sqrt n$ 的概率至少一半，$G$ 为 $p\times n$ 标准实高斯。选固定整数 $k_0>\max(1,L)$，相应矩阶 $O(\log(4dn))$，用 $d^{1/k_0}\log(4dn)=o(n)$ 即可。由[单侧设计引理](one-sided.md)取跨块 $4\alpha M$，将两端相加除以 $\sqrt2$ 就是第一组的实验。
- 第二组用 $Y_3$ 同法替换。由 (7)、(11) 仍有设计范数界，$-P_0$ 是已知的仿射偏置，不出现在设计线性部分。
- 第三组用 $Y_4$ 替换。由 (7)，将 $B'((Y_4)_{J_0})$ 加上已知 $P_0-P_1$ 后可补独立噪声到对称矩阵空间每个正交坐标方差 $C_3^2\sigma_1^2/n$，使其均值为 $U_2$。按 (14) 使用矩阵球式 (2)，缩放取 $4\alpha$。
- 第四组已知，直接抽样。若无高块，后三组可只用已知标准高斯。

先定 $\sigma_1$ 和 $\tau$，再取 $\alpha>0$ 同时满足 (3)、各块的正定性、单侧设计和矩阵球的固定缩放要求。以上替换均可给定其余输入后施行，每次投影回目标球，辅助变量最后按真实平移观测取条件期望。坏预备值无须由实际规则检测，对不收敛积分按单侧引理的约定置零。投影后的坏事件损失至多 $4R_0^2$。合并得 (13)。

## 5. 极小极大下界的求和

令 $G_J$ 是只在 $\mathcal X_J$ 上、观察该组带噪平移并估计 $E(x_J)$ 的极小极大风险。各组投影正交，分别估计再相加给出
$$
                  \mathcal G_\sigma(n)\le\sum_J G_J .            \tag{15}
$$
这里 $G_J$ 估的是未缩小位移。对任意 $\epsilon>0$，可选各组有限先验 $\pi_J$ 使对应平移 Bayes 风险至少 $G_J-\epsilon/s$。理由是每组真值集有界，把输出限制到共同的闭球后，损失有界，目标线性连续，固定方差高斯平移分布对均值在总变差下连续，故风险族在该组参数集上一致等度连续。先取有限细网逼近最坏风险。有限网的上闭风险向量集合是凸集（允许随机化，取条件均值还可去掉随机化），用有限维分离得到有限先验逼近极小极大风险。此证明不要求原正定参数集闭合。

取乘积先验 $\bigotimes_J\pi_J$，通过 (3) 映到合法参数。给任意原规则 $\widehat T$，将 $\widehat T-T_*$ 正交投影到每组支持的 Toeplitz 子空间，得到 $f_J$。各组目标 $v_J$ 正交，所以原风险下界为组风险之和。固定其余组参数后，按第 2 节在 (4) 后加已知噪声，应用 (13) 并将输出除以 $\theta$。这时 $Y$ 只有本组平移，所固定的其余参数与 $x_J$ 独立，故
$$
 G_J-\epsilon/s
 \le C_{13}\theta^{-2}
 \mathbb E_{\pi_J}\mathbb E_{T'}\|f_J-v_J\|_F^2+
             C_{15} dr^2 (4dn)^{-3}.
$$
积分掉其余组参数并求和，由 $s\le d$ 得
$$
 \mathcal G_\sigma(n)-\epsilon
 \le C_{13}\theta^{-2}\sup_T\mathbb E_T\|\widehat T-T\|_F^2
                    + C_{15} dr^2/n .
$$
最后对 $\widehat T$ 取下确界，$\epsilon\downarrow0$，并用 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) $\mathcal M_S(n)\gtrsim dr^2/n$ 与 $\theta^{-2}=\alpha^{-2}H^3$。有界 $n$ 下直接用 $\mathcal G_\sigma\le dr^2$ 及同一下界。得到 (1)。

**证明边界。** 该方法在单组上将其他参数免费揭示，仅用于分母下界。它不构造从一份平移观测精确模拟整个白化协方差实验的无条件规则，也不主张全滞后白化算子范数平方只有 $O(H^3)$。所以不与[旧的线性变换障碍](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v11/geometry/obstruction.md)矛盾。
