# 截断损失权重和只计算高行内部的重数

2026 年 12 月 17 日，v15 后研究草案。延续[后验复制稿](rev-info.md)的模型和有限先验引理。这里不要求全部困难坐标权重可比，还允许在同一条距离上按点对拆分。尚未证明下文的充分条件覆盖所有同差表。

## 1. 两个可计算的余量

记 $w_h=(d-h)/m_h$，$c_h=(2-\mathbf1_{h=0})m_h$，$x_h=\sqrt{c_h}\,\delta_h$。给定非负向量 $v$ 和距离集 $J$，令
$$
 \mathcal B_J(v)=\max\left\{\sum_{h\in J}v_h u_h:
 0\le u_h\le1/n,\quad \sum_{h\in J}u_h/c_h\le r^2\right\}.
$$
全部距离时简写 $\mathcal B(v)$。把 $c_hv_h$ 从大到小排列，依次用完各上限或总预算即可。特别地
$$
 \mathcal B_J(v)\le\min\left\{
 n^{-1}\sum_{h\in J}v_h,\ \ r^2\max_{h\in J}(c_h v_h)\right\}.
 \tag{1}
$$
空集值为零。取任意 $\lambda>0$，置
$$
       w'_h=\min(w_h,\lambda),\qquad
       B_{\rm top}=\mathcal B((w-\lambda)_+).
$$
记 $\mathcal M'_S,\mathcal G'_\sigma$ 是把损失换为 $w'$ 的风险，参数和观测不改变。于是
$$
 \begin{aligned}
  \mathcal M'_S &\le\mathcal M_S\le \mathcal M'_S+36 B_{\rm top},\\
  \mathcal G'_\sigma &\le\mathcal G_\sigma\le
            \mathcal G'_\sigma+\max(1,\sigma^2)B_{\rm top}.
 \end{aligned}                                                     \tag{2}
$$
理由是对任意有限先验，所有正的对角损失权下最优规则都是同一后验均值。设其坐标均方误差为 $u_h$。总和 $\sum u_h/c_h\le r^2$ 由与中心比较和完整 Toeplitz 位移第一列得出。协方差实验用滞后乘积平均，按[二次型方差界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)得 $u_h\le36/n$，平移实验直接有 $u_h\le\sigma^2/n$。分别除以上述常数即可使用预算。对所有有限先验取上确界得到 (2)。不要求两个问题的最坏先验相同。

因此孤立极大权不需要决定整个比较常数。尤其
$$
                    B_{\rm top}\le\frac1n\sum_{h:w_h>\lambda}(w_h-\lambda).
 \tag{3}
$$
若这些坐标按倍数分档，也可以用各档的个数乘档内最大权重再除以 $n$。对很靠近右端点的坐标，(1) 的第二项可能更小。

## 2. 有允许误差的后验复制

沿用[后验复制稿](rev-info.md)式 (1)。将 $\Lambda$ 取为对角的 $w'$，以 $\lambda$ 代替 $w_*$。该稿第 2 节在 $\lambda\ge\|\Lambda\|$ 下原样有效。若对相同侧信息 $s$ 有
$$
 D_{\rm KL}(Q_{x,s}\|Q_{y,s})
 \le \frac{cm}{8\lambda}\|x-y\|_{w'}^2+
                     C_0m\sum_h e_h(x_h-y_h)^2,\qquad e_h\ge0,
 \tag{4}
$$
则同一证明给出
$$
 B_P \le 2R_a+C(c,C_0)\lambda\sum_h e_h u_h .                   \tag{5}
$$
这里 $B_P=\sum w'_h u_h$，$u_h$ 是给定 $S,P$ 的后验坐标均方误差，$R_a$ 是给定 $S,Q$ 的任意有界规则风险。额外项来自 $\mathbb E(x_h-x'_h)^2=2u_h$。只需在后验复制下对 (4) 取平均。若 $P$ 是噪声系数固定的整组平移，或是 $m\asymp n$ 的原协方差样本，则在完整模型或单组投影模型下，$\sum e_hu_h\lesssim\mathcal B_J(e)$。任意增加侧信息仍满足这一上界。

当一个试验能以缩放 $\alpha$ 使
$$
 D_{\rm KL}(Q_{x,s}\|Q_{y,s})
 \le C m\alpha^2\sum_h \rho_h(x_h-y_h)^2,
$$
取固定 $\Gamma\ge1$，$\alpha>0$ 充分小，可在 (4) 中用
$$
                    e_h=(\rho_h-\Gamma w'_h/\lambda)_+ .          \tag{6}
$$
高权坐标用直接比较，低权坐标只需承担没有被侧信息去掉的部分。

## 3. 逆向只看高行内部的点对

给定固定 $K,L,\Gamma,\sigma$，设 $d\le K n^L$。使用[余数分组稿](rev-eta.md)的 $H,W,B_h$ 和组 $J$，$B$ 为分母的尺。每一组独立选择高点集 $R\subseteq B$，写 $P_R$、$P_L$ 为 $R$ 及其补集的坐标投影。要求
$$
 \max_{u\notin R}\sum_{v\in B:\, |u-v|\in J}1/m_{|u-v|}\le K n/H .
 \tag{7}
$$
空低集时取左端为零。两端皆在 $R$ 的每条距离 $h\in J$ 再任意选部分点对组成对称掩码 $F_h$，保留的条目取 $V_h$ 的原值，其他取零。要求
$$
 B_h^F=H^{-3/2}W^{1/2}F_hW^{1/2},\qquad
                  \left\|\sum_{h\in J}(B_h^F)^2\right\|\le Kn.       \tag{8}
$$
令 $U_h=P_R V_h P_R-F_h$，$\rho_h=\|U_h\|_F^2$，即尚未处理的点对数占该条距离总点对数的比例，零距离按点数计。取 (6) 的 $e_h$。则
$$
 \boxed{\quad
 \mathcal G'_\sigma\ \lesssim_{K,L,\Gamma,\sigma}\
    H^3\mathcal M'_B + \lambda\sum_J\mathcal B_J(e).
 \quad}                                                         \tag{9}
$$
式中求和不能直接换成一个完整预算，因为不同组各自可选不同的母参数。也可始终用 (1) 的第一项得到更简单的 $\lambda\sum_h e_h/n$。

**一个只需局部重数的选择。** 令 $R$ 为违反 (7) 的全体点，$k=|R|$。取 $F_h=P_R V_h P_R$ 当 $m_h\ge k/n$，其他距离取 $F_h=0$。由余数分组稿式 (11) 前 $WR'$ 的行和估计，增大绝对常数后 (8) 成立。此时
$$
 \rho_h=\begin{cases}
 m_h(R)/m_h,&m_h<k/n,\\
 0,&m_h\ge k/n .
 \end{cases}
$$
只需对 $m_h<k/n$ 的距离检查
$$
              m_h(R)\le\Gamma(d-h)/\lambda                       \tag{10}
$$
就能令 (9) 的额外项为零。在 $w_h\ge\lambda$ 时 $e_h$ 本来就为零。$k=0$ 时取空掩码。

**证明。** 若 $a>0$，先作交替符号变换。单组白化位移记为 $B(x)$，拆成
$$
 B(x)=\operatorname{sym}M_L(x)+B_F(x)+B_U(x),
 \qquad
 M_L(x)=H^{-3/2}W^{1/2}P_L D_B(x)(P_L+2P_R)W^{1/2}.
$$
这里 $\operatorname{sym}M=(M+M^\top)/2$，$B_F,B_U$ 为相应掩码的白化映射。由[余数分组稿](rev-eta.md)式 (7)、(9) 得各映射的 Frobenius 范数上界和 $M_L$ 的输出平方和 $O(Kn)$。仅有 $M_L(x)$ 和 $B_F(x)+B_U(x)$ 在真实组参数上需要统一算子界，来自未施加距离掩码的点投影压缩。

未处理的映射还有更细的界
$$
                \|B_U(z)\|_F^2\le C\sum_{h\in J}\rho_h z_h^2 .   \tag{11}
$$
在余数分组稿式 (7) 计算白化 Gram 元素时，只对所剩有向点对求和。外层固定距离 $h$ 时有 $\rho_h c_h$ 个选择，内层仍被 $CH^3 e^{-c|h-g|/H}$ 控制。交换两距离，取小再用几何平均，得
$$
 |\langle B_h^U,B_g^U\rangle|
    \le C e^{-c|h-g|/H}\sqrt{\rho_h\rho_g}.
$$
剩余类间隔对每行的指数和给固定上界，故得 (11)。零余量坐标不会出现在该映射中。

令 $P_0=x+\sigma_0g/\sqrt n$，$S=(Y_1,Y_2,Y_3)$ 为额外三份独立相同的组平移，$\sigma_0=2\sigma$，均给定 $x$ 独立。四份合并恰为整组平移的原噪声水平，三个正交剩余观测为无信息噪声。置 $U=B_F(Y_1)$，预备事件为 $\|U-B_F(x)\|\le C_2$。按[后验复制稿](rev-info.md)第 4 节，(8) 给坏概率不超过 $(4dn)^{-3}$。取足够大的固定半径，$\Pi$ 为对称算子范数球上的 Frobenius 投影。给定 $S$，$Q$ 为 $n$ 列独立实高斯，协方差
$$
                       I+3\alpha\,\Pi(B_U(x)+U).
$$
好事件上投影不起作用。对所有侧信息，包括坏值，(11) 与高斯相对熵给 $C n\alpha^2\sum_h\rho_h (x_h-y_h)^2$ 的上界。选小的固定 $\alpha$ 后用第 2 节。

其余两块分别取协方差 $I+3\alpha(B_F(x)-U)$ 和 $I+3\alpha\operatorname{sym}M_L(x)$，在好预备值下由 $Y_2,Y_3$ 分别按[单侧引理](one-sided.md)替换。设计范数由 (7)、(8)、普通 Gram 界和[矩形矩界](fwd-rectangular.md)控制。合并三块样本时逐列相加除以 $\sqrt3$。统一选取固定 $\alpha$ 满足侧信息替换、(4) 和乘积先验要求。接下来按后验复制稿第 4 节取 $\theta=\alpha H^{-3/2}$ 并合并各组。原问题可直接用坐标输出。

截权后每组采用 $w'$ 加权坐标球，半径改为 $\theta R_J$，其中 $R_J^2=r^2\max_{h\in J} w'_h c_h$。取达到此最大值的 $h$，在原模型中从 $T_0+3rI/4$ 出发，分别作零扰动与仅第 $h$ 个滞后偏移 $\varepsilon r/\sqrt{nc_h}$ 的扰动，$\varepsilon>0$ 为小绝对常数。两个点都合法。中心最小特征值至少 $3r/4$，故 $n$ 份高斯的 KL 至多 $C\varepsilon^2$。两点检验给 $\mathcal M'_B\gtrsim w'_h r^2/n\gtrsim R_J^2/(2dn)$，因 $c_h\le2d$。坏项总和至多 $C\sum_J R_J^2(4dn)^{-3}\lesssim\mathcal M'_B$，适用于任意 $\lambda>0$。有界 $n$ 时 $d$ 也有界，用相同两点界和中心估计即可。这就证明了 (9)。

## 4. 正向与拼接

令 $I_A$ 为正向需要额外编码的距离集，令
$$
                     e_h^A=(\mathbf1_{\{h\in I_A\}}-\Gamma w'_h/\lambda)_+ .
$$
若满足[后验复制稿](rev-info.md)式 (7) 的读取条件，或者符合[增补正向稿](fwd-info.md)的设计和预备估计条件，则不需要对 $I_A$ 另加权重下界。对充分大的固定 $\sigma$，
$$
                 \mathcal M'_A\lesssim
                   \mathcal G'_\sigma+\lambda\,\mathcal B(e^A).   \tag{12}
$$
原因是相应 $Q$ 读取 $I_A$ 的高噪声平移，增补稿还加上只依赖 $x_{I_A}$ 及已知侧信息的条件协方差。两种情形都可调小 $\|x_{I_A}-y_{I_A}\|^2$ 在相对熵界中的系数，直接套用 (4)–(6) 即可。坏预备值仍按单滞后两点下界吸收。

合并 (2)、(9)、(12)，得到
$$
 \frac{\mathcal M_A}{\mathcal M_B}
 \lesssim H^3+
 \frac{B_{\rm top}+\lambda\mathcal B(e^A)+
               \lambda\sum_J\mathcal B_J(e)}{\mathcal M_B}.      \tag{13}
$$
故分子中三个预算之和只需不超过 $O(H^3\mathcal M_B)$。右侧的 $\mathcal M_B$ 可用 [v14 小样本下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 与 [v7 预算下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md) 的较大者替代，以便只检查已知参数。也可以选取不同的截权水平，分别比较分子与完整平移、完整平移与分母，对截断差额各用一次 (2)。这并未证明一般情形下总能选到适当的权重和掩码。
