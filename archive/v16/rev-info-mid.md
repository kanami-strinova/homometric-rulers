# 逆向只对中间重数的剩余部分收费

2026 年 12 月 17 日。以下是[局部重数条件](core.md)和[后验复制的截权比较](rev-info-weight.md)的合并推导。与正向加噪的方法相同，辅助试验另外给出被截断矩阵本身的带噪读数。本文把这一操作放在逆向平移到协方差的规则比较里，低重数部分使用 [v15 矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md)式 (2)。这是 AI 推导，仍需独立核查。

## 1. 条件与结论

固定 $K,L,\tau,\Gamma,K'\ge1$ 及 $\sigma>0$，$d\le K n^L$。取 $w_h=(d-h)/m_h,\ w'_h=\min(w_h,\lambda)$，$\lambda>0$。$\mathcal G'_\sigma,\mathcal M'_B,\mathcal B_J$ 的定义见[截权稿](rev-info-weight.md)。按[余数分组稿](rev-eta.md)取 $H=\eta^{-1/2}$、组 $J$、白化矩阵 $W$，在分母尺 $B$ 的每组选择点集 $R=R_J$，令 $P_R,P_L$ 为高、低点投影。要求
$$
              \sum_{v\in B:\, |u-v|\in J}\frac1{m_{|u-v|}}
                          \le Kn/H\qquad(u\notin R).              \tag{1}
$$
把每个高块距离 $P_R V_hP_R$ 的点对分成三部分 $E_h,S_h,I_h$，均为保留相应条目且按全尺重数归一的对称矩阵。记三部分的未定向点对数分别为 $m_h^E,m_h^S,m_h^I$，零距离各自按点数计，三者之和为 $m_h(R)$。映射记为
$$
        A_\bullet(z)=\sum_{h\in J}z_h A_h^\bullet,\qquad
        A_h^\bullet=H^{-3/2}W^{1/2}\bullet_h W^{1/2},
          \quad\bullet\in\{E,S,I\}.
$$
只要求
$$
      \left\|\sum_{h\in J}(A_h^E)^2\right\|\le K'n,\qquad
                           m_h^S\le\tau n/r^2.                   \tag{2}
$$
取
$$
           \rho_h=m_h^I/m_h,\quad
           e_h^B=(\rho_h-\Gamma w'_h/\lambda)_+ .
$$
则
$$
 \boxed{\quad
       \mathcal G'_\sigma\lesssim H^3\mathcal M'_B+
                        \lambda\sum_J\mathcal B_J(e^B).
       \quad}                                                    \tag{3}
$$
常数只依赖开头固定参数。$I_h=0$ 时恢复 [core](core.md) 式 (3)、(4) 的推论，$S_h=0$ 时为截权稿式 (9)。

一个方便的选法是 $k=|R|$，当 $m_h\ge k/(K'' n)$ 时高块全部点对放入 $E_h$，其中 $K''$ 为固定常数。其余距离每条任取至多 $\lfloor\tau n/r^2\rfloor$ 对放入 $S_h$，只把超过该阈值的部分放入 $I_h$。由 core 第 2 节的 $Wv_J$ 行和计算，(2) 成立，$K'$ 可依赖 $K''$。此时
$$
       \rho_h=\mathbf1_{\{m_h<k/(K'' n)\}}
          \frac{(m_h(R)-\lfloor\tau n/r^2\rfloor)_+}{m_h}.
                                                               \tag{4}
$$
也可以按局部重数 $m_h(R)\ge k/(K''n)$ 选 $E_h$，那时 (4) 的指示条件改用局部重数。若某条距离尚未完全放入 $E_h$，也允许先从其余点对中取小重数的免费额度，再只计未处理的比例。$E$ 部分可直接改验 core 式 (3)，只对实际保留在 $E$ 的点对计原表分母的行费用。

## 2. 真实信号与矩阵球

单组合法参数写作 $x$，即 $x\in P_J\mathcal X$。记 $\delta_h=x_h/\sqrt{c_h}$，$c_h=(2-\mathbf1_{h=0})m_h$。由[截权稿](rev-info-weight.md)式 (11) 的点对 Gram 估计，
$$
 \|A_\bullet(z)\|_F^2\le C\sum_{h\in J}\frac{m_h^\bullet}{m_h}z_h^2,
 \qquad
 \|A_S(x)\|_F^2\le 2C\sum_{h\in J}m_h^S\delta_h^2\le2C\tau n .  \tag{5}
$$
各映射及掩码并集的欧氏到 Frobenius 范数至多固定常数。真实高块整体 $D=A_E(x)+A_S(x)+A_I(x)$ 的算子范数至多固定 $C_0$，由完整组的点投影及 $H^{1/2}r\le2$ 得到。低行及交叉块按截权稿取 $\operatorname{sym} M_L(x)$，其中
$$
       M_L(x)=H^{-3/2}W^{1/2}P_L D_B(x)(P_L+2P_R)W^{1/2}.
$$
由 (1) 及[余数分组稿](rev-eta.md)式 (7)、(9)，$M_L$ 具有所需的普通设计界和真算子界。

取 $P_0,Y_1,\ldots,Y_4$ 为五份独立的组平移，利用 $x+\sigma g/\sqrt n$ 加辅助高斯可得，每份标准差系数 $\sigma_0=\sqrt5\,\sigma$。在复制引理中以 $P_0$ 为主观测，$S^{\rm obs}=(Y_1,\ldots,Y_4)$ 为侧信息。置 $U=A_E(Y_1)$，由 (2) 及实高斯乘法界可取固定 $C_1$ 使 $\|A_E(x)-U\|\le C_1$ 的失败概率至多 $(4dn)^{-3}$。

把 $A_I(x)+U$ 按 Frobenius 距离投影到算子范数至多 $C_0+C_1$ 的对称矩阵球，称结果为 $V$。在好预备值下，
$$
 \begin{aligned}
      X_1&=A_E(x)-U,& \|X_1\|&\le C_1,\\
      X_2&=A_S(x)+A_I(x)+U-V,& \|X_2\|&\le 2(C_0+C_1),\\
            D&=X_1+X_2+V,& \|X_2\|_F&\le\|A_S(x)\|_F .
 \end{aligned}                                                  \tag{6}
$$
确实，$A_I(x)+U+A_S(x)=D-X_1$ 已在投影球内，最后一式是同一凸投影对两个输入不增距。此处绝不能假设 $A_S(x)$ 的算子范数先验有固定上界。

## 3. 条件辅助试验

给定 $x,S^{\rm obs}$，辅助试验 $Q$ 与 $P_0$ 条件独立，提供以下两个独立输出。

1. 具有协方差 $I_p+4\alpha V$ 的 $n$ 列独立实高斯。
2. $Z=V+\gamma G/\sqrt n$，$G$ 为对称矩阵空间按 Frobenius 正交坐标标准的实高斯。

取 $\gamma$ 为大的固定常数，$\alpha>0$ 为小的固定常数。对任意侧信息，包含失败值，$\|V\|\le C_0+C_1$。由投影不增距、(5) 及高斯相对熵，
$$
 D_{\rm KL}(Q_{x,s}\|Q_{y,s})
   \le C n(\alpha^2+\gamma^{-2})\sum_{h\in J}\rho_h(x_h-y_h)^2 .
$$
于是[截权稿](rev-info-weight.md)式 (4)–(6) 适用，后验复制只付 $C\lambda\mathcal B_J(e^B)$ 的额外损失。选择顺序是先定 $\sigma_0,C_1$ 及 $\Gamma$，再取 $\gamma$ 足够大。最后取 $\alpha$ 足够小，以便同时用于 KL、单侧设计、矩阵球和乘积先验。

在好 $Y_1$ 下，还需要三组独立的 $n$ 列样本，协方差分别为
$$
 I_p+4\alpha\operatorname{sym}M_L(x),\qquad
 I_p+4\alpha X_1,\qquad I_p+4\alpha X_2 .
$$
第一组由 $Y_2$ 按[单侧设计引理](one-sided.md)替换，第二组由 $Y_3$ 按同一引理的仿射形式替换，使用的输出平方和来自 (1)、(2)。第三组利用
$$
                   A_{S+I}(Y_4)+U-Z .
$$
给定 $x,Y_1$，此量均值为 $X_2$，噪声协方差与真值无关，且由 (5) 至多 $(C\sigma_0^2+\gamma^2)I/n$。补独立高斯到此方差后，应用 [v15 矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md)式 (2) 和 (5)、(6)。注意这里不能将 $Z$ 再作为其他规则的独立输入。$Q$ 的第一部分与这份矩阵平移给定 $x,Y_1$ 后独立。把各块逐列相加除以二，就得到白化后的目标协方差 $I_p+\alpha(\operatorname{sym}M_L(x)+D)$。

最后按[截权稿](rev-info-weight.md)第 3 节，用 $\theta=\alpha H^{-3/2}$ 取乘积先验。第 (5) 式中的后验复制余项属于未缩放的组目标，求和时不再乘 $\theta^{-2}$。坏预备值用组球半径及单滞后两点检验吸收。由此得到 (3)。

## 4. 与正向条件拼接

将 [core](core.md) 式 (1) 中的高块距离分配到三个部分。正向要求的是 $E$ 中每一条保留后按**局部**点对数作 Frobenius 归一，所得系数族输出平方和至多 $cn$，低行费用按整尺取至多 $cn$。$S$ 中每条至多 $\tau n/r^2$ 个未定向点对，对应[正向的中间重数稿](fwd-info-cubic.md)式 (1) 中最后一项的常数取 $2\tau$。以该稿 $F,N,J$ 对应本稿 $E,S,I$，由其式 (2) 在 $I$ 中只付 $\rho_h^A=m_h^I/m_h$ 的比例，得到
$$
 \mathcal M'_A\lesssim \mathcal G'_\sigma+
               \lambda\mathcal B(e^A),\qquad
 e^A_h=(\rho_h^A-\Gamma w'_h/\lambda)_+ ,
$$
便与这里的 (3) 在同一个平移实验上拼接。具体地，由截权稿式 (2)，
$$
 \mathcal M_A\lesssim
 H^3\mathcal M_B+\mathcal B((w-\lambda)_+)
       +\lambda\mathcal B(e^A)+\lambda\sum_J\mathcal B_J(e^B).
 \tag{7}
$$
两端均可按各自的高点数 $k$ 取 $k/(cn)$ 为高重数门槛，正向按局部重数、逆向按局部或整尺重数。两端也都可以只对不够高的每个距离取出至多 $\lfloor\tau n/r^2\rfloor$ 个已有点对给小重数部分。剩余计入 $I$ 的局部重数若均不超过 $\Gamma(d-h)/\lambda$，则两个 $e$ 都为零。最后只需检查高权尾部 $\mathcal B((w-\lambda)_+)$。这个尾部可大可小，不能一概省去。
