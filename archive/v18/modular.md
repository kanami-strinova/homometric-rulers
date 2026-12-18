# 用模乘重排距离的双向风险比较

2026 年 12 月 18 日。v17 发布后研究稿。问题是如何让被大量高重数距离隔开的困难位置集中在同一个窗口。以下判据允许把物理距离排到一个更长的圆周上，按可逆整数乘法重新排列，再分块。无需假定传感器实际按圆周排列。它也适用于困难距离没有共同大因子的情形。

## 1. 适用条件

沿用[活动坐标定理](active-grid.md)的模型、$m_h,L_0,F_E,Z_E$。设 $n\ge2$，$1-2|a|+r\ge c_0>0$。给定 $0<\epsilon<1$，奇整数 $K\ge3$，整数 $U\ge128$，$P=KU\ge2d-1$。取任意与 $P$ 互素的整数 $g$。记 $[x]_P$ 为落在 $[-P/2,P/2)$ 的同余代表，令
$$
 h(k,s)=[g(kU+s)]_P,\qquad k\in\mathbb Z/K\mathbb Z .
$$
$k$ 的正负一律用居中代表。$|h|\ge d$ 表示补零位置，没有观测。把 $0,\ldots,d-1$ 分成难集 $D$ 与易集 $E$，要求 $D\subset[0,(1-\epsilon)d]$。取 $b=\lceil5U/8\rceil$、$u=\lfloor U/8\rfloor$、$t_s=(1-|s|/b)_+$，定义
$$
 B_k=\sum_{\substack{|s|<b\\ |h(k,s)|\in D}}t_s^2/m_{|h(k,s)|},\qquad
 I=\{0\le k\le (K-1)/2:B_k>0\}.
$$
对 $k\in I$ 要求整个小窗 $|s|<u$ 都有 $|h(k,s)|\le(1-\epsilon)d$。在这些行定义
$$
 Q_k=U^{-1}\sum_{|s|<u}m_{|h(k,s)|}.
$$
取固定 $C\ge1$，要求
$$
 \log(2Kn)\le Cn,\quad Z_E\log(2Kn)\le Cnr^2,\quad
 B_k Q_k\le CU\ (k\in I),\quad |\{k\in I:r^2Q_k>CU\}|\le Cn .       \tag{1}
$$
若 $E$ 为空可略去前两项。条件中没有 $K\le Cn$。

在循环群上用 $c_{-k}=\bar c_k$，只在 $\pm I$ 支撑。两支分别取 $c_k=v_k$ 或 $c_k=\mathrm i v_k$（$k\ge0$，虚支 $v_0=0$）。各支要求
$$
 \|c\|_*=\max_{0\le t<K}\left|\sum_k c_k e^{2\pi\mathrm i kt/K}\right|\le r.
$$
观测是 $k\in I$ 上相互独立的 $v_k+\sqrt{U/(nQ_k)}\,G_k$，$G_k$ 为标准实高斯，损失为 $d\sum_{k\in I}|\hat v_k-v_k|^2$。两支极小极大风险之和记作 $G_*$。虚支零坐标不需观测。

**命题。** 常数只依赖 $C,c_0,\epsilon$。同表的每个真实布局满足
$$
 \boxed{L_0+G_*\ \lesssim\ \mathcal M_S\
           \lesssim\ G_*+F_E/n+dr^2/n.}                            \tag{2}
$$
若 $F_E/n\lesssim L_0+G_*$，则所有同表布局的风险比有常数上界。与线性分块相比，末端不再损失 $Ur^2$，代价是困难距离及下界小窗都须远离物理末端。

## 2. 上界所需的精确恒等式

把真实位移记为 $T_d(\delta)$，令
$$
 y_l=(1-|[gl]_P|/d)_+\delta_{|[gl]_P|},
 \qquad Y_t=\sum_{l\bmod P}y_l e^{2\pi\mathrm i lt/P},
$$
补零位置约定乘积为零。由于 $g$ 可逆，$Y_t$ 恰为 $T_d(\delta)$ 在频率 $2\pi g^{-1}t/P$ 的单位复指数向量上的 Rayleigh 商。故 $\max|Y_t|\le r$。这一三角权是从有限 Toeplitz 范数得到有界符号的必要步骤，不能径直假设原系数的三角多项式有同一界。

定义 $z_k(\theta)=\sum_{|s|<b}t_s y_{kU+s}e^{\mathrm i s\theta}$。记 $F_b(x)=\sum_{|s|<b} t_s e^{\mathrm i sx}\ge0$。对每个 $0\le t<K$ 成立
$$
 \sum_k z_k(\theta)e^{2\pi\mathrm i kt/K}
  =\frac1U\sum_{j=0}^{U-1} F_b\left(\theta-\frac{2\pi(t+jK)}P\right) Y_{t+jK}.   \tag{3}
$$
展开右边，$j$ 求和仅保留 $l-s=kU$。因 $b<U$，权重之和恰为一。故 $z_{-k}=\bar z_k$ 且 $\|z\|_*\le r$。实、虚分支由 $z$ 与逐项共轭的半和、半差得到，各自范数不增。Parseval 给 $\sum_k|z_k|^2\le r^2$。

**把原读数换成平移读数。** 固定一个 $\theta$。写 $z=z_D+z_E$。每个物理绝对距离在所有有符号 $(k,s)$ 中至多出现四次，每种符号的原像唯一、窗宽小于 $2U$。以第一批 $\lfloor n/2\rfloor$ 个样本逐距离平均估计 $E$，代入得 $\hat z_E$。对每个循环频率，二次型系数的 Frobenius 范数至多 $C'\sqrt{Z_E}$。样本协方差范数至多三，故偏差大于 $x$ 的概率至多
$2\exp\{-c n\min(x^2/Z_E,x/\sqrt{Z_E})\}$。用 (1) 在 $K$ 点求并，得 $\|\hat z_E-z_E\|_*\le C_1r$，失败率至多 $n^{-2}$。此处没有对 $\theta$ 求并。

沿用[活动坐标证明第 2–3 节](active-grid.md)，在 $\pm I$ 支撑的共轭对称子空间中，选使 $\|z_0+\hat z_E\|_*$ 距下确界小于 $r$ 的首个有理候选。与 $z_D$ 比较可知 $\|z_D-z_0\|_*\le(3+2C_1)r$。对每支残差 $v$ 归一化为 $x_k=\sqrt{Q_k/U}\,v_k$。每一归一化读数的系数平方和由 $B_kQ_k/U$ 控制，物理坐标重叠至多四，故整个线性映射的 Frobenius 到欧氏范数有界。第一批样本在 $r^2Q_k>CU$ 的行上提供先导，其他行填零。先导误差中 $z_0$ 相消，至多 $Cn$ 行的球网界与其余行的 Parseval 界给固定欧氏误差半径，额外失败率至多 $e^{-n}$。

条件于第一批，用第二批以及 [v17 小投影引理第 1 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/audit-projection.md)估计残差。先缩小映射至收缩，取噪声系数至少 $\max(64,16R)$，$R$ 为缩放后的先导误差半径。加回先导后，各支的参数半径和噪声均至多放大固定倍，可用同步缩放和补噪把加权风险控制于 $O(G_*)$。加回 $z_0+\hat z_E$，投影到完整循环球。坏事件付 $O(dr^2)$。易集补回代价不超过 $O(F_E/n)$，因为
$d(1-|h|/d)^2\le d-|h|$ 且重叠有界。

**解码。** 在 $2U$ 个等距角度做逆变换，对每个 $h\in D$ 取唯一 $l=g^{-1}h\bmod P$，选其最近的中心 $kU$，平局固定处理。该项 $|s|\le U/2$，$t_s\ge1/5$，三角权至少 $\epsilon$。因 $2b-1<2U$，其系数无混叠。按角度平均并用 Parseval，总损失受上述粗误差的固定倍控制。$E$ 直接用第一批估计。由 $n^{-2}+e^{-n}\lesssim1/n$ 得 (2) 上界。

## 3. 同一重排的下界

取 $\mathcal L=[\lceil u/8\rceil,\lfloor u/4\rfloor]\cap\mathbb Z$，每行独立选同一支的合法 $c^{(\ell)}$。令 $\phi_\ell=2\pi\ell/u$。在每个 $k$ 的 $|s|<u$ 小窗，给物理有向差 $h(k,s)$ 分配系数
$$
 D_\ell(h(k,s))=\frac{1-|s|/u}{u}
          \Re(c^{(\ell)}_k e^{\mathrm i s\phi_\ell}).
$$
其余位置为零。小窗互不相交，系数实偶，非零时物理位置全部合法。在 $P$ 阶循环矩阵的任一频率 $t$，取实部前的符号是
$$
 \left(\sum_k c^{(\ell)}_k e^{2\pi\mathrm i gkt/K}\right)
                 \frac{F_u(2\pi gt/P+\phi_\ell)}{u}.
$$
后一个因子非负，遍历 $0\le\ell<u$ 和为一。取实部等同于平均相反频率处的符号。因此任意行子集的和都具有算子范数至多 $r$。截取前 $d$ 行列没有混叠，仍保留此界。以 $T_0+(r/2)I+\alpha\sum D_\ell$ 为真实参数，$0<\alpha\le1/4$。

取居中的连续 $u$ 个余数正交解码。窗权至少 $1/(2u)$，正弦族与余弦族各自的平方和为 $u/2$，每个有向差的物理损失权重至少 $\epsilon d$。因此两信号的平方损失至少为
$$
 \frac{\epsilon d\alpha^2}{8u}\sum_{\ell\in\mathcal L}\sum_{k\in I}|v^{(\ell)}_k-\tilde v^{(\ell)}_k|^2 ,
$$
此处外层指标是 $\ell\in\mathcal L$，内层为 $k\in I$。先把任何矩阵估计投影到合成映射的仿射像即可逆解。另一方面单行观测平方 Frobenius 范数至多
$2U u^{-2}\sum_k Q_k|v_k|^2\lesssim\|x\|_2^2$。由于 $T_0+(r/4)I\succeq(c_0/4)I$，按这个基准加 $\alpha D_\ell(x_0)$ 白化的代价有界，$x_0$ 为投影到合法行的先导，取 $\alpha\le1/8$ 即可。

为明确比较方向，对每支取近最难有限先验，逐行独立复制。给定其他行，将一行的归一化高斯平移拆为两份方差 $2/n$ 的独立读数。首份仅留高精度行，其余填零，再投影到归一化支撑球，得合法 $x_0$。由 (1) 和 Parseval，除 $e^{-n}$ 的概率外 $\|x-x_0\|_2\le R_1(C)$。用第二份减去先导并除以 $\sqrt2$，取 $\alpha$ 充分小，使白化后的单行线性映射范数满足 [v17 逆向引理第 6 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/band-comparison.md)的 $2^{-12}/(1+R_1)$ 门槛。将真实数据的有界行估计规则换到平移实验上，其他行与 $rI/4$ 相加是已知正半定噪声。规则最终投影到行球，失败支付 $O(dr^2e^{-n})$。于是行风险至少为该支平移风险的固定倍减此余项。行数 $\asymp u$，合并两支再用 $L_0\gtrsim dr^2/n$ 的真实风险下界吸收，得到 (2)。

## 4. 仍有待解决的问题

这条判据把是否有好分块改为是否存在一个合适的模数与乘数。它不保证任意真实表都能这样重排。困难距离逼近末端、对所有重排都缺乏均匀小窗、或 $1-2|a|+r$ 同时逼近零时，仍需别的方法。
