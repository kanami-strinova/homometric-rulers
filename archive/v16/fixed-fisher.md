# 固定维仿射协方差族的严格 Fisher 门槛

2026 年 12 月 17 日，v15 后的独立推导，尚待交叉复核。本文是[单侧转移常数稿](one-sided-constants.md)的固定维补充。它处理所有有界规则、所有目标的比较，允许任意固定的仿射正定协方差族。证明使用典型协方差截断、复积分移线和变换的等距性。常数依赖固定模型与维数，不能直接据此解决维数发散的稀疏尺问题。

## 1. 陈述

设 $K\subset\mathbb R^d$ 紧、凸、有非空内部。给定实对称 $p\times p$ 矩阵仿射族
$$
  \Sigma_x=\Sigma_0+\sum_{j=1}^d x_j A_j\succ0,\qquad x\in K ,
$$
其中至少一个 $A_j$ 非零。样本试验 $P_x$ 为 $n$ 次独立 $N(0,\Sigma_x)$，平移试验 $G_x$ 为 $Y=x+\sigma g/\sqrt n$，$\sigma>0$ 固定，$g$ 标准正态。定义 $\Lambda_n\ge1$ 为以下比较常数的下确界，若集合为空取无穷。对每个有界实 Borel 规则 $f$，存在一个平移规则 $Q_f$，对所有 $x\in K,b\in\mathbb R$ 同时有
$$
 E_{G_x}(Q_f-b)^2\le\Lambda_n E_{P_x}(f-b)^2.                    \tag{1}
$$
不要求下确界取到。有限维向量目标可逐坐标处理。记单样本 Fisher 信息矩阵及其最大相对强度为
$$
 I_{jk}(x)=\tfrac12\operatorname{tr}(\Sigma_x^{-1}A_j\Sigma_x^{-1}A_k),
 \qquad \rho=\sigma^2\sup_{x\in K}\|I(x)\|_{\rm op}.
$$

**命题。**

* 若 $\rho<1$，存在 $c,C>0$ 使充分大 $n$ 有
  $$
                  e^{-Cn}\le\Lambda_n-1\le e^{-cn}.               \tag{2}
  $$
* 一般地 $\liminf_n\Lambda_n\ge\max(1,\rho)$。特别当 $\rho>1$ 时，乘法常数不可能趋于一。

本命题未判定临界点 $\rho=1$。标量相关模型 $C(x)=\theta x,\ |x|\le1,\ 0<\theta<1$ 中，$\Sigma_x$ 有两个固定特征方向，特征值为 $1\pm\theta x$。于是
$$
           \rho=\frac{\sigma^2\theta^2(1+\theta^2)}{(1-\theta^2)^2}.
$$
这个严格门槛覆盖小信号条件以外的模型，例如 $\theta=4/5$、$\sigma=1/4$ 时 $\rho=41/81<1$。单侧设计证明的优点是依赖设计事件定量地控制维数，此处不具备这种性质。

## 2. 三个局部计算

以下证明上界，固定 $\rho<\alpha<1$，并取 $K$ 的一个小闭凸邻域 $K'$，使所有 $\Sigma_y$ 仍正定且 $\sigma^2\|I(y)\|$ 的上确界严格小于 $\alpha$。写 $p_y$ 为 $P_y$ 的联合密度，$S=n^{-1}\sum_i X_iX_i^\top$。密度中对数行列式和逆矩阵在 $K'$ 的一个统一小复邻域解析延拓，实点取原本实值分支。下列估计常数对 $x,y\in K'$ 一致。

**似然的二、四阶矩。** 对小复向量 $z$，写 $L_x(z)=p_{x+z}/p_x$，
$B_x(z)=\Sigma_x^{-1/2}(\sum_j z_j A_j)\Sigma_x^{-1/2}$。高斯积分给出
$$
 E_x L_x(z)\overline{L_x(w)}
       =\det(I-B_x(z)B_x(\bar w))^{-n/2}.                         \tag{3}
$$
只需把两个标准化协方差 $D=I+B_x(z),E=I+B_x(\bar w)$ 放入积分，使用 $D(D^{-1}+E^{-1}-I)E=I-B_x(z)B_x(\bar w)$。小邻域内高斯二次型实部为正，分支取零点值一。取 $w=z$ 展开可得
$$
 \|L_x(z)\|_{L^2(P_x)}
      \le \exp\{n\alpha\|z\|^2/(2\sigma^2)\},\qquad
 \|L_x(z)\|_{L^4(P_x)}
      \le \exp\{Cn\|z\|^2\}.                                       \tag{4}
$$
第一式中对数的二阶项为 $n z^*I(x)z/2$。第二式可对单样本积分后取 $n$ 次幂，四阶矩对数在原点值为零，一阶导数为四倍得分实部的期望，亦为零，二阶导数在小邻域一致有界。另有 $E_x L_x(z)=1$，由实点延拓即得。

**典型集上的密度。** 定义 $D_y=\{\|S-\Sigma_y\|_F\le\epsilon\}$，其中 $\epsilon>0$ 为待固定小常数。任意充分小的固定半径 $\epsilon$ 有 $\sup_{y\in K'}P_y(D_y^c)\le C e^{-c_\epsilon n}$。这是对有限个条目使用指数矩界，单样本各条目绝对值不超过相关两个平方和的一半，故其中心化对数矩母函数在统一小邻域内被 $Ct^2$ 控制。在 $D_y$ 上，小实向量 $s$ 满足
$$
  |p_{y+is}| \le p_y\exp\{n\alpha\|s\|^2/(2\sigma^2)\}.              \tag{5}
$$
确实，$n^{-1}\log p_y$ 除常数外为
$-\{\log\det\Sigma_y+\operatorname{tr}(\Sigma_y^{-1}S)\}/2$。实点一阶项乘 $i$ 后实部为零。在 $S=\Sigma_y$ 处，关于参数的 Hessian 为 $-I(y)$，且对 $S$ 仿射。故对数模之差的二阶主项为 $s^\top I(y)s/2$，误差为 $O(\epsilon\|s\|^2+\|s\|^3)$。先选 $\|s\|$ 的小上限，再减小 $\epsilon$ 可得 (5)。

**较远参数的代价。** 在 $D_y$ 上，对任意 $x,y\in K'$，
$$
  \log(p_y/p_x)
  \le n\{\alpha\|y-x\|^2/(2\sigma^2)+C\epsilon\|y-x\|\}.           \tag{6}
$$
将 $S$ 换为 $\Sigma_y$ 后，得到 $n$ 倍单样本相对熵 $D(N_y\|N_x)$，其中 $N_y=N(0,\Sigma_y)$。它关于 $y$ 的 Hessian 恰为 $I(y)$，因 $\operatorname{tr}(\Sigma_x^{-1}\Sigma_y)$ 为仿射，零阶和一阶项在 $x$ 消失。沿线段积分即得二次项。余项用 $\|\Sigma_y^{-1}-\Sigma_x^{-1}\|_F\le C\|y-x\|$。

## 3. 不依赖真值的规则

取 $\tau>0$ 充分小，使 $\|s\|_\infty\le\tau$ 时 (5) 和所需复延拓均成立。令 $s=\sigma u/\sqrt n$，$u$ 为标准实高斯。对 $y\in K'$，取
$$
 T_y(f)=\Re E_u\mathbf1_{\|s\|_\infty\le\tau}
                   \int_{D_y} f\,p_{y+is},\qquad
 Q_f(y)=T_y(f)/T_y(1).                                             \tag{7}
$$
这里及后文 $\int f p$ 均对全部样本的 Lebesgue 测度积分。对 $y\notin K'$，记 $w=\Pi_Ky$ 为欧氏投影，令 $Q_f(y)=E_w(f\mid D_w)$。所有定义均可测，(5) 给出绝对可积性。规则实线性并保持常数。

对任意已选定的小 $\epsilon$，充分大 $n$ 时一致有 $T_y(1)=1+O(e^{-cn})$。证明时将 $\|s\|$ 限制在更小固定球内，以 (4) 和 $P_y(D_y^c)$ 的指数界，可将 $D_y$ 换为全空间只付指数小代价。此时密度积分等于一。球外用 (5) 与 $\alpha<1$ 积分，即使计入立方体外遗漏的纯高斯质量也为指数小。由 (5) 还有
$$
 |Q_f(y)|\le C\int_{D_w}|f|p_w,\qquad
 w=y\text{ 若 }y\in K',\quad w=\Pi_K y\text{ 若 }y\notin K'.        \tag{8}
$$

固定 $x\in K$，取 $h=f-E_x f$ 并将其归一到 $E_x h^2=1$。若方差零则各密度均正，结论直接成立。写 $t=y-x=\sigma g/\sqrt n$。由 (6)、(8) 和 Cauchy 不等式，
$$
 |Q_h(y)|^2\le C\exp\{n[\alpha\|t\|^2/(2\sigma^2)+C\epsilon\|t\|]\}.
$$
这里 $\|w-x\|\le\|t\|$。选固定 $L$ 充分大，使 $\|t\|>L\epsilon$ 时线性项能被 $(1-\alpha)\|t\|^2/(4\sigma^2)$ 吸收。因此
$$
     E_g\mathbf1_{\|t\|>L\epsilon}|Q_h(Y)|^2=O(e^{-cn}).            \tag{9}
$$
先固定 $\tau$，再选 $L$，最后把 $\epsilon$ 取得足够小，使 $\|t\|\le L\epsilon$ 必有 $y\in K'$ 且 $\|t+is\|$ 落在 (4) 的邻域内。$C,c$ 可随这组固定数变化。

## 4. 指数小的偏差

断言 $|E_g Q_h(Y)|\le C e^{-cn}$，常数对所有上述 $x,h$ 一致。由 (9) 只需考虑 $\|t\|\le L\epsilon$。此处 (4) 给
$$
 \left|\int_{D_y} h\,p_{x+t+is}\right|
 \le \exp\{n\alpha(\|t\|^2+\|s\|^2)/(2\sigma^2)\}.
$$
该界乘上 $(t,s)$ 的高斯密度后可积且总积分一致有界，故可去掉 (7) 的分母并限制在充分小固定联合球 $\|t\|^2+\|s\|^2\le b^2$，误差指数小。取 $b$ 足够小使 $D_y^c$ 蕴含 $\|S-\Sigma_x\|_F>\epsilon/2$。用 (4) 和 Hölder，
$$
 E_x|h L_x(t+is)|\mathbf1_{D_y^c}
 \le \|L_x(t+is)\|_4\,P_x(D_y^c)^{1/4}=O(e^{-cn})
$$
成立，其中还可缩小 $b$。去掉 $D_y$ 后，联合球内积分为零，因为 $t+is$ 的限制分布圆对称，解析函数 $E_x h L_x(z)$ 在原点为零。该处只需在球内作相位平均。

## 5. 移线给出可积的平方界

本节证明
$$
 \limsup_n\sup_{x,h}E_g|Q_h(Y)|^2\le\rho,                          \tag{10}
$$
其中 $h$ 在 $P_x$ 下均值零、方差一，且有界，界的大小可任意。第一步是控制 $\|t\|\le L\epsilon$ 内的尾部。若在 (7) 里直接对 $u$ 用 Jensen，得到的平方界可能不再可积。本节改用复移线。

写 $R_n=\tau\sqrt n/\sigma$ 并令
$$
 F_{x,n,h,y}(z)=E_x h\mathbf1_{D_y} L_x(\sigma z/\sqrt n).
$$
(7) 的分子是将 $F_{x,n,h,y}(g+iu)$ 乘以标准高斯密度，在 $\|u\|_\infty\le R_n$ 上积分取实部。在每个变量上依次把积分线段平移 $i g_j/2$。固定 $g,y$ 时 $D_y$ 不随 $u$ 改变，故 Cauchy 定理适用。全移线后的积分取实部为
$$
 \Re\int_{\|u\|_\infty\le R_n}
 F_{x,n,h,y}(g/2+iu)
         e^{\|g\|^2/8-i\langle g,u\rangle/2}\,d\gamma_d(u),        \tag{11}
$$
$\gamma_d$ 为标准实高斯测度。每个端点侧面的误差一致为 $O(e^{-cn})$。具体地，设侧面上变量为 $u+iv$，其中 $u$ 有一坐标等于 $\pm R_n$，每个 $v_j$ 介于 $0,g_j/2$ 之间。由 (4)，含密度的被积函数模至多
$$
 C_d\exp\{-(1-\alpha)\|u\|^2/2 +(\alpha/2+1/8)\|g\|^2\}.
$$
各边的长度乘积至多 $C n^{d/2}$。因 $\|g\|\le L\epsilon\sqrt n/\sigma$，把 $\epsilon$ 相对 $\tau$ 取得充分小即可吸收正指数。对 (11) 主项本身再用 (4)，得到
$$
 |Q_h(Y)|\mathbf1_{\|t\|\le L\epsilon}
     \le C\exp\{(1+\alpha)\|g\|^2/8\}+C e^{-cn}.                    \tag{12}
$$
该界的平方在标准实高斯下可积，因 $(1+\alpha)/4<1/2$。对 (11) 中的 $u$ 积分，指数尾部另有 $-(1-\alpha)\|u\|^2/2$ 的一致控制。

## 6. 局部极限保留全部有界规则

取任意 $n\to\infty$，$x_n\in K$，$h_n$ 为上述中心化、归一化规则。可取子列使 $x_n\to x_*$，并令
$$
       F_n(z)=E_{x_n}h_nL_{x_n}(\sigma z/\sqrt n).
$$
这些函数在半径随 $\sqrt n$ 增大的复球内解析，由 (4) 在每个固定紧集上一致有界。逐球取对角子列可令其局部一致收敛到整函数 $F$，满足 $F(0)=0$ 及 $|F(z)|\le e^{\alpha\|z\|^2/2}$。对任意固定的 $g,u$，在 (11) 里把 $F_{x_n,n,h_n,y}$ 替换为 $F_n$ 所付误差趋零，仍由第 4 节的四阶界与典型集尾界得到。因此由 (9)、(11)、(12) 及支配收敛，$Q_{h_n}(x_n+\sigma g/\sqrt n)$ 在 $L^2(\gamma_d)$ 中趋于
$$
   \Re\int_{\mathbb R^d} F(g/2+iu)
             e^{\|g\|^2/8-i\langle g,u\rangle/2}\,d\gamma_d(u)
          =\Re E_u F(g+iu).                                       \tag{13}
$$
等号对固定 $g$ 把移线反向移回即可，由 $\alpha<1$ 和 $F$ 的增长界，侧面积分趋零。

式 (3) 的核在紧集上一致趋于
$$
 E_{x_n} L_{x_n}(\sigma z/\sqrt n)
        \overline{L_{x_n}(\sigma w/\sqrt n)}
 \ \longrightarrow\ \exp(z^\top J\bar w),\qquad J=\sigma^2 I(x_*).
$$
这来自对数行列式的一阶项，其余为 $O(n^{-1})$。正交换坐标使 $J=\operatorname{diag}(\lambda_j)$，$0\le\lambda_j\le\rho$。令 $F(z)=\sum_\nu a_\nu z^\nu$。任意有限组复系数 $b_\nu$ 满足
$$
 \left|\sum_\nu b_\nu a_\nu\right|^2
         \le \sum_\nu |b_\nu|^2\,\lambda^\nu/\nu!.
$$
事实上，把 (3) 对 $z,\bar w$ 的 Taylor 系数看成相应似然系数的 Gram 矩阵，在有限 $n$ 先用 $E_{x_n} h_n^2=1$ 的 Cauchy 不等式，再取极限。系数收敛由 Cauchy 积分公式保证。故 $\lambda^\nu=0$ 时 $a_\nu=0$，其余满足 $\sum_\nu |a_\nu|^2\nu!/\lambda^\nu\le1$。因 $a_0=0$，
$$
 E_{Z}|F(Z)|^2=\sum_\nu|a_\nu|^2\nu!\le \rho
$$
对标准圆高斯 $Z$ 成立。由[逆热等距](one-sided-constants.md)和 (13)，此子列上的实规则二阶矩极限至多为 $\rho$。若 (10) 失败，选择违反该界的序列便与上述子列结论矛盾。这里没有要求所有 $h_n$ 具有同一上确界。

## 7. 回到全目标比较

由 (10)，取 $\rho<q<1$，充分大 $n$ 有 $E_{G_x}(Q_f-E_x f)^2\le q\operatorname{Var}_x f$。由第 4 节，$|E_{G_x}Q_f-E_x f|\le C e^{-cn}\sqrt{\operatorname{Var}_x f}$。写 $a=E_x f-b$，交叉项至多
$$
  2C e^{-cn}|a|\sqrt{\operatorname{Var}_x f}
 \le (1-q)\operatorname{Var}_x f+C'e^{-2cn}a^2 .
$$
故 (1) 以 $1+C'e^{-2cn}$ 成立，得到 (2) 上界。

若要证指数下界，选择内点 $x_0$、单位方向 $v$ 和单位向量 $e$ 使 $e^\top A(v)e<0$，$A(v)=\sum_j v_j A_j$。固定小 $\delta>0$，限制 $x=x_0+\delta u v,\ |u|\le1$。记 $a=e^\top\Sigma_{x_0} e$，$\theta=-\delta e^\top A(v)e/a\in(0,1)$。取 $f=\exp\{-(e^\top X_1)^2/(2a)\}$，则 $E_x f=(2-\theta u)^{-1/2}$。在平移试验对正交方向条件平均，再将 $v$ 方向按 $\delta$ 归一，得到噪声系数 $\sigma/\delta$ 的标量平移。一切目标风险只会减少。[标量下界](one-sided-constants.md)的 Chebyshev 系数证明仅用到这个均值和 $0\le f\le1$，故适用。

最后给出一般下界。取内点 $x_0$ 和单位方向 $v$，设 $I_v=v^\top I(x_0)v>0$，在 $x=x_0+t v,\ |t|\le\delta$ 上估计 $t$。单样本得分
$$
 s(X)=\tfrac12\{X^\top\Sigma_{x_0}^{-1} A(v)\Sigma_{x_0}^{-1}X
                  -\operatorname{tr}(\Sigma_{x_0}^{-1}A(v))\}
$$
在该子模型的期望恰为 $t I_v$，方差为 $I_v+O(\delta)$，由实高斯二次型公式直接得到。把 $n$ 个得分的均值除以 $I_v$ 后裁剪至 $[-\delta,\delta]$，获得有界规则，风险至多 $(I_v+O(\delta))/(n I_v^2)$。对平移试验任一规则，以支撑于此区间、边界消失、Fisher 信息 $J_\pi<\infty$ 的光滑先验作平均。例如可取正比于 $(\delta^2-t^2)^2$ 的密度。贝叶斯风险至少 $1/(n/\sigma^2+J_\pi)$。这是将误差与联合得分的乘积积分分部得到一，再用 Cauchy 不等式。代入 (1)，先令 $n\to\infty$ 后令 $\delta\downarrow0$，得 $\liminf_n\Lambda_n\ge \sigma^2 I_v$。内点稠密及连续性给出命题。

## 8. 解释与限制

该证明中的 Fisher 条件仅在固定维、紧凸、统一正定、协方差对参数仿射等前提下使用。仿射性尤其用于 (6) 的全局大偏差控制，局部正态近似本身无法替代该步。规则由实部和归一化的复积分构造，通常不保持非负性。所得结论是同时覆盖所有真值和目标的乘法平方风险不等式，不能解释成指数精度的总变差模拟。

整函数等距、纠偏和实验比较的相关先例见[文献对照](novelty.md)。本推导没有验证 $\rho=1$ 时的阶，也没有给出 $\rho>1$ 时的精确常数。本页的严格门槛是独立研究草案，未做同行或形式审查。
