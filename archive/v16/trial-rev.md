# 逆向比较中的后验剩余能量和行超载积分

2026 年 12 月 17 日，v15 后限时推导。只讨论原 Toeplitz 球在 $a=0,r=1$ 的逆向。使用 [单侧替换](one-sided.md)、[矩形设计](fwd-rectangular.md)、[高斯矩阵范数](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md) 和 [矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md)。本稿的增量是容许固定概率的不可见失败、按真实后验挑选残差以及对可分配部分的逐行精确优化。它给出新充分条件和失败的必要条件，尚未证明所有尺满足这些条件。

## 1. 模型

完整尺 $B\subset\{0,\ldots,d-1\}$ 的非负距离重数记 $m_h$，包括 $m_0=|B|$。置
$$
 s_h=d-h,\quad c_h=(2-\mathbf 1_{h=0})m_h,\quad
 x_h=\sqrt{c_h}\delta_h,\quad w_h=s_h/m_h .
$$
$T(x)$ 是首列为 $(\delta_h)$ 的完整对称 Toeplitz 位移，$D(x)$ 是在 $B$ 上的主子矩阵。于是 $\|D(x)\|_F=\|x\|_2$，$\|T(x)\|_F=\|x\|_w$。以 $M_B$ 记由 $n$ 个独立中心实高斯列、协方差 $I+D(x)$ 估计 $x$ 的极小极大加权平方风险，参数为 $\|T(x)\|_{\rm op}\le1$ 且 $I+T(x)\succ0$。

平移端的参数集 $\mathcal X$ 可以取闭单位球，或其线性窗像。只要求有界、星形、包含原点，且 $\|T(x)\|_{\rm op}\le A$，其中 $A\ge1$ 固定。允许已知仅滞后集 $J$ 活跃。$G$ 是观察 $Y=x+\sigma g/\sqrt n$ 后在 $\mathcal X$ 上的极小极大加权平方风险，$\sigma>0$ 固定。假设 $d\le K n^L$，$n$ 充分大。下文常数可依赖 $A,\sigma,K,L$ 及固定的行门槛 $b>0$。$G=0$ 时结论平凡。

取任一有限先验 $\pi$，使 $Y$ 的贝叶斯风险至少 $3G/4$。这类先验存在，可用有限参数网和投影后风险的等度连续性。用独立高斯对比噪声把 $Y$ 拆为给定 $x$ 独立的十份
$$
 Y_j=x+\sigma_0 g_j/\sqrt n,\qquad \sigma_0=\sqrt{10}\sigma ,
$$
使其平均仍为 $Y$。第一份给出真实后验均值 $\widehat x$ 和方差 $v_h=\operatorname{Var}_\pi(x_h\mid Y_1)$。这里不把 $v_h$ 逐点放大到先验支持的最坏尺度。

## 2. 充分条件

令 $R$ 是整尺行负载 $\sum_{j\in B:|i-j|\in J}1/m_{|i-j|}>bn$ 的点集，$L_0=B\setminus R$。只对 $R$ 内两点、滞后在 $J$ 的无向边作下列分配，若 $0\in J$ 还包括自环，自环在一行中只计一次。记边 $e$ 的滞后为 $h(e)$。可行分配为
$$
   0\le a_e\le1,\qquad
   \sum_{e\ni i}\frac{a_e^2}{m_{h(e)}}\le bn\quad(i\in R).
   \tag{1}
$$
分配可以依赖 $Y_1$。对应的剩余能量为
$$
   Z=\sum_{e\subset R}\frac{(1-a_e)^2}{m_{h(e)}}
               (x_{h(e)}-\widehat x_{h(e)})^2 .
   \tag{2}
$$

**后验分位数判据。** 存在固定 $\epsilon>0$。只要可测可行分配满足 $\Pr_{\pi,Y_1}(Z>n u)\le\epsilon$，$u\ge0$，则
$$
                  G\le C(1+u)M_B .                               \tag{3}
$$
允许将 $\widehat x$ 换成 $Y_1$ 的任意有界可测函数。特别地，置
$$
   \Phi_b(v)=\min_{a\ {\rm 满足}\ (1)}
      \sum_{e\subset R}\frac{v_{h(e)}}{m_{h(e)}}(1-a_e)^2.
$$
则有
$$
 G\ \le\ C\left[1+\frac1n
  \inf_{\pi:\ {\rm Bayes}_\pi(Y)\ge3G/4} E_{Y_1}\Phi_b(v)\right]M_B ,
 \tag{4}
$$
下确界只需遍历有限先验。条件期望给出 $\Phi_b$，再用 Markov 不等式即可。选择可行解可先把每个 $a_e$ 向下舍入到有限网，费用单调不增，目标值一致逼近后取极限。式 (3) 允许固定小概率上 $\|T(x)\|_F^2$ 远大于 $G$，无需对失败付 $d$ 倍费用。

## 3. 证明，先固定先导量

记 $P_R,P_L$ 为坐标投影，$P_L$ 对应 $L_0$。置
$$
 M_L(x)=P_LD(x)(P_L+2P_R),\qquad
 D_R(x)=P_RD(x)P_R=D_E(x)+D_I(x).
$$
这里 $D_E,D_I$ 是把 $D_R$ 在边 $e$ 的两个对称位置分别乘 $a_e,1-a_e$，下标 $I$ 在此表示剩余边。所有映射均先将 $J$ 外输入置零。有
$$
 D=\operatorname{sym}M_L+D_R,\quad
 \|D_I(x-\widehat x)\|_F^2=Z,\quad
 \|M_L(x)\|_{\rm op}\le2A.
$$
$M_L,D_E,D_I$ 的欧氏到 Frobenius 线性映射范数分别至多 $2,1,1$。若 $M=M_L$ 或 $D_E$，则 $\|\sum_h M(e_h)M(e_h)^\top\|\le 8bn$。确实每个固定滞后在每列至多出现两次，按列做 Cauchy 不等式后用行负载界。$D_E$ 对称，因此反向的平方和也受控。

取 $U=D_E(Y_2)$。由 [高斯矩阵范数](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md) 式 (2) 及 $d\le Kn^L$，选固定 $C_1$ 使 $X_1=D_E(x)-U$ 满足 $\Pr(\|X_1\|_{\rm op}>C_1\mid x,Y_1)\le\epsilon$。亦可用该稿第 4 节将矩阶数增到 $O(\log(4dn))$。这一步只估计误差，未声称掩码后真值的算子范数有界。令
$$
 V=\Pi_{A+C_1}(U+D_I(\widehat x)),\qquad X_2=D_I(x)+U-V ,
$$
$\Pi_c$ 是对称矩阵空间内到算子半径 $c$ 球的 Frobenius 投影。在上述先导成功且 $Z\le nu$ 时，$D_I(x)+U=D_R(x)-X_1$ 已在该球内，投影收缩性给出
$$
   \|X_2\|_F^2\le Z,\quad
   \|X_2\|_{\rm op}\le2(A+C_1),\quad D_R=V+X_1+X_2 .               \tag{5}
$$
记以上好事件为 $\Omega$，它只依赖 $x,Y_1,Y_2$，规则不可假定知道它是否发生。

取 $\alpha=c/\sqrt{1+u}$，$c>0$ 是充分小的固定常数。对固定先导值和所有满足 (5) 及 $\|X_1\|_{\rm op}\le C_1$ 的真值，考虑四组独立样本，各有 $n$ 列，协方差分别为
$$
 I+4\alpha V,\qquad I+4\alpha\operatorname{sym}M_L(x),\qquad
 I+4\alpha X_1,\qquad I+4\alpha X_2 .
$$
列相加除以二得到 $I+\alpha D(x)$。因 $\alpha A<1$，$\alpha x$ 严格落在原参数集合中。原问题的近极小极大规则除以 $\alpha$，可估计 $x$，风险至多 $\alpha^{-2}(M_B+\eta)$，$\eta>0$ 任意。可投影到包含 $\mathcal X$ 的加权闭球。

第一组只需自行生成。第二、三组各利用 [单侧替换](one-sided.md) 的跨块模型，取 $C=4\alpha M_L(x)$ 或 $4\alpha X_1$，两端边际为单位阵，按列相加除以 $\sqrt2$。对其线性部分以 [矩形设计](fwd-rectangular.md) 式 (1) 取固定 $k>L$ 并归一化 Frobenius，得
$$
 \Pr\{\sup_{\|z\|\le1}\|M(z)G_0\|_F\le C_2\sqrt n\}\ge1/2,
 \qquad M=M_L,D_E ,
$$
$G_0$ 是标准实高斯矩阵。所以 $c$ 够小时可分别以 $Y_3,Y_4$ 替换，单次风险至多乘四。第四组先用 $Y_5$ 构造
$$
  [D_I(Y_5)+U-V]/\sqrt{1+u}
$$
再在对称 Frobenius 空间补独立噪声至 $\sigma_0^2 I/n$，这由 $D_I$ 收缩保证。以 $X=X_2/\sqrt{1+u}$ 和恒等线性映射应用 [矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 式 (2)，其假设 $\|X\|_F^2\le n$ 与算子有界由 (5) 保证，替换时的常数系数为 $4c$。

每次替换针对其余独立变量的截面，并投影到同一加权闭球。可先把 $a,\widehat x,U$ 有限化。将 $a$ 向下舍入、$\widehat x$ 在欧氏距离一内离散，因先验及原锚点有界，可使新的 $\sqrt Z$ 至多增加二。将 $U$ 先投影到包含所有 $D_E(x)$ 的大 Frobenius 球会破坏算子误差界，因此只在 $\|U\|_F>\sup_x\|D_E(x)\|_F+\sqrt{|B|}C_1$ 时置零，在剩余紧集上按 Frobenius 误差一以内离散。原好事件上把 $C_1$ 增加一、$u$ 替换成 $2u+8$ 即可。如此对每一组固定先导输出只有有限个可容许真值，在这些真值的样本混合测度下用有限矩形简单函数作 $L^2$ 逼近，再逐个截面替换，误差可任意小。没有好真值的先导输出取零规则。这证明存在只用 $Y_1,\ldots,Y_5$ 的规则 $f$，满足
$$
 E[{\bf1}_{\Omega}\|f-x\|_w^2]\le C(1+u)(M_B+\eta)+\eta ,
 \qquad \Pr(\Omega^c)\le2\epsilon .                              \tag{6}
$$

## 4. 不可见失败只按 $G$ 收费

在 $Y_6,\ldots,Y_{10}$ 各用一个风险至多 $20G$ 的平移估计。存在性来自 $\mathcal X$ 星形，$Y_j/\sqrt{10}$ 可用于 $x/\sqrt{10}$ 的估计。取五个结果中第三近邻半径最小者 $f_0$，计入自身，平局按序号。若三者到 $x$ 的加权距离至多 $t$，则选中者到 $x$ 的距离至多 $3t$。故条件于任一 $x$，
$$
 \Pr\{\|f_0-x\|_w>3t\mid x\}\le\min(1,10(20G/t^2)^3),\qquad
 E[\|f_0-x\|_w^4\mid x]\le C_3G^2 .
$$
把 $f$ 投影到以 $f_0$ 为心、半径 $H\sqrt G$ 的加权球。好事件上投影后误差至多 $\|f-x\|_w+(\|f_0-x\|_w-H\sqrt G)_+$，故平方风险至多 (6) 的两倍加 $2C_3G/H^2$。坏事件上用 $\|f_0-x\|_w+H\sqrt G$，由给定 $x$ 的独立性，贡献至多 $4\epsilon(H^2+\sqrt{C_3})G$。先取 $H$ 充分大，再取 $\epsilon$ 足够小，使两项合计小于 $G/4$。原 $Y$ 的先验风险下界 $3G/4$ 也对随机规则成立，移项再令 $\eta\downarrow0$ 得 (3)。整个证明没有用协方差端样本拆分后风险的稳定性。

## 5. 精确对偶与逐行负载分布

对自环令 $\lambda_e=\lambda_i$，一般边令 $\lambda_e=\lambda_i+\lambda_j$。由 (1) 的严格可行性和有限维凸对偶，
$$
 \Phi_b(v)=
 \sup_{\lambda_i\ge0}
 \left\{\sum_e\frac{1}{m_{h(e)}}
       \frac{v_{h(e)}\lambda_e}{v_{h(e)}+\lambda_e}
              -bn\sum_{i\in R}\lambda_i\right\}.                 \tag{7}
$$
约定 $0/0=0$。逐边极小化的解为 $a_e=v_h/(v_h+\lambda_e)$，分母为零时任意。令
$$
  \mathcal L_q(v)=\sum_{i\in R}\int_0^\infty
  \left(\sum_{e\ni i:v_{h(e)}>t}\frac1{m_{h(e)}}-qn\right)_+dt .
$$
则
$$
    \tfrac14\mathcal L_{4b}(v)\le\Phi_b(v)\le\mathcal L_b(v).       \tag{8}
$$
因为 (7) 中的调和项位于 $\tfrac14\sum_{i\in e}\min(v_h,\lambda_i)$ 与 $\sum_{i\in e}\min(v_h,\lambda_i)$ 之间，且后者按行积分，行内被积负载在 $t$ 上单调不增。也可直接对每行按后验方差从大到小选边到负载 $bn$，取两端均保留的部分，边界用分数。此式允许只分析任一剩余子图，端点相同但应扣除已用负载。

## 6. 参数 $d=j^8,\ n=\lceil j^{5/2}\rceil,\ p\le j^7$

以下令 $b=1$，只使用 $|R|\le2d/n$。记 $m_h^R$ 为 $R$ 内无向重数。对 $m_h^R\le n$ 的滞后令 $a_e=0$，因第一列能量界，后验均值作锚点时其总剩余能量逐真值至多
$$
   \sum_h 2m_h^R(\delta_h-\widehat\delta_h)^2{\bf1}_{m_h^R\le n}
         \le 8 A^2 n .
$$
对 $m_h\ge4d/n^2$ 的其余边令 $a_e=1$，每行至多用 $n/2$ 负载。余下只有
$$
 \mathcal J=\{h\in J:n<m_h^R\le m_h<4d/n^2\}
 \ \subset\ \{h:j^{5/2}<m_h<4j^3\}.                              \tag{9}
$$
在此子图上用门槛 $n/2$ 及 (8)，则
$$
 \frac{G}{M_B}\le C\left(1+
 \frac1n\inf_\pi E\,\mathcal L_{1/2}^{\mathcal J}(v)\right).         \tag{10}
$$
因此若比值发散，则每个近最坏先验在 (9) 内必须有发散的归一化后验超载积分。更强地，对任意固定 $H$，任意可行中段分配在足够大的发散子列上都满足 $\Pr(Z_{\mathcal J}>Hn)>\epsilon$，因为其余部分逐点至多付 $8A^2n$。只靠越来越罕见的坏先导不能导致发散。

## 7. 将先导与后验复制合并

局部剩余边不必全部按 (2) 收费，可让每条边在矩阵球和 [后验复制](rev-info.md) 之间分配。这里给出一个只依赖平移后验、允许先导自适应截权的结论。

设 $\tau_h=\operatorname{Var}_\pi(x_h\mid Y)$，
$r_h=E(\tau_h\mid Y_1)$。十份平移合起来关于 $x$ 的后验正是给定 $Y$ 的后验，因而 $0\le r_h\le v_h$。取任意有界可测 $\lambda=\lambda(Y_1)>0$，满足
$$
 B_\lambda:=E\sum_h(w_h\wedge\lambda)r_h\ \ge G/2 .               \tag{11}
$$
例如取 $\lambda=\max w_h$ 即可。令
$$
 v_h^*=\frac{v_h\, n\lambda r_h/G}{v_h+n\lambda r_h/G},
 \qquad 0/0=0 .
$$
则
$$
 \boxed{\quad \frac{G}{M_B}\le
 C\left(1+\frac1n\inf_{\pi,\lambda} E\Phi_b(v^*)\right).\quad}       \tag{12}
$$
先验同 (4)，截权只受 (11) 限制。

**分配。** 对 (1) 的可行 $a$，把 $1-a_e$ 再写为非负两项 $d_e+k_e$，均只依赖 $Y_1$。相应的矩阵映射记作 $D_d,D_k$。令
$$
  u=\frac1n E\sum_e\frac{d_e^2v_{h(e)}}{m_{h(e)}}
      +\frac1G E\sum_e\frac{\lambda k_e^2 r_{h(e)}}{m_{h(e)}} .       \tag{13}
$$
则 $u$ 的下确界正是 $E\Phi_b(v^*)/n$。逐边极小化 $v_h d_e^2+(n\lambda r_h/G)k_e^2$ 即得。有限网逼近时先向下舍入 $a$，再按两项的最优比例分配，仍可将 $d,k$ 一并离散化并保持三者和为一。因为 $\lambda$ 有界，(13) 误差任意小。以下可先设分配只有有限种取值，锚点与 $U$ 也按第 3 节末离散化。

**规避不受控的 KL。** 令主观测 $P=Y_{10}$、侧信息 $S=(Y_1,\ldots,Y_9)$，$\alpha=c/\sqrt{1+u}$。仍取 $U=D_E(Y_2)$，但令
$$
 V(x)=\Pi_{A+C_1}\big(U+D_k(x)+D_d(\widehat x)\big),
 \qquad X_2=D_d(x)+D_k(x)+U-V(x).
$$
给定 $x,S$，增加独立于 $P$ 的辅助观测 $Q$，包括 $n$ 列协方差 $I+4\alpha V(x)$ 的独立高斯样本及独立的
$$
    Z'=V(x)+\gamma\sqrt{1+u}\,G_0/\sqrt n
$$
（$G_0$ 在对称 Frobenius 空间标准）。由算子投影的 Frobenius 收缩和协方差谱统一有界且远离零，对所有 $S$ 有
$$
 D_{\rm KL}(Q_{x,S}\|Q_{y,S})
 \le C_4 \frac{n(c^2+\gamma^{-2})}{1+u}
           \sum_e\frac{k_e^2}{m_{h(e)}}(x_{h(e)}-y_{h(e)})^2.        \tag{14}
$$
取 $\gamma$ 足够大后，再取 $c$ 足够小。由 (13) 和 Markov 不等式，除去至多 $\epsilon$ 概率，有 $\|D_d(x-\widehat x)\|_F^2\le n(1+u)/\epsilon$。连同 $U$ 的好事件，(5) 仍成立，只需将 $Z$ 改为此距离平方。在 $S,Q$ 端，第一组由 $Q$ 提供，第二、三组不变，第四组改用
$$
        [D_d(Y_5)+D_k(Y_5)+U-Z']/\sqrt{1+u}.
$$
给定 $x,Y_1,Y_2$，这是均值 $X_2/\sqrt{1+u}$ 的高斯观测，独立于所需其余三组，协方差至多 $(\sigma_0^2+\gamma^2)I/n$。用同一个矩阵球引理即可，注意此时 Frobenius 半径平方至多 $C n/\epsilon$。$Z'$ 只在此处使用。有限化后的侧信息截面如第 3 节处理。将 $Y_5,\ldots,Y_9$ 用于投影备份会重复使用 $Y_5$，故这里另作以下调整。

将 $Y_6,\ldots,Y_9$ 中的 $Y_9$ 拆成两份噪声标准差为 $\sqrt2\sigma_0/\sqrt n$ 的独立观测。所得五个备份风险各至多 $40G$，第 4 节的证明仍成立。新的对比噪声可并入 $S$，给定 $Y$ 的后验不变。得到有界规则 $a=f(S,Q)$，其加权风险
$$
     R_a\le C(1+u)(M_B+\eta)+\eta+G/32                           \tag{15}
$$
由先选备份半径、再选 $\epsilon$ 足够小保证。$\epsilon$ 的选择不依赖 $c,\gamma$。这里 $a$ 是估计向量，不再作为分配系数使用。

**条件复制。** 给定 $S,P$ 独立复制 $x'$，按 $Q_{x',S}$ 另取 $Q'$ 并记 $b'=f(S,Q')$。对给定 $Y_1$ 的权重 $\Lambda=\operatorname{diag}(w_h\wedge\lambda)$，用 $P$ 作经验目标。给定 $S,P$ 两个预测向量可交换，故经验平方损失差期望为零。逐个 $Y_1$ 应用 [后验复制](rev-info.md) 第 1、2 节的熵不等式，保留 (14) 的平均值。令 $R_{b'}^\Lambda=E\|x-b'\|_\Lambda^2$，有
$$
 B_\lambda\le R_{b'}^\Lambda,\qquad
 R_{b'}^\Lambda-R_a\le
 \tfrac18(R_a+R_{b'}^\Lambda)
      +C_5E\left[\frac{\lambda}{n}
                 D_{\rm KL}(Q_{x',S}\|Q_{x,S})\right].
$$
确切地，参考分布只把 $Q'$ 改为从 $Q_{x,S}$ 生成，令 $P$ 在给定 $x,S$ 后与两个预测均独立。经验差减去真损失差为高斯，方差至多 $4\sigma_0^2\lambda\|a-b'\|_\Lambda^2/n$。故矩母函数参数可取 $n/(32\sigma_0^2\lambda)$ 并扣除 $\|a-b'\|_\Lambda^2/16$，再用 $\Lambda\preceq\operatorname{diag}(w)$ 即得。右侧熵项由条件独立复制及 (13)–(14) 至多为
$$
 \frac{2C_4C_5(c^2+\gamma^{-2})}{1+u}
    E\sum_e \frac{\lambda k_e^2r_{h(e)}}{m_{h(e)}}\le G/32.
$$
由 (11)、(15) 移项，令 $\eta\downarrow0$ 即证 (12)。

**一个直接的去除规则。** 仍按第 6 节取 $\mathcal J$。在 (9) 内，只需计算满足
$$
                  m_h^R > b_0 n + b_0 s_h/\lambda(Y_1)              \tag{16}
$$
的边产生的超载积分，$b_0$ 为任一固定正数。其余边直接取 $a_e=0$，按 $m_h^R\le2b_0 n$ 或 $m_h^R\le 2b_0s_h/\lambda$ 分别完全计入 $d$ 或 $k$。第一类仍按首列能量，第二类因 $E\sum w_h r_h\le G$ 而在 (13) 只付常数。故假如存在满足 (11) 的先验与截权，使得 (16) 上 $E\mathcal L_{1/2}(v^*)=O(n)$，则 $G\lesssim M_B$，不必截掉任何滞后。式 (16) 的门槛可以比统一 $n$ 大得多，而且 $\lambda$ 由真正承担平移风险的后验选取。

## 8. 若比值发散，则同一先导值上必须同时出现两种后验尺度

这比单独要求 (9) 中有许多滞后更强。记 $D_*=G/M_B$，$F=d/n^3$。以下固定 $b=1$，只在 $D_*$ 大于某个常数时讨论。存在常数 $c>0,C<\infty$，对每一个前述近最坏有限先验，至少有概率 $c$ 的 $Y_1$ 同时满足以下条件。定义
$$
 b_y=\sum_h w_h r_h,\qquad
 \lambda_y=\min\{z\ge0:\sum_h(w_h\wedge z)r_h\ge0.9 b_y\}.
$$
在该事件上 $cG\le b_y\le CG$，$\lambda_y>0$，并且

1. 高权组 $\{h:w_h>\lambda_y\}$ 贡献至少 $0.1 b_y$ 的条件加权风险。
2. 取
$$
  J_y=\{h\in\mathcal J:
       m_h^R>c D_*n,\quad m_h^R>c D_*s_h/\lambda_y\}.
$$
该组中所有权重都小于 $\lambda_y/(cD_*)$，却仍满足
$$
  \mathcal L^{J_y}_{1/2}(v^*)\ge c nD_*,
  \qquad
  \sum_{h\in J_y}\frac{m_h^R}{m_h}r_h
             \ge cD_*G/\lambda_y,\qquad
  \sum_{h\in J_y}\frac{m_h^R}{m_h}v_h\ge c nD_* ,                  \tag{17}
$$
其中 $v^*$ 按 $\lambda=\lambda_y$ 计算。特别地，$\lambda_y\ge cD_*G/(nF)$。

**证明。** 第 4 节的备份给出 $E b_y^2\le C_6G^2$。事实上给定 $Y_1$，$b_y$ 是用全部平移观测的条件 Bayes 风险，不超过用备份的条件平均误差平方，再用 Jensen 即可。又有 $E b_y\ge3G/4$。取 $c_0$ 小、$C_0$ 大，丢掉 $b_y<c_0G$ 和 $b_y>C_0G$ 两类，保留区间 $\mathcal A$ 中的 $E[{\bf1}_{\mathcal A} b_y]$ 至少为 $0.7G$。

记 $q_y=\Phi_1(v^*)/n$，用 $\lambda_y$ 计算。若 $\mathcal A$ 内满足 $q_y\ge c_1D_*$ 的概率小于 $0.05/C_0$，则在 $\mathcal A\cap\{q_y<c_1D_*\}$ 上使用 $\lambda_y$，其余地方改用任意小的固定正数 $\zeta$。此时 $B_\lambda\ge0.9(0.7-0.05)G>G/2$。由于 $v_h^*\le n\zeta r_h/G$ 在改动处成立，直接取 $a=0$，改动处对 $E\Phi/n$ 的贡献随 $\zeta\downarrow0$ 消失。式 (12) 导致 $D_*\le C(1+c_1 D_*)$，固定 $c_1$ 足够小即矛盾。因此可同时要求 $\mathcal A$ 和 $q_y\ge c_1D_*$，事件概率有固定下界。

由连续性，$\sum_h(w_h-\lambda_y)_+r_h=0.1 b_y$，给出高权结论。按第 6 节去掉 $\mathcal J$ 外的边，其代价至多 $8A^2n$。再去掉 $m_h^R\le c_2D_*n$ 的坐标，因 $v_h^*\le v_h$ 且 $\sum_h v_h/m_h\le 2A^2$，所付至多 $2A^2 c_2D_* n$。后一个首列能量界对每个先导值都成立。对 $m_h^R\le c_2D_*s_h/\lambda_y$ 的其余坐标，用 $v_h^*\le n\lambda_y r_h/G$，代价至多 $C_0c_2D_* n$。取 $c_2$ 足够小，余下子图在门槛 $n/2$ 下的最优代价至少 $c_1 nD_*/2$。用 (8) 及全取零分配即得 (17)，常数可统一缩小。由于 $\sum r_h/m_h\le 2A^2$，而 $\mathcal J$ 上 $m_h^R\le 4nF$，即可推出 $\lambda_y$ 的下界。

在 $j$ 参数线上，两个组还需满足
$$
 \text{高权组}\quad m_h< C\,\frac{j^{11}}{D_*G},
 \qquad
 \text{超载组}\quad cD_*j^{5/2}<m_h^R\le m_h<4 j^3 .
$$
这里 $d^2/n^2\asymp j^{11}$，高权组用了 $s_h\le d$。若已用其他下界证得 $G\gtrsim d/\log j$，其门槛即为 $O(j^3\log j/D_*)$。式 (17) 更重要的限制是两个组在**同一后验状态**发生，且加权尺度相隔至少比值 $D_*$ 的固定倍数。前者须真正承担目标风险，后者须在付清可低成本反演的行后仍留下大块条件能量。只含一种权重的高负载例子无法满足该必要条件。本节没有证明所有 Toeplitz 球的后验都禁止这种共存。

## 9. 不求后验的凸优化判据和平方根改进

为便于在单把尺上使用 (12)，以下只用重数、局部图和 $M_B$ 的任一已证下界 $M_0>0$。定义
$$
 \mathcal U=\left\{u\ge0:\quad u_h\le\sigma_0^2/n,\quad
          \sum_h u_h/m_h\le 2A^2,\quad u_{J^c}=0\right\},\qquad
 T_\lambda=\max_{u\in\mathcal U}\sum_h (w_h-\lambda)_+u_h .
$$
对给定 $\lambda>0$、$L_1\ge0$，记
$$
 \rho_h(a)=m_h^{-1}\sum_{e\subset R:h(e)=h}(1-a_e)^2,
 \qquad
 Z_{\lambda,L_1}=
 \min_{a\ {\rm 满足}\ (1)}\max_{u\in\mathcal U}
 \sum_h\left(\rho_h(a)-L_1\left[\frac n{m_h}+\frac{w_h}{\lambda}\right]\right)_+u_h .
$$
内层只是线性规划，外层凸。还可用内层约束的线性规划对偶得到等价形式
$$
 Z_{\lambda,L_1}=\min_{a\ {\rm 满足}\ (1),\,z\ge0}
 \left\{2A^2z+\frac{\sigma_0^2}{n}\sum_{h\in J}
 \left(\rho_h(a)-L_1\left[\frac n{m_h}+\frac{w_h}{\lambda}\right]
                 -\frac{z}{m_h}\right)_+\right\}.                  \tag{18}
$$
则对每组确定的 $\lambda,L_1$，取 $Z=Z_{\lambda,L_1}$，有
$$
 \boxed{\quad
 \frac{G}{M_B}\le C\left[
  1+\frac{T_\lambda}{M_0}+L_1+
    \min\left\{\frac{Z}{n},\sqrt{\frac{\lambda Z}{M_0}}\right\}
                    \right].\quad}                                \tag{19}
$$
尤其若 $T_\lambda=O(M_0)$、$L_1=O(1)$、$\lambda Z/M_0=O(\log j)$，逆向只付 $O(\sqrt{\log j})$。这是对符合这些条件的尺的结论。不能把最后一个条件自动代给任意尺。若要判定是否为常数界，既可容许 $Z=O(n)$，也可在 $Z$ 大得多时用较小的 $\lambda$ 满足 $\lambda Z=O(M_0)$。

**证明。** $E v\in\mathcal U$，因为平移各坐标可直接用 $Y_1$ 估计，剩余总能量可直接用零估计，二者分别约束不同的期望。同时 $E r_h\le E v_h$，$E\sum w_h r_h\le G$。若 $G<4T_\lambda$ 已足够，否则常数截权 $\lambda$ 满足 (11)。在 (12) 里直接取 (18) 的确定分配。记
$$
 e_h=\left(\rho_h(a)-L_1\left[\frac n{m_h}+\frac{w_h}{\lambda}\right]\right)_+ .
$$
因 $v^*\le v$、$v^*\le n\lambda r/G$，有
$$
 \begin{aligned}
 E\Phi_b(v^*)&\le \sum_h\rho_h(a)E v_h^*\\
 &\le (2A^2+1)L_1 n+\sum_h e_h E v_h^*\\
 &\le (2A^2+1)L_1 n+\min(1,n\lambda/G)\,Z .
 \end{aligned}
$$
式 (12) 给出 $D_*\le C(1+L_1)+C\min(Z/n,\lambda Z/(M_B D_*))$。若 $D_*>2C(1+L_1)$，第一项可移到左侧，对第二种选择解二次不等式，即得 (19)。平方根来自在替换前同时调节信号缩放和辅助噪声，不应直接从固定缩放时的线性熵余项取平方根。

还可把 $T_\lambda$ 只作为最后的决策检验。若目标是证明 $G/M_B\le C L_2$，$L_2\ge1$，只需找到满足
$$
 T_\lambda\le L_2M_0,\qquad L_1\le L_2,\qquad
 Z_{\lambda,L_1}\le L_2n+L_2^2M_0/\lambda
$$
的分配和门槛。最后两项代入 (19) 时按 $L_2 n$ 和 $L_2^2M_0/\lambda$ 哪一项较大作二选一即可。这是充分条件，未证明必要性。

**有限核对。** [复算脚本](trial-rev-check.py) 以固定种子生成 40 个小型图分配问题，含自环与不含自环各半，直接比较 (7) 的原优化值与对偶值，最大差 $4.17\times10^{-13}$，(8) 上下界均通过。另将 (18) 的内层线性规划与一维折点枚举比较，最大差 $1.11\times10^{-16}$。这里的图仅用于检测边的计数、对偶和积分系数。统计替换、凸优化一致性与任意尺渐近结论仍需数学证明。
