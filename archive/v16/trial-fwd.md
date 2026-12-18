# 正向比较在任意后验子空间上的判据

2026 年 12 月 17 日，限时推导。此处仅讨论原模型 $a=0,r=1$。允许正向矩阵球中的低负载空间随先导样本改变，不限于逐滞后或逐条目保留。通过留出验证，在固定小概率失败时只按较小样本风险付费。再做样本数递推，无需假设协方差极小极大风险对样本数稳定。下文给出充分条件与发散所需条件，未解决所有尺的无对数界。

## 1. 定义

记 $A$ 为完整尺，$m_h$ 为它的非负距离重数。沿用 [逆向限时稿](trial-rev.md) 的 $x,w,c_h,T(x)$，此处 $D_A(x)=\sum_h V_h x_h$ 是 $T(x)$ 在 $A$ 上的主子矩阵。原球为 $\|T(x)\|\le1,\ I+T(x)\succ0$。记 $M(t)$ 为 $t$ 个独立中心正态样本、协方差 $I+D_A(x)$ 下估计 $x$ 的极小极大加权平方风险，$G(t)$ 为 $x+\sigma g/\sqrt t$ 下相同风险，$\sigma$ 是足够大的固定常数。固定 $d\le K n^L$，以下 $t\in[\sqrt n,n]$，可在全部步骤使用 $d\le K t^{2L}$。

令 $b=b(K,L)>0$ 足够小。记 $H$ 为满足 $\sum_{j\in A}1/m_{|i-j|}>bt$ 的点，$P$ 为向其余点的投影。令 $Z(x)=D_A(x)_{HH}$。由各滞后矩阵每列至多两个条目，$\|\sum_h PV_h^2 P\|\le 2bt$。在 $H$ 上的实对称矩阵空间中考虑任意维数至多 $d$ 的线性子空间 $V$，要求其任一 Frobenius 正交归一基满足
$$
                        \left\|\sum_i B_i^2\right\|\le bt .       \tag{1}
$$
此条件与基的选择无关。

设 $k=\lfloor t/8\rfloor$，取任意使贝叶斯风险至少 $3 M(t)/4$ 的有限先验，以 $k$ 个真实样本 $Y$ 确定 $\hat Z=E[Z(x)\mid Y]$。有限先验逼近可用有界决策球与支配测度下的极小极大对偶。更具体地，对有界决策球值函数在 $L^\infty$ 弱星拓扑下的紧集上，每一点风险是仿射连续泛函的上确界，故下半连续，有限交性和有限先验极小极大即给结论。允许任意可测 $V=V(Y)$ 满足 (1)。置
$$
 Q_t=\inf_{\pi,V}\inf\{u\ge0:
     \Pr_\pi(\operatorname{dist}_F^2(Z(x)-\hat Z,V)>tu)\le\epsilon\}.
$$
这里 $\epsilon$ 是下文指定的固定小常数。记 $\Gamma_Y$ 为 $Z(x)$ 在 Frobenius 欧氏空间中的后验协方差算子，则
$$
 Q_t\le\frac{1}{\epsilon t}
 \inf_\pi E_Y\min_{V\ {\rm 满足}\ (1)}
               \operatorname{Tr}[(I-\Pi_V)\Gamma_Y].             \tag{2}
$$
有限维各 Grassmann 流形上的约束集紧，取可数稠密子集与任意精度的可测近极小，再用 Markov 即可。

令 $t_j=\lfloor n/8^j\rfloor$，$J$ 为第一个 $t_J<\sqrt n$ 的指标。可取绝对常数 $\epsilon>0$ 使
$$
 \boxed{\quad M(n)\le C\left[
     G(n)\left(1+\sum_{j<J}8^{-4j} Q_{t_j}\right)+d/n\right].\quad}     \tag{3}
$$
实际上指数 $4$ 可换成任意更大的固定值，相应减小 $\epsilon$。

## 2. 先导成功时的估计

固定先导及任选可行 $u,V$。好事件只依赖 $(x,Y)$，不要求规则能检测。把另 $k$ 个真实样本限于 $H$，另 $2k$ 个样本保留全尺。对这两组分别做 $Y'\mapsto\sqrt\alpha Y'+\sqrt{1-\alpha}\,g'$，每个样本补充独立标准高斯列，取 $\alpha=1/(2\sqrt{1+u})$。高块样本的已知基点和未知增量可取
$$
             C_1=I+\alpha\hat Z,\qquad Z_1=\alpha(Z(x)-\hat Z).
$$
因为 $\|\hat Z\|\le1$ 且 $\|Z(x)\|\le1$，所以 $\|Z_1\|\le1$。好事件上 $\operatorname{dist}_F^2(Z_1,V)\le t/4$。因此 [局部正向稿](fwd-info-cubic.md) 第 2 节对任意正交归一族的结论允许使用理想矩阵平移
$$
                   \alpha Z(x)+\sigma_1 g_H/\sqrt t ,
$$
其中加回了已知中心，$\sigma_1$ 与 $u$ 无关。具体的替换顺序如下。

先在理想平移和独立的全尺缩放样本上，用同稿第 4 节的联合反演。设计为
$$
     z\longmapsto (P D_A(z)G_0,\sqrt k\, Z(z))
$$
其中 $G_0$ 是 $|A|\times k$ 标准圆对称复高斯，理想矩阵平移补噪至 $\sigma_1/\sqrt k$。每个无序点对保留至少一个方向，期望 Gram 至少 $kI/2$，由低行负载和[矩形设计](fwd-rectangular.md)以至少半数概率得到 $kI/4$ 下界。代入联合反演的真值现在是 $\alpha x$，缩放后的两个试验采用相同 $\alpha$，故左逆常数无须乘 $1/\alpha$。原球星形，故可直接使用 $G(t)$ 的近最优规则估计 $\alpha x$，再将输出除以 $\alpha$，投影到加权半径 $\sqrt d$ 的球内。此时风险至多 $C(1+u)G(t)$。

再固定全尺独立样本，以前述高块样本对有界规则作替换，逐好真值付固定倍风险和 $Cd(4dt)^{-4}$。为免可测性问题，先导输出 $(\hat Z,\Pi_V)$ 可以按 Frobenius 范数用本约束集中的有限网舍入，误差分别小于 $1$ 和 $1/(4\sqrt d)$，好事件上距离增加至多 $2$，替换的固定常数仍足够。固定每个舍入输出后只需对先验有限支持上的好真值应用替换，独立样本截面可用有限矩形简单函数在好真值混合分布下逼近。记候选为 $f$，则
$$
                 E[{\bf1}_{\rm 好}\|f-x\|_w^2]
                  \le C(1+u)G(t)+Cd/t.                          \tag{4}
$$

## 3. 留出验证和递推

以独立的 $k$ 个样本构造风险至多 $2M(k)$ 的备选 $f_0$。再取独立 $k$ 个验证样本，二阶矩均值记作 $\widehat\Sigma$。置 $\tilde x_h=\langle V_h,\widehat\Sigma-I\rangle_F$。给定真值和候选，$\tilde x$ 无偏且协方差至多 $8I/k$，因为任一单位向量的线性组合对应单位 Frobenius 范数的高斯二次型，真实协方差算子范数至多二。选取离 $\tilde x$ 加权距离较小的候选。条件于真值和候选，用 $a,b'$ 表示两个候选到 $x$ 的加权距离，$a\le b'$。若 $b'^2>2a^2$，则平方距离比较噪声的方差至多 $32d(a+b')^2/k$，由 Chebyshev，误选概率至多 $Cd/(kb'^2)$。所以条件风险至多 $2a^2+Cd/k$，其中相近情形自动成立。

在好事件以 $f$、坏事件以 $f_0$ 控制最优候选，后者与好事件给定真值独立。总计只用 $6k$ 个样本，故
$$
       \tfrac34 M(t)\le C(1+u)G(t)+Cd/t+4\epsilon M(k).
$$
使 $16\epsilon/3\le8^{-5}$。由星形缩放 $G(t_j)\le(n/t_j)G(n)\le2\cdot8^jG(n)$。末端 $M(t_J)\le d$ 且 $8^J>n/(\sqrt n+1)$，故末项 $8^{-5J}d\le Cd/n$。递推即得 (3)。

## 4. 可读出的限制

第一，令 $\gamma_i$ 为 $\Gamma_Y$ 的特征值。所有满足 $\gamma_i\ge1/(bt)$ 的特征向量的张成空间自动符合 (1)，因为其总维数至多 $d$ 且
$$
          \sum_i\gamma_i B_i^2
          =E[(Z-\hat Z)^2\mid Y]=E[Z^2\mid Y]-\hat Z^2\preceq I.
$$
故 (2) 的被积最小值至多 $\sum_{\gamma_i<1/(bt)}\gamma_i$。这条界允许不同滞后之间的后验相关性。

第二，记 $\ell_h=m_h(H)$，取 $V$ 为所有 $\ell_h\ge 2|H|/(bt)$ 的非零局部距离矩阵的张成。每个矩阵按局部有向重数归一，同行最多 $|H|$ 个条目，故 (1) 成立。若 $H$ 空直接取零维。由 $|H|\le2d/(bt)$，低于该门槛且 $\ell_h\le t$ 的距离只贡献 $8t$，这是因为 $\sum_h(\delta_h-\hat\delta_h)^2\le4$。因此
$$
 Q_t\le C\left[1+\frac1t\inf_\pi
      \sum_{t<\ell_h<4d/(b^2t^2)}
        \frac{\ell_h}{m_h} E\,\operatorname{Var}(x_h\mid Y)\right].     \tag{5}
$$
由验证样本所用的无偏式同样可得 $E\,\operatorname{Var}(x_h\mid Y)\le8/k$。在 $d=j^8,\ n=\lceil j^{5/2}\rceil,\ |A|\le j^7$ 下，(5) 的首层仅需控制 $j^{5/2}<\ell_h\le Cj^3$ 的中间局部重数。更精确地，对第 $q$ 层 $t=t_q$，只要
$$
     \sum_{t<\ell_h<4d/(b^2t^2)}\ell_h/m_h
                       \le C t^2\,8^{3q}                           \tag{6}
$$
便可使该层在 (3) 中的费用至多 $C8^{-q}$。这里 $H$ 也随 $t$ 改变。(6) 为确定性充分条件，不满足时仍可使用后验判据 (2)。由第一列界，所有层均有 $Q_t\le C(1+d/t^3)$，所以任意从 $q_0$ 起的尾和至多 $C(8^{-4q_0}+(d/n^3)8^{-q_0})$。提高 (3) 的固定指数还可以进一步压短所需的样本层数。

## 5. 后验判据可由半正定规划在常数内计算

限制 $V$ 到局部滞后子空间 $\mathcal U=\operatorname{span}\{Z(e_h)\}$ 内，故维数上界自动满足。这里作限制是为了得到充分条件，未声称所有子空间的最优者一定在 $\mathcal U$ 中。写 $C_h=Z(e_h)/\|Z(e_h)\|_F$，省略零列，在这组基下将 $\Gamma_Y$ 写成矩阵 $\Gamma$。对自伴算子 $P_1$ 定义
$$
       \mathcal R(P_1)=\sum_{h,l}(P_1)_{hl} C_h C_l .
$$
这是保正线性映射，因为 $\mathcal R(zz^\top)=(\sum_h z_h C_h)^2$。若 $P_1$ 是子空间投影，$\mathcal R(P_1)$ 正是 (1) 左侧范数内的矩阵。考虑
$$
 \Psi_s(\Gamma)=\min\{\operatorname{Tr}((I-P_1)\Gamma):
        0\preceq P_1\preceq I,\ \mathcal R(P_1)\preceq sI\}.
$$
令 $\phi_s$ 为同一最小值但要求 $P_1$ 为投影。则
$$
                     \Psi_s\le\phi_s\le 2\Psi_{s/2}.                \tag{7}
$$
事实上取 $P_1$ 在 $[1/2,1]$ 的谱投影 $P_2$，则 $P_2\preceq2P_1$ 且 $I-P_2\preceq2(I-P_1)$。故对 (2) 可直接用 $2\Psi_{bt/2}$。由严格可行性与有限维对偶，对 $s>0$ 有
$$
 \Psi_s(\Gamma)=\sup_{Y_0\succeq0}
   \{\operatorname{Tr}\Gamma-\operatorname{Tr}(\Gamma-\mathcal R^*Y_0)_+
                                     -s\operatorname{Tr}Y_0\}.    \tag{8}
$$
严格可行点可取充分小的正标量乘单位阵。对偶式只需对 $0\preceq P_1\preceq I$ 极大化 $\operatorname{Tr}P_1(\Gamma-\mathcal R^*Y_0)$。在 $\mathcal U$ 维数为零时各项取零。


## 6. 只用尺的已知条目计算

可进一步删去所有先验量。把 $\ell_h\ge 4|H|/(bt)$ 的非零局部滞后先全部取入，花费至多 $bt/4$，$\ell_h\le t$ 的未取入部分按 $8t$ 付费。余下中段记作 $\mathcal J_t$。定义每行负载和信息保留比例
$$
        L_{ih}=\frac{\#\{j\in H:|j-i|=h\}}{\ell_h},
        \qquad \rho_h=\ell_h/m_h\qquad(h\in\mathcal J_t).
$$
一个确定性线性规划为
$$
 \begin{aligned}
   D_t=\min\quad & z+\frac8k\sum_{h\in\mathcal J_t} q_h\\
   \text{满足}\quad&
     z,q_h\ge0,\quad 0\le a_h\le1,\quad
           \sum_{h\in\mathcal J_t}L_{ih} a_h\le bt/4\quad(i\in H),\\
     &q_h+z/c_h\ge \rho_h(1-a_h)\qquad(h\in\mathcal J_t).
 \end{aligned}                                                     \tag{9}
$$
则 $Q_t\le(8+2D_t/t)/\epsilon$。确实，取 $a_h\ge1/2$ 的全部中段基。对每个局部矩阵 $C_h$，$C_h^2$ 非负且第 $i$ 行和至多 $L_{ih}$，因为固定非零距离在每行至多两次且归一化平方分母是 $2\ell_h$，自环则直接成立。故中段花费至多 $bt/2$。置 $\bar v_h=E\operatorname{Var}(x_h\mid Y)$。第一列平方和及无偏二阶矩估计分别给 $\sum_h\bar v_h/c_h\le1$ 和 $\bar v_h\le 8/k$。未选中段基的平均残差至多
$$
       2\sum_h \bar v_h\rho_h(1-a_h)
             \le2z+(16/k)\sum_h q_h .
$$
这也解释了 (9) 同时取两项的理由。它允许保留所有行上较分散的中段距离，并且可按 $\ell_h$ 截去较低的一端。

由线性规划对偶，
$$
 D_t=\max_{\substack{\lambda_i\ge0,\ 0\le v_h\le8/k\\
                     \sum_h v_h/c_h\le1}}
     \left\{\sum_{h\in\mathcal J_t}
             \min(\rho_h v_h,\sum_i\lambda_iL_{ih})
                         - (bt/4)\sum_i\lambda_i\right\}.           \tag{10}
$$
具体地，$\lambda,v$ 分别对应行约束与末项约束，再在 $a_h\in[0,1]$ 上最小化即可。由此可检验导致 (9) 大的权值必须集中在哪些行和距离，不必枚举先验。

例如若 $D_t>Rt$，把 (10) 一个最优解中 $\ell_h\le Rt/4$ 的项去掉，第一列预算表明总共至多损失 $Rt/2$。于是
$$
  \max_{i\in H}
         \sum_{h\in\mathcal J_t:\ell_h>Rt/4} L_{ih}>bt/4.
$$
因此至少一行必须在该中段拥有 $>bRt^2/16$ 个相邻点，特别有 $|H|>bRt^2/16$。同时 $\rho_h\le1$ 和 $v_h\le8/k$ 要求至少 $Rtk/16$ 个不同的该类距离。两类条件须在同一层出现。由 (3) 若 $M(n)/(G(n)+d/n)$ 沿某序列无界，必能选出 $q<J$ 使 $D_{t_q}/(t_q8^{3q})$ 无界，否则求和即得矛盾。另一方面这些条件只刻画本方法受阻所需的形状，不能由其倒推出反例。

## 7. 必须有多行同时满足条件

用 (3) 本身选 $q$ 使 $Q_t/8^{3q}$ 无界，$t=t_q$。设 $R=\epsilon Q_t/8$，沿该子列取 $R>10$。对原高行集合 $H$ 任选至多 $\lfloor Rt/8\rfloor$ 个点 $U$，在 $H'=H\setminus U$ 上重算 (9)，得 $D'_t$。无需改动低行设计，只将 $H'$ 上的可行矩阵基向 $H$ 零延拓。该操作不增加 (1) 的左侧。由于 $\|Z-\hat Z\|\le2$，与 $U$ 相接的全部有向条目平方和至多 $8|U|$。故
$$
                \epsilon Q_t \le 8+8|U|/t+2D'_t/t.
$$
于是对任何该类删除均有 $D'_t>Rt$。用 (10) 的结论依次选择一条满足条件的行加入 $U$，共有至少 $\lfloor Rt/8\rfloor$ 条不同行，每条在选择时有 $>bRt^2/16$ 个邻点，所有相应距离在原 $H$ 中均满足
$$
       Rt/4<\ell_h<4|H|/(bt)+Rt/4.
$$
最后一项来自删去一点对一个非零距离至多消去两个无向点对。故同一层必须出现 $\Omega(Rt)$ 条过载行和 $\Omega(Rt^2)$ 个不同的中段距离。由 $|H|\le2d/(bt)$ 及上述邻点数，右端上界仍是 $O(d/t^2)$。在指定参数上，若 $q$ 有界，所需中段区间可写成 $cRj^{5/2}<\ell_h<C j^3$。本结论对 $q$ 不限于有界，变动时按原 $t$ 式使用。

[验证脚本](trial-fwd-check.py) 对 180 组随机点集及其子集独立求解 (9)、(10)，并核对舍入后的谱负载和最坏预算损失。最大绝对对偶差约 $5.42\times10^{-14}$。测试不要求完整尺，检验的是局部规划的代数式，不验证渐近结论。
