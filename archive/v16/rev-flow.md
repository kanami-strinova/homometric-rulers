# 连续插值的仿射辅助观测与一个局限

2026 年 12 月 17 日，v15 后独立核算。本文核对 [连续插值](flow.md) 的前四节，再计算一个自然的后验岭回归变体。结论是这个变体也会有很尖的条件方差峰。它没有否定区间积分估计，更没有给出同差尺风险比的反例。

## 1. 原公式的核查

给定有限支撑先验 $X$ 和目标 $U(X)$，保留原稿对 $Y=\sqrt s X+g$、条件独立列 $Z_\ell$ 的定义。记 $\Sigma_X=I+t(I_n\otimes B(X))$，$M_X=I_n\otimes B(X)$，$b_X=-\Sigma_X^{-1}z$。对标量目标写 $H_z f=\sum_\ell\nabla^2_{z_\ell}f$，向量目标逐项求和。$t\in[0,1/4]$。下述记号与 [原稿](flow.md) 一致。

取 $z$ 的 Ornstein–Uhlenbeck 时间为 $u$，有 $dt/du=-2t$。对 $p,pf$ 分别作用 $\Delta+\operatorname{div}(z\,\cdot)$，商法则给 $f_u=\Delta f+(z+2\nabla\log p)\cdot\nabla f$。两次分部积分给 $R_u=2A$、$A_u=-2D+2A+4E(\nabla f)^\top(\nabla^2\log p)\nabla f$。因此 $R_t=-A/t$，$t A_t$ 在原稿的 $D$ 上界里取正号。$y$ 的相同计算给 $R_s=-C$。高斯协方差微分从 $\partial_t p_X=\tfrac12 M_X:\nabla^2 p_X$ 得出，微分平方损失时，关于 $f$ 的导数因后验正交消失，梯度平方项在 $-R_t$ 中取负号。条件于 $X,Y$ 的散度恒等式中，导数项为 $\operatorname{tr}((\nabla w)^2)$，它可由 $\|\nabla w\|_F^2$ 控制。再用 $(b_X+z)^\top\nabla f=t\langle B(X),H_z f\rangle-t\mathcal D_X(M_X\nabla f)$，得到原稿式 (1)。

固定 $s$ 时，原稿选 $b\in[a,2a]$ 满足 $A(b,s)\le2U_0$。会有 $\int_0^b tA_t=b A(b,s)-\int_0^b A$，所以 $\int_0^a D\le12aU_0+32a^2\int_0^{2a}J$。这里只需对 $b$ 证明一个一致界，不要求可测地选择 $b(s)$。吸收 $J\le K D$ 时相同估计给 $24aU_0$。再用 $R(t,s_0)\le U_0$ 以及 $-R_s=C$ 做二重积分，原稿式 (2)、(3) 成立。以上核对未将任何待证的逐点或积分假设当作已知。

## 2. 岭回归变体及其曲率项

另取噪声独立的辅助平移 $\xi=X+\sqrt\lambda\,g'$，$\lambda>0$。只允许规则对 $\xi$ 仿射，系数可以任意依赖 $(y,z)$。令 $\psi=(1,\xi^\top)^\top$，$P$ 表示给定 $(y,z)$ 后到 $\psi$ 的线性张成空间的正交投影，取 $f=PU$。设 $m=E[X\mid y,z]$，$V=\operatorname{Cov}(X\mid y,z)$。若 $U=L X$，有
$$
 f=L\{m+V(V+\lambda I)^{-1}(\xi-m)\},\qquad
 R_\lambda=E\operatorname{tr}\{L\lambda V(V+\lambda I)^{-1}L^\top\}.
$$
因此 $R_\lambda$ 正是条件均方误差加系数平方惩罚的最小值的平均。它上界再给一份精度 $1/\lambda$ 的平移后的最优风险。

将 $A,D$ 定义中的 $f$ 换成上述仿射规则，范数也对 $\xi$ 平均。置
$$
 C_\lambda=\frac1s E\|\nabla_y f\|_F^2,\qquad
 J_\lambda=E\sum_j\|(I-P)\langle B(X),H_z f_j\rangle\|^2.
$$
第一个定义取 $s>0$。同样有
$$
 R_{\lambda,s}=-C_\lambda,\quad R_{\lambda,t}=-A/t,\quad
 A/t\le4\sqrt{C_\lambda(nA+D)},\quad
 D/2\le t A_t+2A+4t^2 J_\lambda .                       \tag{1}
$$
这里 $C_\lambda$ 记的是对 $s$ 的导数大小。不能直接把原稿中的 $C$ 替换成截断后验协方差的平方范数。

为验证 (1)，用 $G=p(y,z)E[\psi\psi^\top\mid y,z]$ 对仿射系数作内积。$\lambda>0$ 保证 $G$ 正定。标量输出 $f=\psi^\top\theta$ 满足 $G\theta=p E[\psi U\mid y,z]$。固定 $y$，两边的 $G$ 和 $G\theta$ 各自满足同一前向半群方程。记 $T_i=G^{-1}\partial_{z_i}G$，有
$$
 \partial_u\theta=\Delta_z\theta+z\cdot\nabla_z\theta+
                           2\sum_i T_i\partial_{z_i}\theta .
$$
对 $y$ 同理，因此前两条导数式仍成立。微分 $A=\int\sum_i v_i^\top G v_i$，$v_i=\partial_{z_i}\theta$，直接分部积分给
$$
 -2t A_t=-2D+2A+4\int\sum_{i,k}v_i^\top G(\partial_{z_i}T_k)v_k.
$$
由于 $G(\partial_iT_k)=\partial_{ik}G-(\partial_iG)G^{-1}(\partial_k G)$，最后的积分正好等于
$$
 -E(\nabla_z f)^\top\Sigma_X^{-1}\nabla_z f
       + E\|(I-P)(b_X^\top\nabla_z f)\|^2 .                     \tag{2}
$$
确切地，$\partial_{ik}G$ 给出 $b_{X,i}b_{X,k}-(\Sigma_X^{-1})_{ik}$ 乘特征矩阵，第二项给出 $P(b_X^\top\nabla_z f)$ 的平方范数。注意 $P$ 对 $\xi$ 的仿射函数投影，并非固定 $\xi$ 后再取后验。由于 $z^\top\nabla_z f$ 对 $\xi$ 仿射，且 $I-P$ 为收缩，(2) 可照搬原稿的条件散度估计，得到最后一条。

微分关于 $y_i$ 的正规方程得到 $\partial_{y_i} f=\sqrt s\,P[(U-f)X_i]$。由 $H_z f$ 每个分量均对 $\xi$ 仿射，
$$
 E (U-f)\langle B(X),H_z f\rangle
  =s^{-1/2} E\langle \nabla_y f,\mathcal A^*H_z f\rangle .
$$
常数矩阵项因投影正交消失。最后用 [同列 Hermite 界](hessian.md) 式 (6)，以 $\xi$ 为额外条件观测，即得 (1) 第三条。有限先验下各系数有显式的 $(V+\lambda I)^{-1}$ 公式，各阶导数按固定参数至多多项式增长，所以以上积分可直接逐项作。

## 3. 仿射投影之后仍然能出现任意大的逐点比值

固定 $\lambda=1$，$n,s>0$，令 $p$ 为正整数，$S=\pm1$ 等概率，取标量 $X=\sqrt p\, S$，$U=X/\sqrt p$，$B(X)=S I_p$。仍有 $\|\mathcal A\|_{2\to F}=1$。记
$$
 q=\sqrt{sp}\,y+\frac{t\|z\|^2}{2(1-t^2)}-\frac{np}2\operatorname{arctanh}t,\quad
 m=\tanh q,\qquad v=1-m^2,\qquad T=\xi-\sqrt p\,m .
$$
此节 $m=E[S\mid y,z]$。直接代入第 2 节得
$$
 f=m+\frac{\sqrt p\,v}{1+pv}T,\qquad
 f_q=a+cT,\quad
 a=\frac v{1+pv},\qquad
 c=-\frac{2m\sqrt p\,v}{(1+pv)^2}.
$$
给定 $(y,z)$，$E[f_q^2\mid y,z]=a^2+c^2(1+pv)$。对残差 $R_1=(I-P)S,\ R_2=(I-P)(ST)$，利用 $T=\sqrt p(S-m)+g'$、$\operatorname{Var}(T\mid y,z)=1+pv$，算出条件二阶矩
$$
 ER_1^2=\frac v{1+pv},\qquad
 ER_1R_2=-\frac{2\sqrt p\,m v}{1+pv},\qquad
 ER_2^2=v+\frac{4m^2 pv}{1+pv}.
$$
交叉项 $2ac E R_1R_2$ 非负，故
$$
 E[|(I-P)(S f_q)|^2\mid y,z]\ \ge\
                        \frac{16m^4 p^2 v^3}{(1+pv)^5}.            \tag{3}
$$
先固定 $p$ 令 $t\downarrow0$。一阶导数有 $t^{-1}\nabla_z f\to z f_q$，二阶有 $t^{-1}\nabla_z^2 f\to I_{np} f_q$。右端各量在 $t=0$ 取值。高斯矩和支配收敛给
$$
 \lim_{t\downarrow0} A/t^2=\lim_{t\downarrow0}D/t^2=np E f_q^2,\qquad
 \lim_{t\downarrow0}J_\lambda/t^2=n^2p^2 E|(I-P)(S f_q)|^2 .
$$
在零点，$q$ 的边缘密度正比于 $\cosh q\exp[-q^2/(2sp)]$。下文对分子分母省略同一归一化因子。在 $q\ge0$ 且 $pv\in[1,2]$ 的区间，长度有正的固定下界，$q=\tfrac12\log p+O(1)$，$\cosh q\asymp\sqrt p$。式 (3) 在此下界为 $c_0/p$，故分子积分至少为 $c_1/\sqrt p$。分母由
$$
                   a^2+c^2(1+pv)\le \frac5p\min(1,(pv)^2)
$$
给出至多 $C/\sqrt p$。确实，对 $q\ge0$ 用 $\cosh q\le e^q,\ v\le4e^{-2q}$，在 $q=(\log p)/2$ 分开积分，负半轴对称。再用投影收缩给分子不超过分母，于是
$$
            \lim_{t\downarrow0}\frac{J_\lambda}{nA+D}
                 \ \asymp\ \frac{n}{n+1}\,p .                     \tag{4}
$$
因此用仿射辅助观测和相应的精确曲率残差，也不能靠统一的逐点常数 $J_\lambda\le K(nA+D)$ 完成证明。分母风险随 $p$ 很小，式 (4) 没有排除对 $s,t$ 积分后仍可控制尖峰，也没有排除其他高阶辅助规则。
