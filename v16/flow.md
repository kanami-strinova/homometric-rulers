# 逆向比较的一个连续插值判据

2026 年 12 月 17 日，v15 后新推导。这里把一般逆向比较化为控制一个条件方差。它不要求距离重数分层。下面给出可检验的充分条件及任何潜在反例必须违反的积分估计。**尚未证明所有最不利先验都满足该条件。** 所用的高斯热流、分部积分和条件方差分解本身是经典方法。

## 1. 先处理抽象实验

令 $X$ 为有限支撑先验，取值于 $\mathbb R^d$。给定任意有限维实欧氏目标 $U=U(X)$。实对称矩阵 $B(X)$ 满足
$$
       \|B(X)\|_{\rm op}\le1,\qquad
       B(x)=B_0+\mathcal A x,\qquad \|\mathcal A\|_{2\to F}\le1 .
$$
独立噪声下，给定 $X$ 观察
$$
      Y=\sqrt s X+g,\qquad Z_\ell\sim N(0,I+t B(X)),\quad
                       1\le\ell\le n,
$$
其中各列独立且与 $Y$ 条件独立，$0\le t\le1/4$，$s\ge0$。后验均值为 $f=E[U\mid Y,Z]$，相应 Bayes 平方损失为 $R(t,s)$。$y,z$ 下标的微分只对观测取。下文 $H_z f_j=\sum_{\ell=1}^n \nabla_{z_\ell}^2 f_j$ 表示对第 $j$ 个标量目标，把矩阵 Hessian 的同列块相加。写
$$
 \begin{aligned}
 A&=E\|\nabla_z f\|_F^2,\qquad
 D=E\|\nabla_z^2 f\|_F^2,\\
 C&=E\|\operatorname{Cov}(U,X\mid Y,Z)\|_F^2,\\
 J&=E\sum_j\operatorname{Var}(\langle B(X),H_z f_j\rangle_F\mid Y,Z).
 \end{aligned}
$$
$D$ 包括所有列对及所有目标的二阶偏导，$J$ 只取后验在这些特定方向上的方差，不能用全局迹无损替代。

**引理。** 有
$$
 R_s=-C,\qquad R_t=-A/t,\qquad
 A\le 2t\sqrt{n C D},\qquad
 D/2\le t A_t+2A+4t^2 J.                                          \tag{1}
$$
涉及除以 $t$ 的公式先在 $t>0$ 使用。特别对 $0<a\le1/8$，设 $s_1-s_0=N>0$，$s_0>0$，并记
$$
 U_0=R(0,s_0),\qquad
 \bar J=N^{-1}\int_{s_0}^{s_1}\int_0^{2a} J(t,s)\,dt\,ds.
$$
则
$$
 \boxed{\quad
 R(0,s_1)\le R(a,0)
       + 2a\sqrt{n/N}\big( \sqrt{12}\,U_0+\sqrt{32a U_0\bar J}\big).
 \quad}                                                          \tag{2}
$$
若在该矩形上有 $J(t,s)\le K D(t,s)$，且 $16a^2 K\le1/4$，则可以直接吸收，得到
$$
         R(0,s_1)\le R(a,0)+2\sqrt{24}\,a\sqrt{n/N}\,U_0 .          \tag{3}
$$

## 2. 证明微分恒等式

有限先验下所有计算可直接对高斯密度逐项微分。固定参数范围内协方差谱落在 $[3/4,5/4]$，后验均值的各阶导数是后验权重与多项式的有限和，故部分积分无无穷远边界项。以下所有平方范数按各标量目标相加。

令 $p=p(y,z)$ 为边缘密度。固定 $s$，将 $Z$ 送入 Ornstein–Uhlenbeck 半群，时间 $u$ 的作用是 $Z\mapsto e^{-u}Z+\sqrt{1-e^{-2u}}\,G$。这把协方差参数变为 $t e^{-2u}$。密度 $p,pf$ 都满足 $\partial_u q=\Delta_z q+\operatorname{div}_z(zq)$。取商可得
$$
          \partial_u f=\Delta_z f+z\cdot\nabla_z f+
                                      2\nabla_z\log p\cdot\nabla_z f.
$$
代入 $R=E\|U\|^2-\int p\|f\|^2$ 并分部积分，得 $\partial_u R=2A$。因 $dt/du=-2t$，有 $R_t=-A/t$。将完全相同的热流施于 $Y$，$s$ 变为 $s e^{-2u}$，且 $\nabla_y f=\sqrt s\,\operatorname{Cov}(U,X\mid Y,Z)$，从而 $R_s=-C$。

另一方面，固定当前 $f$ 来微分 $E\|U-f\|^2$，对 $f$ 本身的导数因条件正交性为零。高斯密度对$t$ 的导数为同列二阶空间导数与 $B(X)/2$ 的收缩。两次分部积分给
$$
 -R_t= E\sum_j \langle E[(U_j-f_j) B(X)\mid Y,Z],H_z f_j\rangle_F
        -E\sum_{j,\ell}(\nabla_{z_\ell} f_j)^\top B(X)\nabla_{z_\ell} f_j .
$$
第一项绝对值不超过 $\sqrt{n C D}$，因 $B$ 的线性部分是 Frobenius 收缩且 $\sum_j\|H_z f_j\|_F^2\le n\|\nabla_z^2 f\|_F^2$。第二项绝对值至多 $A$。用 $A/t=-R_t$ 和 $t\le1/4$ 得 (1) 第三个界。

## 3. 消去随机得分中直接出现的观测向量

对 $A=\int p\|\nabla_z f\|^2$ 再使用同一半群公式。写 $v_j=\nabla_z f_j$，则
$$
 -2t A_t=-2D+2A+
             4 E\sum_j v_j^\top(\nabla_z^2\log p)v_j .             \tag{4}
$$
具体地，微分 $p$ 给伴随作用 $\Delta_z-z\cdot\nabla_z$，微分 $\nabla_z f_j$ 给出 $\nabla_z\Delta_z f_j$、$v_j$、$z\cdot\nabla_z v_j$、$2\nabla_z^2\log p\,v_j$ 和 $2(\nabla_z v_j)\nabla_z\log p$。含一次 $z$ 的两项抵消，含 $\Delta_z v_j$ 的项分部积分，与对数密度梯度项合并后剩 $-2D$。

将 $Z$ 展平成向量，设 $M_X=I_n\otimes B(X)$、$\Sigma_X=I+t M_X$，条件得分 $b_X=-\Sigma_X^{-1} z$。按混合密度直接微分，
$$
             \nabla_z^2\log p=-E[\Sigma_X^{-1}\mid Y,Z]
                                   +\operatorname{Cov}(b_X\mid Y,Z).
$$
对任意向量场 $w$ 定义 $\mathcal D_X w=\operatorname{div}_z w+b_X^\top w$。给定 $X,Y$ 两次分部积分得到
$$
 E[(\mathcal D_X w)^2\mid X,Y]
 = E[w^\top\Sigma_X^{-1}w+
                     \operatorname{tr}((\nabla_z w)^2)\mid X,Y].
$$
确实先写成 $-E[w\cdot\nabla_z(\mathcal D_X w)]$，对含 $b_X$ 而未经微分的项再积分，二阶导数消去，$\nabla_z b_X=-\Sigma_X^{-1}$ 给第一项。取 $w=M_X v_j$，用 $\operatorname{tr}(L^2)\le\|L\|_F^2$，即得
$$
              \sum_j E(\mathcal D_X (M_Xv_j))^2\le 2A+D .
$$
由 $\Sigma_X b_X=-z$，
$$
       (b_X+z)^\top v_j=t\langle B(X),H_z f_j\rangle_F
                         -t\mathcal D_X(M_X v_j).
$$
在给定 $(Y,Z)$ 后取条件方差，得
$$
     E\sum_j v_j^\top\operatorname{Cov}(b_X\mid Y,Z)v_j
                                      \le2t^2(J+2A+D).
$$
代回 (4)，舍去负半定项，得到 $D\le t A_t+A+4t^2(J+2A+D)$。因 $t\le1/4$ 即得所称结论。以上保留了完整的同列 Hessian 收缩项，不能只用 $\|B(X)\|_{\rm op}\le1$ 直接把它删除。

## 4. 积分并比较两个端点

固定 $s$。由 $-R_t=A/t$，有 $\int_0^{2a}A(t,s)\,dt\le2a R(0,s)\le2a U_0$。在 $a\le b\le2a$ 间某一点，$A(b,s)\le2U_0$。将 (1) 最后一式从零积到 $b$，对 $t A_t$ 分部积分，得
$$
       \int_0^a D(t,s)\,dt
       \le12a U_0 +32a^2\int_0^{2a}J(t,s)\,dt.
$$
若 $J\le K D$ 且 $16a^2 K\le1/4$，则在积分前把 $4t^2 J$ 吸收到左边，得到 $\int_0^a D\,dt\le 24 a U_0$。

由 $-R_s=C$，$\int_{s_0}^{s_1} C(t,s)\,ds\le U_0$。在 $[0,a]\times[s_0,s_1]$ 上以 $ds\,dt/N$ 积分，单调性及 Cauchy 不等式给
$$
 \begin{aligned}
 R(0,s_1)-R(a,0)
   &\le N^{-1}\int_{s_0}^{s_1}\int_0^a A(t,s)/t\,dt\,ds\\
   &\le 2\sqrt{n/N}
      \sqrt{a U_0}\left( N^{-1}\int_{s_0}^{s_1}\int_0^a D\,dt\,ds\right)^{1/2}.
 \end{aligned}
$$
代入前面的估计，利用 $\sqrt{u+v}\le\sqrt u+\sqrt v$ 即得 (2)、(3)。
