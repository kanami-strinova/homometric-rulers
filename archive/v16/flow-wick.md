# 正向插值的补偿微分恒等式

2026 年 12 月 17 日。以下把 [高斯主项](flow-forward.md) 中平移精度的导数，直接与 [协方差热流](flow.md) 的导数联系。关键是可观测的两个修正项，分别消去混合一阶算子及纯二阶算子中依赖未知真值的系数。得到的积分判据尚未在所有先验上验证。本文不宣称完整无对数比较。

## 1. 模型及导数

令 $A_1,\ldots,A_d$ 为实对称的 Frobenius 正交归一族，$B(X)=\sum_i X_i A_i$。已知实对称正定基点 $C_0$。给定有限先验的 $X$，观察相互独立的平移 $Y=aX+g$ 与 $n$ 列 $Z_\ell\sim N(0,\Sigma)$，其中 $a=\sqrt s>0$，$g$ 为标准高斯，$\Sigma=C_0+t B(X)\succ0$。目标 $U=U(X)$ 先取实标量，$f=E[U\mid Y,Z]$，$R=E(f-U)^2$。向量目标逐分量相加。写
$$
 h_i=\partial_{y_i}f,\quad
 w_i=h_i/a=\operatorname{Cov}(U,X_i\mid Y,Z),\quad
 P_{jk}=\partial_{y_j}\partial_{y_k}f/a^2,\quad
 H_z=\sum_{\ell=1}^n\nabla_{z_\ell}^2 .
$$
$P_{jk}$ 等于后验下的三阶中心矩 $E[(U-f)(X_j-E[X_j\mid Y,Z])(X_k-E[X_k\mid Y,Z])\mid Y,Z]$，故 $w_i,P_{jk}$ 均能连续延拓至 $s=0$。

## 2. 恒等式及推导

记 $C=E\sum_i w_i^2=-R_s$，则有精确等式
$$
\begin{aligned}
 nt C={}&
 E\sum_i w_i\operatorname{tr}(A_i\Sigma (H_z f)\Sigma)\\
 &-2t E\sum_{i,j,\ell}
       (\nabla_{z_\ell}w_j)^\top\Sigma A_i A_j\nabla_{z_\ell} w_i\\
 &+t^2 E\sum_{i,j,k} P_{jk}
                     \operatorname{tr}(A_k A_i A_j H_z w_i).
\end{aligned}                                                       \tag{1}
$$
矩阵可不交换，尤其要保留第二、三行的次序。

证明在一列 $z=z_\ell$ 上记 $d_z=\nabla_z$、$c=z-C_0d_z$、$b_j=y_j-\partial_{y_j}$。这里 $z,y_j$ 表示乘法，算子按从右向左顺序作用。下式只用已知量和给定先验
$$
 \mathcal O w=
  \sum_i c^\top A_i c\,w_i
 -\frac{2t}{a}\sum_{i,j} c^\top A_iA_j d_z\, b_j w_i
 +\frac{t^2}{a^2}\sum_{i,j,k} d_z^\top A_k A_i A_j d_z\, b_jb_k w_i .
$$
因此 $E[(f-U)\mathcal O w]=0$。现在固定 $X$，置 $\gamma=z-\Sigma d_z$、$\xi_j=y_j-aX_j-\partial_{y_j}$。在当前条件高斯内积下 $\gamma$ 各分量的伴随组成 $\Sigma d_z$，$\xi_j$ 的伴随是 $\partial_{y_j}$。有
$$
 c=\gamma+tB d_z,\qquad b_j=\xi_j+aX_j,\qquad
 [d_{z,i},\gamma_j]=\delta_{ij}.
$$
将这些式子代入 $\mathcal O$。首项中让 $d_z$ 穿过 $\gamma$ 时产生 $t\operatorname{tr}(A_iB)=tX_i$。两个混合项来自 $c^\top A_i c$，共为 $2t\gamma^\top A_i B d_z$，与第二项中取 $aX_j$ 的相应部分相消。纯 $d_z$ 二次项中的 $B A_i B$ 按 $1-2+1=0$ 相消。带单个 $\xi$ 的同类项利用标量二次型转置不变也相消。得到
$$
 \mathcal O w=
   t\sum_i X_i w_i+
   \sum_i \gamma^\top A_i\gamma\,w_i
  -\frac{2t}{a}\sum_{ij}\gamma^\top A_i A_j d_z\,\xi_j w_i
  +\frac{t^2}{a^2}\sum_{ijk}
                     d_z^\top A_k A_i A_j d_z\,\xi_j\xi_k w_i .
$$
与 $f-U$ 配对，首项给 $-t C$。其余三项将全部 $\gamma,\xi_j$ 移到 $f-U$ 上。注意 $\partial_{y_j}\nabla_z f=a\nabla_z w_j$，$\partial_{y_j}\partial_{y_k} f=a^2 P_{jk}$。对各列相加得 (1)。固定有限先验及非退化参数时，导数对观测至多多项式增长，故积分合法。用 $w_i,P_{jk}$ 的后验矩表达式即可在紧 $s$ 区间包括零作支配收敛。

## 3. 三项的无维数收缩

设 $\|\Sigma\|\le B_0$，记
$$
 E_0=E\|\Sigma(H_z f)\Sigma\|_F^2,\quad
 M=E\sum_{i,\ell}\|\nabla_{z_\ell}w_i\|^2,\quad
 D_y^*=E\|P\|_F^2,\quad L=E\sum_i\|H_z w_i\|_F^2 .
$$
则
$$
                nt C\le \sqrt{C E_0}+2 B_0 t M
                                     + t^2\sqrt{D_y^* L}.        \tag{2}
$$
第一项由正交投影。第二项只需对一列写 $v_i=\nabla_z w_i$，$T_{ab,c}=\sum_i (A_i)_{ab}(v_i)_c$，$S$ 同样定义但用 $\Sigma v_i$。于是
$$
 \sum_{ij}v_j^\top\Sigma A_i A_j v_i
   =\sum_{a,b,c} S_{bc,a}T_{ab,c},\qquad
 \|T\|^2=\sum_i\|v_i\|^2,\quad\|S\|\le B_0\|T\|.
$$
右边只是三指标置换。若误写成 $A_j A_i$，将出现一般不受控的 $\|\sum_i A_i v_i\|^2$。第三项写成
$$
 \sum_{a,b,c,d}
  \left[\sum_{j,k}P_{jk}(A_k)_{ab}(A_j)_{cd}\right]
  \left[\sum_i(A_i)_{bc}(H_z w_i)_{da}\right] .
$$
两个四阶数组的平方范数分别为 $\|P\|_F^2$、$\sum_i\|H_z w_i\|_F^2$。因此也只需一次 Cauchy。上述计算允许 $A_i$ 张成真子空间。

对首项可直接用 [同列二阶导数](hessian.md) 式 (7)。条件于 $X,Y$，写 $Z_\ell=\Sigma^{1/2}\widetilde Z_\ell$，设
$$
 A_\Sigma=E\sum_\ell(\nabla_{z_\ell} f)^\top\Sigma\nabla_{z_\ell} f,
 \quad
 D_\Sigma=E\sum_{\ell,m}\|\Sigma^{1/2}(\nabla_{z_\ell}\nabla_{z_m}^\top f)
                                          \Sigma^{1/2}\|_F^2 .
$$
则 $E_0\le B_0^2((n-1)A_\Sigma+D_\Sigma)$。只有此处的两个量采用真实协方差加权。式 (2) 的 $M,L$ 仍为原坐标的量。

## 4. 一个正向充分判据

在同差模型令 $C_0=(T_0+rI/2)_{AA}$、$B(X)=D_A(X)$，$A_i$ 取完整尺归一滞后基。取 $t\in[b,2b]$，$b=1/8$。完整协方差 $T_0+rI/2+tE(X)$ 在合法参数集中，且
$$
            \tfrac12 C_0\preceq\Sigma\preceq\tfrac32 C_0,
                   \qquad \|\Sigma\|\le3 .
$$
原始样本乘 $\sqrt t$ 再加已知协方差 $(1-t)(T_0)_{AA}+rI/2$ 的独立高斯就得到该实验。对原模型的任意有限先验，取目标 $U=E(X)$，有
$$
 R(t,0)\le t^{-2}\mathcal M_A(n).
$$
这是把原最优规则使用在合法缩放模型上，减去缩放后的已知中心并除以 $t$。若先验逼近原来的最坏 Bayes 风险 $B_A$，则 $B_A\le R(t,0)$，因为可从原始数据生成该缩放实验。以 $S=\delta n$ 及 $\langle F\rangle=b^{-1}\int_b^{2b}\int_0^S F(t,s)\,ds\,dt$ 记积分。由 $R_s=-C$，
$$
 B_A\le R(0,S)+\langle C\rangle .
$$
$R(0,S)$ 表示只用平移时的 Bayes 风险。协方差热流以 $C_0$ 为不变协方差，$-tR_t=A_{C_0}$，故 $\langle A_\Sigma\rangle\le C_b S\mathcal M_A(n)$。由 (2) 及 Young 不等式，
$$
 B_A\le R(0,S)+C_b\left[
       \delta\mathcal M_A(n)
       +\frac{\langle D_\Sigma\rangle}{n^2}
       +\frac{\langle M\rangle}{n}
       +\frac{\sqrt{\langle D_y^*\rangle\langle L\rangle}}{n}
                         \right].                                \tag{3}
$$
若逼近最坏风险的有限先验可以使方括号后三项之和为 $O(\delta)\mathcal M_A(n)$，且常数对足够小的固定 $\delta$ 一致，则取足够小的固定 $\delta$ 即得 $\mathcal M_A(n)\lesssim\mathcal G_{\delta^{-1/2}}(n)$。也可以直接按 (1) 留住第二项的符号，取其负部代替 $M$。这只是判据。尚未证明所需积分界。若只使用普通矩形的逐点算子估计，往往会多出 $\|\sum_i A_i^2\|$，第 3 节的指标置换避免了这项代价。

## 5. 非交换算例

取 $d=2$ 个坐标，矩阵阶数二，$n=1$，$C_0=I$，$A_1=e_1e_1^\top$，$A_2=(e_1e_2^\top+e_2e_1^\top)/\sqrt2$。两矩阵不交换。令 $a=0.86,\ t=0.23$，三个先验点分别为 $(0.43,0.22),(-0.45,0.30),(0.31,-0.38)$，先验概率 $(0.25,0.45,0.30)$，标量目标 $(0.84,-0.59,-0.21)$。对每个条件四维实高斯按坐标用 14 阶及 22 阶 Gauss–Hermite 积分。用后验权重和协方差得分直接求 $w_i,\partial_z w_i,H_z w_i,P_{jk}$，没有借用 (1) 反解导数。22 阶的 (1) 左侧为 $0.007156867\ldots$，右侧三项约为 $0.007215337,-0.000111698,+0.000053228$。14 阶及 22 阶的两侧绝对残差分别小于 $1.5\cdot10^{-13}$ 和 $8\cdot10^{-15}$。此例用于检查符号和乘法次序，不能验证积分判据。
