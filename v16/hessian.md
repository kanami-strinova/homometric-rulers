# 同列二阶导数的精细界与较弱的插值条件

沿用[连续插值](flow.md)的记号。这里改进直接的 $nD$。设 $Z_1,\ldots,Z_n$ 给定真值后是独立的同协方差高斯，协方差谱在 $[3/4,5/4]$ 内。$f$ 可以是这组样本与其他独立侧观测的光滑函数，且有可积的直到二阶的导数平方。

## 1. 不随观测维数增加的收缩

有
$$
            E\sum_j\|H_z f_j\|_F^2\le 4(nA+D).                  \tag{6}
$$
先固定真值和侧观测，白化所有列。对标准实高斯直接有精确恒等式（写一个标量输出即可）
$$
 E\|H_z f\|_F^2=(n-1)A+D
       -\tfrac12\sum_{a,b=1}^n E\|L_{ab} f\|^2
       -\tfrac12\sum_{i,j,a,b}
          E|\partial_{ia}\partial_{jb} f-\partial_{ib}\partial_{ja} f|^2 ,
                                                                    \tag{7}
$$
其中 $i,j$ 是行，$a,b$ 是列，$L_{ab}=\sum_i (z_{ia}\partial_{ib}-z_{ib}\partial_{ia})$。不用假设 $f$ 在旋转下不变。

写 $d_{ia}=\partial_{ia}$，标准高斯伴随为 $d_{ia}^*=z_{ia}-\partial_{ia}$，令 $E_{ab}=\sum_i d_{ia}^*d_{ib}$。利用 $[d_{ia},d_{jb}^*]=\delta_{ij}\delta_{ab}$，
$$
 \sum_{a,b}\langle f,E_{ab}E_{ab} f\rangle
       = A+ E\|H_z f\|_F^2,\qquad
 \sum_{a,b}\langle f,E_{ab}E_{ba} f\rangle
       = nA+\sum_{i,j,a,b}\langle d_{ia}d_{jb}f,d_{ib}d_{ja}f\rangle.
$$
第二式减第一式，左边为 $\tfrac12\sum\| (E_{ab}-E_{ba})f\|_2^2$，其中 $E_{ab}-E_{ba}=L_{ab}$。右边用极化即得 (7)。多项式情形逐式成立，一般情形用 Hermite 截断，或对有限先验后验均值直接分部积分。乘坐标后的梯度收敛由 $z=d+d^*$ 和交换关系保证。

对白化变量，$H_z$ 到原变量的合同变换代价（平方后）至多 $(4/3)^2$。原 $A,D$ 到白化变量代价至多 $5/4,(5/4)^2$。恢复条件平均即得 (6)。

## 2. 插值损失

由 (6) 和[前稿](flow.md)第 2 节最后的公式得
$$
                A/t\le 4\sqrt{C(nA+D)} .                           \tag{8}
$$
设 $0<a\le1/8$。在前稿的 $t,s$ 积分范围上定义
$$
 \mathcal E=\frac1N\int_{s_0}^{s_1}\int_0^{2a}
                     (J-K(nA+D))_+\,dt\,ds.
$$
其中 $K\ge0$，$16a^2 K\le1/4$，$N=s_1-s_0$。则
$$
 R(0,s_1)\le R(a,0)+
 4 a\sqrt{n/N}
       \left(\sqrt{28}\,U_0+
              8\sqrt{\frac{a}{n}U_0\mathcal E}\right).            \tag{9}
$$
证明是将前稿 (1) 末式写成
$$
          D/4\le t A_t+(2+n/4) A+4t^2 (J-K(nA+D))_+ .
$$
固定 $s$ 取 $a\le b\le2a$，使 $A(b,s)\le2U_0$。积分到 $b$ 得
$$
       \int_0^a D\,dt\le (24+2n)a U_0
                          +64a^2\int_0^{2a}(J-K(nA+D))_+dt .
$$
另有 $\int_0^a n A\,dt\le na U_0$。代入 (8)，用 $\int C\,ds\le U_0$ 和 $24+3n\le28n$ 即得 (9)。

举例，若联合后验的协方差算子在所有相关 $t,s$ 及几乎所有数据上满足 $\|\operatorname{Cov}(X\mid Y,Z)\|\le K_0$，则由 (6) 可以取 $K=4K_0$ 使 $\mathcal E=0$。这里 $K_0$ 只须有固定上界，无需为 $O(1/n)$。更一般地只需在取期望前，以非负权 $\sum_j\|H_z f_j\|_F^2$ 积分掉协方差算子的大值。此时右端多余项允许为 $O(n U_0)$，缩小固定的 $a$ 仍可吸收。不能对所有先验宣称上述假设，见第 4 节。

## 3. 如何拼入同差模型

在[余数分组](rev-eta.md)中，每个组分别取参数 $X$，目标 $U=E(X)$，以
$$
              B(X)=c H^{-3/2} W^{1/2} D(X) W^{1/2}
$$
为归一化矩阵。由该稿 (2)、(5)、(7) 和 $H^2r\le2$，可固定足够小的绝对常数 $c$，使 $\mathcal A$ 是 Frobenius 收缩且 $\|B(X)\|\le1$。令 $s_1=n/\sigma^2,\ s_0=s_1/2$，$\sigma>0$ 固定。对每组取观测精度 $s_1$ 时逼近该组最坏风险 $G_J$ 的有限先验。因参数集关于原点星形，乘 $1/\sqrt2$ 后再把精度 $s_1$ 的估计输出放大 $\sqrt2$，得到 $U_0=R(0,s_0)\le2G_J$。

若有固定 $K,C_0$ 使对所有足够小的 $a>0$，可以如此选择各组先验且 $\sum_J\mathcal E_J\le C_0 n\sum_J G_J$，则把 (9) 对组求和，Cauchy 后可取固定足够小的 $a$，使全部附加代价合计不超过 $\tfrac12\sum_J G_J$。余下项 $\sum_J R(a,0)$ 在同一乘积先验上由 $C a^{-2} H^3\mathcal M_B$ 控制。具体为取 $\theta=acH^{-3/2}$，真实模型给出其他组后，可由 $I+a B(X)$ 的实验加已知噪声得到该组所需样本，见该稿第 2、5 节。于是 $\mathcal G_\sigma\le\sum_J G_J\lesssim H^3\mathcal M_B$。只需一组固定的小 $a$ 使 (9) 的附加代价满足上面条件，并不需要沿 $a$ 取极限。

这给出不设维数与样本数关系的逆向充分判据。它没有证明任意近最不利先验都满足要求，亦未推导正向比较。

## 4. 逐点强界的二点反例

以下例子由另一路复核给出。取标量 $X=\pm\sqrt p$ 等概率，$B(X)=XI_p/\sqrt p$，$U=X/\sqrt p$。$B$ 的 Frobenius 映射范数为一。则
$$
 f=\tanh\!\left(\sqrt{sp}\,y+
       \frac{t\|z\|^2}{2(1-t^2)}-\frac{np}2\operatorname{arctanh} t\right).
$$
先固定 $p,n,s>0$ 令 $t\downarrow0$。置 $V=\operatorname{sech}^2(\sqrt{sp}\,Y)$，此时 $Y$ 的分布与 $t$ 无关。由直接微分及支配收敛，
$$
 t^{-2} A,\ t^{-2}D \to np E V^2,\qquad
 t^{-2} J\to n^2p^2 E V^3 .
$$
再固定 $n,s$ 让 $p\to\infty$，则 $E V^3/E V^2\to3/4$。因为变量 $z=\sqrt{sp}\,Y$ 的密度正比于 $\exp(-z^2/(2sp))\cosh z$，比值的极限是 $\int\operatorname{sech}^5 z\,dz/\int\operatorname{sech}^3 z\,dz=3/4$。因而 $J/(n A+D)$ 可无界。这个例子针对逐点微分条件，不能推翻积分条件或同差尺的极小极大比较。这里变得很大的比值伴随着 $E V^2$ 指数趋零。
