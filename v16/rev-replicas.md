# 逆向连续插值的后验复制与交替乘积

2026 年 12 月 17 日，v15 后推导，用于 [连续插值](flow.md)。本稿给出有限阶带余项恒等式，识别消去相邻重复矩阵后仍然存在的非线性项。它没有给出任意先验的无对数比较。

## 1. 公式

给定 $X$ 观察 $Y=\sqrt s X+g$ 和 $n$ 列独立的 $Z_\ell\sim N(0,I_p+tB(X))$。沿用有限支撑先验、$0\le t\le1/16$、$B(X)$ 实对称且 $\|B(X)\|_{\rm op}\le1$。令 $\langle\cdot\rangle$ 为给定 $Y,Z$ 后的后验平均，尖括号内带不同整数下标的变量独立地从同一后验抽取。先写标量目标 $U$，向量目标最后逐项求和。记
$$
 f=\langle U\rangle,\quad M=\langle B\rangle,\quad
 D_i=B_i-M,\quad G=\langle (U-f)(B-M)\rangle,\quad
 K=\langle (U-f)(B-M)^{\otimes2}\rangle .
$$
这里 $D_i$ 是中心化矩阵，本页不使用原稿的标量二阶导数能量 $D$。写
$$
 T(K)=\left\langle (U_1-f)(U_2-f)\,
                      \operatorname{tr}(D_1D_2D_1D_2)\right\rangle
       =\sum_{i,j,k,l}K_{ij,kl}K_{jk,li}.
$$
第二式中的指标为矩阵坐标。取 $A=E\|\nabla_z f\|_F^2,\ R=E(U-f)^2$。则
$$
\begin{aligned}
 \frac{A}{n}
 &= t^2 E\operatorname{tr}G^2
  -3t^3 E\operatorname{tr}G^2 M\\
 &\quad+t^4 E\big[4\operatorname{tr}G^2M^2+
      2\operatorname{tr}GMGM-2\langle\operatorname{tr}D_1G D_1G\rangle
                  +T(K)\big]+\mathcal R_4,\qquad
 |\mathcal R_4|\le C p t^5 R .                               \tag{1}
\end{aligned}
$$
所有条件矩均在当前 $(t,s)$ 计算。因此这是不同阶条件矩的恒等式，没有把各阶分布固定在 $t=0$。$p$ 是协方差矩阵边长。$A/n$ 中 $t^4$ 项除 $T(K)$ 外均被 $14t^4E\operatorname{tr}G^2$ 控制，因 $\|M\|\le1,\|D_i\|\le2$。$E\operatorname{tr}G^2\le E\|\operatorname{Cov}(U,X\mid Y,Z)\|^2$ 只需 $\mathcal A$ 为 Frobenius 收缩。

## 2. 给定后验样本的密度

置 $R_i=(I+tB_i)^{-1}$，$S_i=I-R_i$，$\overline R=\langle R_i\rangle$。给定 $Y=y$ 及 $k$ 个后验样本 $X_1,\ldots,X_k$，$Z$ 的条件密度满足
$$
        p_k(z)\propto \frac{\prod_{i=1}^k p(z\mid X_i)}
                                      {p(z\mid y)^{k-1}} .
$$
因为实测数据的联合律是边缘密度乘各后验概率。其观测对数梯度为 $-P_k z$，按列作用，
$$
      P_k=\sum_{i=1}^k R_i-(k-1)\overline R .
$$
在 $p_k$ 下 $Z$ 偶对称。对数密度的负 Hessian 至少为 $I_n\otimes P_k$，因为 $\nabla^2\log p(z\mid y)$ 除去负的平均精度，还有正半定的条件得分协方差。因此
$$
    -\nabla^2\log p_k\succeq
          \left(\frac{k}{1+t}-\frac{k-1}{1-t}\right)I
           =\frac{1-(2k-1)t}{1-t^2} I .                          \tag{2}
$$
对 $k\le7,\,t\le1/16$ 有固定正下界。由 $\langle z,-\nabla\log p_k\rangle\ge c\|z\|_F^2$ 和分部积分，在该范围内有 $E_{p_k}\|Z\|_F^2\le c^{-1}np$。对矩阵 $L$（可依赖 $y$ 和这 $k$ 个样本）还能用强对数凹的 Poincaré 界得 $E_{p_k}\|L Z\|_F^2\le c^{-1} n\|L\|_F^2$。下方余项只需要前一条初等估计。

任取仅依赖 $y$ 及上述样本的矩阵 $L$，有
$$
 E\operatorname{tr}(LZZ^\top)=n E\operatorname{tr} L+
 E\operatorname{tr}\big[L(S_1+\dots+S_k-(k-1)S_{k+1})ZZ^\top\big].
                                                                    \tag{3}
$$
这是对 $p_k$ 作一次分部积分得 $E_{p_k}P_k ZZ^\top=nI$，再用第 $k+1$ 个后验样本表示 $\overline R$。在 (3) 中期望包含所有变量。若 $L$ 含依赖 $z$ 的后验均值，则必须先用额外样本表示均值，不能当作固定矩阵。

## 3. 相邻的同一编号会消掉

令 $W=(U_1-U_2)(U_3-U_4)$。按后验微分，$\nabla_z f=\langle (U_1-U_2)S_1\rangle Z$。于是
$$
             A=E W\operatorname{tr}(S_1 S_3 ZZ^\top).
$$
用 (3) 迭代三次，记 $L_j=S_1+\dots+S_j-(j-1)S_{j+1}$。得到
$$
 \frac An= E W\operatorname{tr}\{S_1 S_3(I+L_4+L_4 L_5)\}
          +n^{-1}E W \operatorname{tr}(S_1 S_3 L_4 L_5 L_6 ZZ^\top).
                                                                    \tag{4}
$$
末项有五个 $S$ 因子，每个算子范数至多 $t/(1-t)$。由 (2)、$E|W|\le 2R$ 得末项绝对值至多 $Cpt^5R$。前三项各个 $S_i$ 用 $t B_i-t^2 B_i^2+t^3 B_i^3+\cdots$ 展开，只保留总次数至多四，其余项同样由 $Cpt^5R$ 控制，矩阵迹用 $p$ 倍算子范数。此处不假设 $np$ 有上界。

对 $j=4,5$ 定义 $w_{j,a}=1$ 当 $a\le j$，$w_{j,j+1}=-(j-1)$。三次系数是
$$
 E W\sum_{a\in\{2,4,5\}} w_{4,a}\operatorname{tr}(B_1 B_3 B_a).
$$
因为 $a=1$ 和 $a=3$ 的项，按迹的循环性，恰好抵消 $S_1$ 或 $S_3$ 的二次项。四次系数为
$$
 E W\sum_{\substack{1\le a\le5,\;1\le b\le6\\
                          a\ne3,\; b\ne a,\; b\ne1}}
 w_{4,a} w_{5,b}\operatorname{tr}(B_1 B_3 B_a B_b).               \tag{5}
$$
记 $D'_j=\sum_a w_{j,a}B_a$，$D''_4=\sum_a w_{4,a} B_a^2$，未消去的原表达式是 $E W$ 乘下式的迹
$$
 B_1^3 B_3+B_1 B_3^3+B_1^2 B_3^2
 -(B_1^2 B_3+B_1 B_3^2)D'_4 -B_1 B_3 D''_4+B_1 B_3 D'_4 D'_5 .
$$
最后一项中 $b=a$ 的总和抵消 $D''_4$。对余项再去掉 $a=3$ 和 $b=1$，用迹循环性直接核对即得 (5)。例如固定 $a=3$ 时 $D'_5$ 内比 $D'_4$ 多出的副本按后验平均会与第 5 个编号合并，故应在期望里作此化简。

最后将 (5) 中每个 $B_i$ 写成 $M+D_i$，将 $W$ 分成四个带正负号的中心化目标乘积。独立性要求每个带中心化目标的编号至少出现一次 $D$，未带目标的编号不能恰有一个 $D$。迹旋转及转置识别同类项，系数如下。

| 剩下的乘积 | 系数 |
|---|---:|
| $\operatorname{tr}G^2 M^2$ | 4 |
| $\operatorname{tr}GMGM$ | 2 |
| $\langle(U_1-f)\operatorname{tr}(D_1 G D_1 M)\rangle$ | 0 |
| $\langle\operatorname{tr}D_1 G D_1 G\rangle$ | $-2$ |
| $T(K)$ | 1 |

三次系数中 $a=2,4$ 的两项各自在后验平均后为零，$a=5$ 留 $-3\operatorname{tr}G^2M$。二次系数为 $\operatorname{tr}G^2$。这证明 (1)。

## 4. 哪一项仍有问题

$T(K)$ 是二阶张量 $K$ 与重排后自己的内积，故 $|T(K)|\le\|K\|_F^2$。它一般不能在每个数据点由 $\|G\|^2$ 控制。甚至在标量目标线性时，可取三点支持 $X=(0,1),(\pm1,0)$，$U=X_2,\ B(X)=X_1$，后验给予两个对称点相等的正质量，第三点也有正质量。此时 $G=0$，而 $K=-P(X_2=1)P(X_2=0)\ne0$。该例针对矩的代数不等式，不说明经过观测积分的界必然失败。

另一个障碍是 (1) 的绝对余项仍含 $p$。固定阶的复制展开没有把它变成维数无关的余项。由 (2) 也不能在固定 $t>0$ 时把副本数无条件送至无穷。因此本页仅确认相邻重复消去与四阶结构，并未解决完整逆向比较。
