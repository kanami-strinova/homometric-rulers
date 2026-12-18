# 同差尺的原始高斯观测不能互相精确模拟

2026 年 12 月 18 日。v17 之后的研究稿。这是一项针对任意非平凡同差尺的障碍定理，独立于分块、频带、选频引理和已有相图上界。它回答了能否先完整变换数据再调用任意估计器。对于只估计完整矩阵、只比较平方误差的原问题，常数倍猜想仍待解决。

## 1. 主张

$A,B\subset\{0,\ldots,D\}$ 均含两个端点，大小为 $p$，所有距离的重数逐一相同。记 $T_S=(t_{|i-j|})_{i,j\in S}$。设 $B\ne A,D-A$，不要求每种距离都有代表。$\mathcal O$ 是正定实对称 Toeplitz 参数中的任意非空开集，主对角可变。任意正半径完整算子球都包含这样的开集。$P_{A,T}$ 表示 $n$ 个独立 $N(0,T_A)$ 样本的联合律，$n$ 为任意固定正整数。

给定任何固定实对称矩阵 $C$ 和 $c>0$，有以下结论。

1. 从 $P_{A,T}$ 出发，不存在与 $T$ 无关的随机化半正定矩阵统计量 $W$，使得在整个 $\mathcal O$ 上 $\mathbb E_T W=C+cT_B$。甚至在某个有限参数子集上，其最坏算子范数偏差的下确界也严格为正。
2. 任意有限二阶矩的随机化输出 $Y$ 都不可能在整个 $\mathcal O$ 上有协方差 $C+cT_B$。这里允许非高斯输出和随真值改变的未知均值。
3. 若 $C+cT_B$ 在 $\mathcal O$ 上正定，记 $Q_T=N(0,C+cT_B)$。存在有限集 $\mathcal F\subset\mathcal O$ 使
$$
 \inf_{\text{Markov 核 }K}\ \max_{T\in\mathcal F}
       \|P_{A,T}K-Q_T\|_{\rm TV}>0.                                      \tag{1}
$$
这里总变差取事件概率之差的上确界。还存在以 $\mathcal F$ 为支撑的先验和二分类任务，$A$ 的 $n$ 份样本不能改善最优常数猜测，$Q_T$ 的一份样本却可以严格改善。
4. 两个方向都成立。特别取 $C=(1-c)I,\ 0<c\le1$，任意非平凡同差尺的有限样本高斯实验在精确随机化意义下互不支配。若两尺相同或互为反射，坐标置换可精确得到另一尺的一份样本，随后缩放加独立噪声即可得到上述衰减版本。

没有声称 (1) 右边存在与 $n,p,c,\mathcal O$ 无关的正常数。二分类任务依赖比较方向和样本量，标签由有限支撑点的奇偶次序决定。原问题的目标是整个矩阵本身。

## 2. 一个只有三条非零滞后的分离方向

记 $e_S(h)=\mathbf 1_{h\in S}+\mathbf 1_{D-h\in S}$，$0<h<D$，中点算两次。一定有某个 $h$ 满足 $e_A(h)<e_B(h)$。否则由总和相同，所有位置均相等。令 $P_S(z)=\sum_{s\in S}z^s$ 和 $P_S^*(z)=z^DP_S(1/z)$。此时两尺的 $P_S+P_S^*$ 相同，同差又给出 $P_SP_S^*$ 相同。于是 $(P_A-P_B)(P_A-P_B^*)=0$，与非平凡性矛盾。

令 $E_h$ 表示距离为 $h$ 的对称指示矩阵，$v$ 是两端点坐标上均为 $1/\sqrt2$、其余为零的单位向量。置
$$
 s_S=\|(E_h)_{SS}v\|^2
     =\begin{cases}e_S(h)/2,&2h\ne D,\\ e_S(h),&2h=D.\end{cases}
$$
故 $0\le s_A<s_B\le2$ 且差至少 $1/2$。令 $\kappa=(s_A+s_B)/2,\ \varepsilon=1/128$，取
$$
 H=I-(1-\kappa\varepsilon^2)E_D+\varepsilon E_h.
$$
则 $\|H\|_{\rm op}<3$，并且
$$
 \lambda_{\min}(H_A)\ge\varepsilon^2/16,\qquad
 \lambda_{\min}(H_B)\le-\varepsilon^2/16.                            \tag{2}
$$

为证 (2)，在 $v$ 与其正交补上写出压缩矩阵的块形式
$$
 H_S=\begin{pmatrix}\kappa\varepsilon^2&\varepsilon z^\top\\
                 \varepsilon z&R\end{pmatrix},\quad
 z=(E_h)_{SS}v,\qquad
 R_0=(I-E_D)_{SS}|_{v^\perp}.
$$
$R_0\succeq I$，$R_0z=z$，因为 $z$ 仅在内点有值。$E_h$ 每行至多两个一。对 $|\tau|\le\varepsilon^2/16$，
$\|R-\tau I-R_0\|\le2\varepsilon+3\varepsilon^2<1/50$，故 $R-\tau I$ 正定且
$|z^\top(R-\tau I)^{-1}z-s_S|\le 2/49$。Schur 补除以 $\varepsilon^2$ 后为
$\kappa-\tau/\varepsilon^2-z^\top(R-\tau I)^{-1}z$。对 $A$ 取 $\tau=\varepsilon^2/16$ 得正，对 $B$ 取 $\tau=-\varepsilon^2/16$ 得负，证毕。反向只须另取一个 $e_B(h)<e_A(h)$ 的距离。

## 3. 非负统计量的有限差分约束

取任意 $T_*\in\mathcal O$。取 $H_B$ 的单位负特征向量 $v$，记 $\delta=-v^\top H_Bv>0$，
$A_0=v^\top(C+c(T_*)_B)v$。只需考虑 $A_0>0$，否则在中心或足够短的正向线段上非负性已经矛盾。

令 $\lambda_i$ 为 $(T_*)_A^{-1/2}H_A(T_*)_A^{-1/2}$ 的特征值，取任意 $b\ge\max\lambda_i>0$。令 $0\le x<1$，
$$
 t(x)=\frac{x}{b(1-x)},\qquad T(x)=T_*+t(x)H,\qquad
 D(x)=\prod_{i=1}^p(1+t(x)\lambda_i)^{n/2}.
$$
只用足够小的 $x$ 作真实参数。在中心白化再正交对角化，令 $R_i$ 是第 $i$ 个坐标的 $n$ 次样本平方和。若 $P_x=P_{A,T(x)}$，则
$$
 D(x)\frac{dP_x}{dP_0}
 =\exp\left\{\frac12\sum_i
           \frac{(\lambda_i/b)x}{1-(1-\lambda_i/b)x}\,R_i\right\}.  \tag{3}
$$
对每份数据，(3) 在 $0$ 的幂级数系数全非负。故对任意正整数 $k$ 和 $ku<1$，只要各点合法，测度
$$
 \sum_{j=0}^k a_j P_{ju}\ \ge0,\qquad
 a_j=(-1)^{k-j}\binom kj D(ju)                                     \tag{4}
$$
非负。因为单项式的 $k$ 阶前向差分在非负轴上非负。任何参数无关的随机化核都保留这个不等式。

与此相对，期望目标乘行列式因子为 $f(x)=D(x)(A_0-c\delta\,t(x))$。写 $D(x)=\sum_{j\ge0}d_jx^j$。由
$$
 \log D(x)=\frac n2\sum_{m\ge1}\frac{x^m}{m}
     \sum_i\left[1-(1-\lambda_i/b)^m\right]
$$
得 $d_j\ge0,d_0=1$。对数求导给
$$
 k d_k\le (np/2)\sum_{j<k}d_j,\qquad
 [x^k]f(x)=A_0 d_k-\frac{c\delta}b\sum_{j<k}d_j<0
 \quad\text{只要}\quad k>\frac{np A_0 b}{2c\delta}.                 \tag{5}
$$
式 (5) 对全部阶数 $m\ge k$ 同时给出负系数。故对每个满足 $0<ku<1$ 且各点合法的步长，$k$ 阶前向差分均为负。低阶项消失，$k$ 阶贡献为 $k!u^k[x^k]f$，其余项非正，绝对收敛允许逐项作有限差分。缩小 $u$ 可让全部 $T(ju)$ 落在任意给定的中心邻域内。记
$$
 \gamma=-\sum_{j=0}^k a_j v^\top(C+cT(ju)_B)v>0,\qquad
 W_0=\sum_j|a_j|.
$$
(4) 表明任何半正定统计量在这 $k+1$ 个点上至少有一处算子范数偏差 $\ge\gamma/W_0$，否则用 $v^\top Wv$ 积分会得到负数。若期望不全有限，同样不能实现所需等式。对协方差要求，使用两批独立输入产生 $Y,Y'$，令 $W=(Y-Y')(Y-Y')^\top/2$，在上述论证中把 $n$ 换成 $2n$ 即可。

## 4. 随机化间隙与真实二分类见证

令 $Q_j=N(0,C+cT(ju)_B)$。由 (5)，符号测度 $\sum a_j Q_j$ 对非负函数 $(v^\top y)^2$ 的积分为 $-\gamma$。有限项截断后存在有限 $L>0$，使 $f_L(y)=\min((v^\top y)^2,L)/L$ 的积分至多 $-\gamma/(2L)$。另一方面 (4) 对所有 $P_{ju} K$ 的同一加权和给非负积分。由于 $0\le f_L\le1$，得到
$$
 \max_j\|P_{ju}K-Q_j\|_{\rm TV}\ge\frac{\gamma}{2LW_0}.
$$
取先验质量 $|a_j|/W_0$，目标是猜测 $a_j$ 的正负。对 $A$，正类的未归一化混合测度支配负类，故始终猜正类已最优。对 $Q$，在 $f_L(y)$ 所给概率下改猜负类，正确率比始终猜正类至少提高 $\gamma/(2LW_0)$。也可以用最优确定性检验。取 $c=1,C=0$，这就是同一有限先验、同一组真值下对两把原尺的比较，较优的一侧甚至仅用一份数据。另一方向用不同的见证先验。

**可计算的下界。** 由 $W_0\le 2^k(1-ku)^{-np/2}$ 及式 (5)，
$$
 \gamma/W_0\ge k!(u/2)^k(1-ku)^{np/2}
       \left(c\delta/b-npA_0/(2k)\right)>0 .
$$
取 $L=3A_0^2 W_0/(2\gamma)$。由于每个目标高斯在方向 $v$ 上的方差至多 $A_0$，由四阶矩和 $(z-L)_+\le z^2/(4L)$，截断代价至多 $\gamma/2$。故总变差间隙和正确率改进均至少为 $\gamma^2/(3A_0^2W_0^2)$。这些数可以非常小。

## 5. 结论边界与查新

* 已有[另一份独立推导](review-channel.md)给出局部精确不可能性。该稿使用二阶谱扰动和幂级数延拓。本文的三滞后定量分离、有限差分和二分类结论为进一步推导。数值脚本只检验有限矩阵和代数，不替代证明。
* 这排除了所有先以固定正比例精确传递协方差、再调用另一尺程序的通用随机化方法。允许直接比较特定平方损失、对先验或估计器单独构造规则、容忍随样本量变化的误差，仍有可能。固定主对角的参数模型并不满足开集条件。
* [Blackwell 的实验比较](https://doi.org/10.1214/aoms/1177729032)已有随机化与决策次序的理论。[Baksalary 与 Molińska](https://www.sciencedirect.com/science/article/abs/pii/0378375884900272)已研究两方差分量的非负二次无偏估计，[Jacob 与 Thiéry](https://arxiv.org/abs/1309.6473)研究非负无偏构造的限制。这里的具体主张是同差尺端点代数所迫使的双向障碍，以及适用于所有随机化的有限参数见证。只做了初步定向检查，尚未排除更一般的已有定理包含它。
