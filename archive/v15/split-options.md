# 低样本的分组拼接与尚缺的跨块估计

2026 年 12 月 17 日。以下核对 $d=j^8,n=j^3,p\le j^7,a=0,r=1$ 的方案，以 [v14](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 和 [形状截断稿](shape.md) 的引理为前提。**没有得到全部尺的双向比较。** 可以处理逆向的两个主块，即使把滞后分开后，各自的算子范数没有常数上界。另给正向一个统一的中心构造，能保证残差 Frobenius 平方为 $O(n)$。仅这点还不能调用带算子范数假设的截断定理。

## 1. 逆向局部引理

令 $I=\{h:m_h>n\}$，$J=I^c$，先考虑一个主子矩阵。写其真实位移
$$
 D=A(x_I)+B(x_J),\quad \|D\|\le1,\quad \|B(x_J)\|_F^2\le 2n.
$$
后一个条件来自完整 Toeplitz 位移第一列平方和至多一。$A,B$ 是实对称 Frobenius 收缩，**不要求两个分量各自算子范数小**。假设
$$
 b_A=\|\sum_{h\in I}A_h^2\|\le c_0 n,\qquad \log^2(4d)\le c_0 n.
$$
给定任意固定 $\sigma$ 和 $n$ 列协方差 $I+\theta D$ 的有界规则 $f$，只用平移 $Y=x+\sigma g/\sqrt n$，可构造规则 $Q_f$，对所有固定目标 $v$ 满足
$$
 \mathbb E\|Q_f-v\|^2\le C\mathbb E_D\|f-v\|^2+CR_0^2/n.       \tag{1}
$$
这里 $R_0$ 为 $f,v$ 的共同范数上界，$c_0,\theta>0$ 取充分小。若有奇数列，另加一列并由规则忽略。以下记 $N=\lceil n/2\rceil$ 为整矩阵行列式核指数。

### 1.1 实际规则

取独立标准实高斯 $g'$，计算
$$
 P=A(Y_I+i\sigma g'_I/\sqrt n),\qquad
 R=B(Y_J+i\sigma g'_J/\sqrt n).
$$
将 $P$ 按 Frobenius 距离投到复对称算子半径二的球，记为 $C$。令 $F(M)$ 是 $f$ 在形式协方差 $I+\theta M$ 下的均值，全矩阵延拓方法见下节。对 $Z\mapsto F(C+Z)$ 在零点施加 [形状截断](shape.md) 的宽度筛选，$w=\lfloor\delta n\rfloor$，$0<\delta<1/4$ 固定。所得有限多项式记为 $Q_C(Z)$。实际取
$$
 \Re Q_C(P+R-C)
$$
并投影到包含规则与目标的球，最后按实平移条件平均。坏事件不可在计算时由真值检测，故使用投影来控制它的损失。

设 $Z_I=A(\sigma(g_I+ig'_I)/\sqrt n)$。由于 $\sigma$ 固定，取 $c_0$ 小，在好事件 $\mathcal U=\{\|Z_I\|\le1\}$ 外的概率至多 $1/n$。可由 v14 主稿 (5) 用 $j'=\lceil\log(4dn)\rceil$ 阶矩直接得到，因 $n=j^3$ 且 $b_A/n$ 可任意小。在 $\mathcal U$ 中，记 $M'=D+Z_I$，则
$$
 \|M'\|\le2,\quad \|P-C\|_F\le\|P-M'\|_F=\|B(x_J)\|_F,\quad
 X=M'-C,\quad \|X\|\le4,\quad \|X\|_F^2\le8n.
$$
于是宽度截断的中心虽然依赖 $P$，其所需的真增量 $X$ 同时满足两项界。$J$ 噪声仍与该选择独立。直接用原实协方差的 $L^2$ 界控制复点 $M'$ 的导数会漏掉维数因子，须给一个积分版导数估计。

### 1.2 全矩阵延拓和复点导数

在零点，取全矩阵核 $K(W,V)=\det(I-V^*W)^{-N}$ 的标准特征向量 $\Phi(W)$。具体地，可在标准复高斯矩阵 $G$（$N$ 列）和 Fock 直和中用
$$
 \Phi(W)(G)=\bigoplus_{q\ge0}(WG)^{\otimes q}/\sqrt{q!}.
$$
其限制到对称阵与高斯似然比具有相同 Gram 核。直接将 $f$ 等距嵌入后取全矩阵延拓，**不能自动保证**在其他真基点仍有同一个全矩阵延拓的 $L^2$ 控制。为避免这个问题，用以下显式实现。

令 $2N$ 列实标准高斯样本的第 $a$ 对合并为 $y_a=(u_a+iv_a)/\sqrt2$。对任意小的全矩阵 $W$ 取
$$
 l_W(y)=\det(I+W)^{-N}
 \exp\sum_a y_a^*\{I-(I+W)^{-1}\}y_a .
$$
$W$ 为实对称时就是原实样本的似然比。此式定义 $F(M)=\mathbb E_0 f\,l_{\theta M}$。在任意实对称真基点 $D$，以 $V=I+\theta D$ 白化，仍为同一公式，其中 $W=\theta V^{-1/2}(M-D)V^{-1/2}$。由复高斯积分，$\mathbb E_0 l_W\overline{l_H}=\det(I-H^*W)^{-N}$。所以确实能在每个真基点用同一整矩阵延拓，并以 $D_*^2=\mathbb E_D\|f-v\|^2$ 为控制量。取 $\theta$ 足够小，$\|M-C\|<40$ 内全纯且常数保持。

对 $T$ 为全矩阵变量，$q\ge0$，令 $F_q(M')$ 是 $F-v$ 在 $M'$ 的 $q$ 次系数。记 $G_q^F(N)$ 为 [核谱稿](schur-kernel.md) 式 (2) 的整矩阵系数算子。下面证明
$$
 \mathbb E_{\mathcal U}|\langle F_q(M'),u\rangle|^2
 \le C D_*^2 (C\theta)^{2q}\langle u,G_q^F(N)u\rangle.          \tag{2a}
$$
更重要的是相应的**向量范数版**
$$
 \mathbb E_{\mathcal U}\|\Pi_\xi F_q(M')\|^2
 \le C D_*^2(C\theta)^{2q}(N)_\xi/q!,\qquad \xi\vdash q.        \tag{2b}
$$
$\mathbb E_{\mathcal U}$ 指未归一化限制。不能从逐个方向的 (2a) 求迹得到 (2b)，需直接控制以整个系数空间为输出的算子范数。

写 $W=Z+T'$，$Z=\theta V^{-1/2}Z_IV^{-1/2}$，$T'=\theta V^{-1/2}TV^{-1/2}$。将 $G$ 投影到 $z\mapsto V^{-1/2}A(z)V^{-1/2}G/2$ 设计范数至多 $2\sqrt N$ 的闭凸集，记投影为 $G_0$，余量为 $R_G$。由 v14 主稿 (4)，该集概率至少一半。对每个固定 $G$，用三个线性映射的 Gram 不等式和 Schur 乘积，核偏序上有
$$
 e^{\langle (Z_w+T'_2)G,(Z_z+T'_1)G\rangle}
 \preceq
 e^{C N\theta^2 w^*z}
 e^{3\langle Z_wR_G,Z_zR_G\rangle}
 e^{3\langle T'_2G,T'_1G\rangle}.                              \tag{3}
$$
这里 $z,w$ 为 $I$ 组复噪声，方差 $2\sigma^2/n$，$Z_z=\theta V^{-1/2}A(z)V^{-1/2}$。第一核在该高斯空间上范数至多一，第二核在 $\mathcal U$ 的对角上界为 $e^{12\theta^2\|R_G\|_F^2}$。故两核乘积的积分算子范数至多该数，见 [似然核](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) §2。

将 (3) 两边对 $G$ 积分，再在 $T'_1,T'_2$ 同时取 $q$ 次系数，保留正定核偏序。对任何复噪声空间上的张量值测试函数 $u(z)$，右端的二次型至多
$$
 \frac{3^q}{q!}\int_{\mathcal U}
 \mathbb E_G e^{12\theta^2\|R_G\|_F^2}
 \left\|\mathcal B_G^{\otimes q}\mathcal V^{\otimes q}u(z)\right\|^2\,d\nu(z),
$$
其中 $\mathcal V T=\theta V^{-1/2}TV^{-1/2}$，$\mathcal B_G T=TG$。Cauchy–Schwarz 后第一因子有绝对上界，因高斯距离尾界。第二因子用任意 $q$ 次全纯齐次多项式 $P$ 的
$$
 (\mathbb E\|P(G)\|^4)^{1/2}\le 2^q\mathbb E\|P(G)\|^2,
$$
标量由乘积系数对称化及 $\sqrt{(2q)!}/q!\le2^q$，向量由三角不等式。余下的 $G$ 平均恰为 $q! G_q^F(N)$ 的二次型。$\mathcal V$ 为左右乘，保留各块且范数至多 $2\theta$。故在任意 $\xi$ 块上，整个导数映射乘其伴随的算子范数至多 $C(C\theta)^{2q}(N)_\xi/q!$，即得 (2b)。$q=0$ 也包含在内，$\ell(\xi)>N$ 时右端为零。

### 1.3 代回形状逼近

在 [形状截断稿](shape.md) §2–4 的每一项，$X=M'-C$ 只出现在张量收缩中，所有收缩上界仅依赖 $\|X\|\le4,\|X\|_F^2\le8n$。因此可先把各阶各分拆的导数范数换成 $\mathcal U$ 上的 $L^2$ 范数，再用 (2b) 和 Minkowski 作相同求和。此处 $(N)_\xi\le\prod_i(n)^{\uparrow\xi_i}$，取 $\theta$ 足够小，得到
$$
 \mathbb E_{\mathcal U}\sum_{q\ge0}q!(2\sigma^2/n)^q
 \|(Q_C-v)_q(X)\|^2\le C D_*^2 .
$$
$J$ 的复噪声经 $B$ 映射后协方差至多 $2\sigma^2 I/n$，独立于 $I$ 的好事件，圆高斯正交即给接受部分的风险。坏事件使用投影和 $1/n$ 概率界。故 (1) 带 $CR_0^2/n$ 余项成立。

## 2. 哪些块能这样处理

对每点取全部滞后的行费用 $w_i=\sum_{k\in S}m_{|i-k|}^{-1}$，令 $H=\{i:w_i> c n\}$，$L=S\setminus H$。总费用 $2d-1$，因此 $|H|\le2d/(cn)=O(j^5)$。在 $I$ 上，

* $L\times L$ 主块每行费用至多 $cn$。
* $H\times H$ 主块每行费用至多 $|H|/n=O(j^2)=o(n)$。

归一化滞后指示阵平方和的算子范数不超过相应行费用，故两块均能使用 §1。三组协方差实验的拆分只按点块进行，照 v14 主稿 §2.3 的方式把常数 $\theta$ 换成 $3\alpha$ 即可。**不应直接把 $I,J$ 两个遮罩各自当成独立实验**，因为两遮罩的算子范数尚无常数界。

更直接地，若整尺在 $I$ 上的 $\|\sum_{h\in I}V_h^2\|\le c_0 n$，不分点块就可得到逆向比较。$d/n$ 余项由 v14 主稿定理 2 吸收。此判据允许 $J$ 的全部滞后重数增长到 $n$，没有要求它们的总点负载有界。若只有高重数条件 $m_h\ge t$，也可把阈值改成任意固定常数倍 $t=C n$，相应地更新 §1 的 Frobenius 界和常数。

### 2.1 跨块唯一剩下的量级缺口

把 $I$ 的跨块系数写成从 $H$ 到 $L$ 的矩形阵 $C_h$。每个正滞后在每行每列至多两个条目。若 $m_h>t$，则
$$
 b_{\rm out}=\|\sum C_h C_h^\top\|\le |H|/t,\qquad
 b_{\rm in}=\|\sum C_h^\top C_h\|\le p/t.
$$
所以 $t=C n$ 时，$b_{\rm out}=O(j^2)$，$b_{\rm in}=O(j^4)$，$b_{\rm out}b_{\rm in}\le 2pd/(c n t^2)\le 2n^2/(c C^2)$。有一端特别小，另一端可能比 $n$ 大 $j$ 倍。

矩形随机设计本身没有障碍。对 $z\mapsto C(z)G$，$G$ 有 $m\asymp n$ 列，只须输出端有 $\sum C_h C_h^\top\preceq b_{\rm out}I$ 和 Frobenius 收缩。[全锥稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) §2.1 的矩展开只用这两条，因 $T_i z=C(z)e_i$ 仍有 $\sum_iT_i^*T_i\preceq I,\sum_iT_iT_i^*\preceq b_{\rm out}I$，不要求输入输出同维。同一设计也可用 [Hermite 稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) §2–3，单槽上界为 $b_{\rm out}$，共享槽的偏迹界为 $b_{\rm in}$，所以 $q$ 槽和至多 $b_{\rm out}+q\sqrt{b_{\rm in}}$。本例 $q=O(\log d)$ 时两项都是 $o(n)$。

对于对角恒等、跨块为 $C(z)$ 的似然比，核为
$$
 \det(I-C(w)^*C(z))^{-n}
 =\mathbb E_G\exp\langle C(w)G,C(z)G\rangle .
$$
这里 $G$ 在 $H$ 端，目标设计确为上面的好方向。**缺口在实际输入**。$C(\sigma(g+ig')/\sqrt n)$ 的算子范数依赖两端的较大负载。对任一固定单位输入，输出的平均平方范数为 $(2\sigma^2/n)\sum_h\|C_h u\|^2$，最大值正是 $2\sigma^2 b_{\rm in}/n$。若该值发散，Paley–Zygmund 及高斯四阶矩已排除以 $1-O(1/n)$ 概率落在任一固定算子球内。把输入和输出位置交换也不改变噪声的算子范数。v14 现有跨块证明则用到 $|H|\le n$，这里仅知 $O(j^5)$。乘积小量是可尝试的条件，不能用它直接替代 §1.1 的好事件。

## 3. 正向有一个统一的有界能量中心

仍以全部行费用分 $H,L$，为使初等矩界足够，这里改取 $H=\{i:w_i>c n/\log(4d)\}$。于是 $|H|=O(j^5\log j)$。两组辅助独立标准复高斯设计，各 $m\asymp n$ 列。对第一组只保留输出 $L$ 的行，对第二组只读 $H$ 主子阵。写
$$
 \mathcal B_G M=(M_{L,S}G,\ M_{H,H}G').
$$
用于全锥延拓时取两个独立样本组，各自散布矩阵完全可变，投影到 $L$ 只出现在设计里。见 [全锥稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) §3。

第一组用原归一化 $x_h$，全部列的输出端平方和至多 $cn/\log(4d)$。第二组的 $I$ 列仍用 $x_h$，$J$ 列改用原始滞后位移乘 $\sqrt{2n}$，即将 $J$ 对应指示阵统一除以 $\sqrt{2n}$。此组 Frobenius 收缩，全部列的行费用至多 $|H|/n=O(j^2\log j)=o(n/\log d)$。因此两组在各自归一化下都可用全锥稿 §2.1 的加性 Gram 误差界。以概率至少一半，同时有误差不超过 $m/16$，且设计范数均不超过 $2\sqrt m$。

$I$ 列的联合期望 Gram 除以 $m$ 至少是 $I/2$，因为两块合并只少了 $H\times L$，其转置 $L\times H$ 仍在。故好设计上左逆 $R_G$ 范数至多 $2/\sqrt m$。置
$$
 a_G(M)=D_I R_G\mathcal B_G M .
$$
在 $M=D(x)$ 真值处，$a_G(M)-D_I(x_I)=D_I R_G\mathcal B_GD_J(x_J)$。第一组的 $J$ 参数范数和第二组修改后的 $J$ 参数范数均至多 $\sqrt{2n}$，所以对所有好设计、所有真值同时有
$$
 \|D(x)-a_G(D(x))\|_F\le \sqrt{2n}+8\sqrt n.                 \tag{4}
$$
这比对每个固定真值先取 $G$ 平均更强，排除了大阶余项在坏设计上增长的问题。也不需要 $R_G\mathcal B_G D_J$ 对原 $x_J$ 有界的算子范数。

**仍缺的条件。** (4) 没有给出算子范数为常数。若直接把 $a_G$ 按谱裁剪到算子球，真值残差就同时满足两个界，但谱裁剪通常不全纯，代入全锥延拓会破坏多项式和导数控制。类似地，即使在每个固定中心都有 [形状截断](shape.md) 的行数结论，用 $a_G(M)$ 作移动中心，仍须同时对两个独立协方差变量估计混合导数。对后一点，可将该稿式 (5) 写在 $F_h(M_2)$ 与 $(M_2-a_G(M_1))^{\otimes h}$ 上，作用到 $M_1$ 的自由槽只可能来自后一因子，作用到 $M_2$ 的槽依原式分配；分枝保留对所有固定残差槽的 Durfee 限制。前提依旧是能控制残差的算子范数或证明无需它的替代引理。

## 4. 结论范围

本次得到的是逆向低负载部分的拼接、跨块两端的不同量级和正向中心的统一 Frobenius 控制。它们分别解决了“遮罩后单独算子范数可能超限”“单端矩形设计能否集中”和“坏设计是否污染中心能量”这三个中间问题。尚不能据此宣布 $d=j^8,n=j^3,p\le j^7$ 全部完整同差尺为常数比较。
