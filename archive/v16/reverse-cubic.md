# 逆向比较扩展到三次方维数区间

2026 年 12 月 17 日。沿用 [v15 模型](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md)。检验点的正向只需 [v15 有限次移动中心](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global-A-iterated.md)。新引理为[单侧高斯设计](one-sided.md)。在正好达到三次方的端点用到[矩形设计加强](fwd-rectangular.md)，检验点可直接用 v15 的矩界。

## 1. 结论

$d$ 阶实对称 Toeplitz 矩阵 $T=T_0+E(x)\succ0$ 满足 $\|E(x)\|_{\rm op}\le r\in(0,1]$。中心 $T_0$ 只有主对角一、相邻对角 $a$，$|a|\le1/2$。$S$ 是含 $p$ 个点的完整尺。每个非负距离 $h$ 的重数 $m_h$ 为正，$c_h=(2-\mathbf1_{h=0})m_h$。用 $x_h=\sqrt{c_h}E(x)_{0,h}$ 参数化位移。记 $D(x)=E(x)_{SS}=\sum_h x_h V_h$，则 $D$ 是 Frobenius 等距嵌入。$\mathcal M_S(n)$ 是 $n$ 份协方差为 $T_{SS}$ 的独立实中心高斯向量下对完整 $T$ 的平方 Frobenius 极小极大风险。$\mathcal G_\sigma(n)$ 是相同参数集和目标、观测 $x+\sigma g/\sqrt n$ 的相应风险。令 $\eta=(1-2|a|+r)/(1+r)$。

**定理。** 固定 $K,L,\sigma>0$。若
$$
             d\le K n^L,\qquad dr^2\le K n^3,                  \tag{1}
$$
则对全部完整尺
$$
             \mathcal G_\sigma(n)\le C_{K,L,\sigma}
                            \eta^{-2}\mathcal M_S(n).             \tag{2}
$$
特别地，$d\le K n^3$ 足够。没有限制标记数。更一般地，第 2 节取出的高行集合 $H$ 只需满足 $|H|r^2\le K' n^2$，可用这一条件替代 (1) 的第二条，常数增加对 $K'$ 的依赖。

**检验点。** 固定 $0<\varepsilon<1$。当 $d\le K n^{3-\varepsilon}$ 时，合用 v15 的正向比较和 [v14 小样本下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)，得到对任何同差尺
$$
              \mathcal M_A(n)\le C_{K,\varepsilon}\eta^{-2}\mathcal M_B(n).              \tag{3}
$$
特别，$d=j^8,\ n=j^3,\ a=0,\ r=1$ 可用 $\varepsilon=1/3$。此时在 $p\le j^7$ 的给定预算下，乃至取消这个预算，最坏风险比都是常数量级。下界一来自可交换顺序。若要求非镜像可用 [v15 大重数带构造](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/bands.md)。先前的[必要计数窗口](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/window.md) 无法导致此处的发散。

## 2. 一次按行分割

置
$$
 w_i=\sum_{k\in S}\frac1{m_{|i-k|}},\qquad
 H=\{i:w_i>n\},\qquad L_0=S\setminus H .
$$
因 $\sum_iw_i=2d-1$，有 $|H|\le 2d/n$，所以 $|H|r^2\le 2K n^2$。用 $P,P^\perp$ 分别表示 $L_0,H$ 上的坐标投影，保留零行与零列。令
$$
 M(x)=P D(x)(P+2P^\perp),\qquad B(x)=P^\perp D(x)P^\perp .
$$
则
$$
        D(x)=\frac{M(x)+M(x)^\top}{2}+B(x),\qquad
        \|M(x)\|_{\rm op}\le2r,\quad \|B(x)\|_{\rm op}\le r.       \tag{4}
$$
$M$ 读取所有滞后，给跨块乘二，只在高行高列主块内另作重数分割。

矩阵族 $M_h/2$ 定义一个 Frobenius 收缩。其输出平方和范数至多 $n$，因为
$$
 \tfrac14\sum M_h M_h^\top\preceq \sum P V_h^2 P,
$$
右端为对称非负矩阵，行和至多 $n$。每个正滞后的每行至多两项，故这一行和界确由 $w_i$ 给出。按[矩形设计](fwd-rectangular.md) 式 (1)，$G$ 为 $p\times n$ 标准实高斯时，有常数 $C_L$（也允许依赖 $K$）使
$$
 \Pr\{\sup_{\|z\|\le1}\|M(z)G\|_F\le C_L\sqrt n\}\ge1/2 .           \tag{5}
$$
事实上取固定整数 $k>L$ 且 $k\ge2$，矩阶 $s=\lceil 8\log(4dn)\rceil$，则 $s d^{1/k}=o(n)$，该式的 $u=O(n)$。只需常数倍上界，无须近等距。

**在检验点上绕开新矩界。** 按 [v15 第 2.2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md) 分出 $w_i>n^2/\log^2(4d)$ 的列，数量至多 $2d\log^2(4d)/n^2=o(n)$。这些列只需标准高斯子阵的算子范数 $O(\sqrt n)$，其余列用该节式 (6)，$u=O(n)$。三角不等式给 (5)。此处式 (6) 用在复高斯阵时，由实部得到实阵界，因 $M(z)$ 对实 $z$ 为实矩阵，实算子复化不改变范数。此法适用于所有固定 $d\le K n^{3-\varepsilon}$。

## 3. 高主块和各实验的合成

取
$$
 I=\{h:m_h>C_0 n/r^2\},\qquad J=I^c,\qquad
 B_I=B(x_I),\quad B_J=B(x_J).
$$
$C_0$ 为充分大的固定数。由第一列的平方和界及每行逐个计数，
$$
 \|B_J\|_F^2\le2C_0 n,\qquad
 b_I=\|\textstyle\sum_{h\in I}(P^\perp V_h P^\perp)^2\|
          \le |H|r^2/(C_0 n)\le 2K n/C_0.                          \tag{6}
$$
不假设 $B_I$ 或 $B_J$ 的算子范数为常数。令 $\tau=2\sigma$。把原平移观测生成四个独立的 $Y_i=x+\tau g_i/\sqrt n$，做法是加三个独立纯噪声输入后用首列为常向量 $1/2$ 的正交矩阵混合，再乘二。

用第一份取 $P_0=B((Y_1)_I)$，$P_1$ 为 $P_0$ 到对称算子半径二的球的 Frobenius 投影。由 [v14 高斯级数估计](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 式 (5) 和 (6)，先把 $C_0$ 取得足够大，再用 $\log^2(4dn)=o(n)$，有
$$
 {\cal E}=\{\|P_0-B_I\|_{\rm op}\le1\},\qquad \Pr({\cal E}^c)\le1/n .
$$
该事件只用于分析。在其上 $P_0+B_J$ 的算子范数至多二，所以 $\|P_1-P_0\|_F\le\|B_J\|_F$。从而
$$
 B=U_1+U_2+P_1,\quad U_1=B_I-P_0,\quad U_2=B_J+P_0-P_1,\quad
 \|U_1\|\le1,\quad\|U_2\|\le4,\quad\|U_2\|_F^2\le8C_0 n.            \tag{7}
$$
无下标矩阵范数取算子范数。

固定预备值。在好事件上，用四组各 $n$ 列的独立高斯样本，协方差分别为
$$
 I_p+4\alpha\,\mathrm{sym}\, M,\quad I_p+4\alpha U_1,\quad
 I_p+4\alpha U_2,\quad I_p+4\alpha P_1 .                             \tag{8}
$$
这里 $\mathrm{sym}\,M=(M+M^\top)/2$。四组逐列相加除以二，得到协方差 $I_p+\alpha D(x)$。

1. 第一组用 $Y_2$ 和[单侧引理](one-sided.md)替换，取 $C=4\alpha M$。由 (4)、(5)，$\alpha$ 足够小时满足该引理式 (1)。将上下两个样本相加除以 $\sqrt2$ 即得对应的协方差。
2. 第二组用 $Y_3$ 和同一引理，取 $C=4\alpha U_1$。仿射偏置 $-P_0$ 不出现在随机设计里。(6) 给出了同样的输出界，应用矩形设计或 [v14 主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 式 (4) 即可。
3. 第三组由 $Y_4$ 替换。将该份平移映射到 $B_J+P_0-P_1$，由于线性部分是 Frobenius 收缩，能补独立实高斯到对称矩阵空间每个正交坐标方差 $\tau^2/n$。使用 [v15 矩阵球引理](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 式 (2)，其中半径分别取 $4,8C_0$，缩放取 $4\alpha$。
4. 第四组已知，直接抽样。先定 $\tau,C_0$，再统一取 $\alpha$ 充分小。各替换可在固定其余输入时施行，条件积分后相乘的风险常数仍有统一上界。

## 4. 返回原中心

令
$$
 T_*=T_0+3rI/4,\qquad s=1-2|a|+3r/4,\qquad
 W=\sqrt s\,((T_*)_{SS})^{-1/2}.
$$
$s\asymp\eta$ 且 $\|W\|\le1$。对上述合成的样本施 $W$ 并补协方差 $I-W^2$ 的独立高斯，再乘 $((T_*)_{SS})^{1/2}$，便得到真协方差 $(T_*+\alpha s E(x))_{SS}$。取 $\alpha s\le1/4$ 则全矩阵属于原参数集。

取原近最优有界估计量并减 $T_*$，目标为 $v=\alpha s E(x)$。每步后投影到半径 $2r\sqrt d$ 的 Frobenius 球。所有实际替换只用预备值、已知量和独立输入，在坏预备值处亦能按相同公式操作，对可能不收敛的积分置零。无需实际抽取 (8) 前三组假想样本。坏事件代价至多 $16dr^2/n$。恢复尺度后
$$
 \mathcal G_\sigma(n)\lesssim_{K,L,\sigma}
      s^{-2}(\mathcal M_S(n)+dr^2/n).
$$
[v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 给 $\mathcal M_S(n)\gtrsim d\min\{r^2,d^2/(np^2)\}\ge dr^2/n$。有界小样本量也可由相同下界及中心估计处理。于是 (2) 成立。此证明没有把 $\eta^{-2}$ 换成谱退化时所需的 $\eta^{-3/2}$。
