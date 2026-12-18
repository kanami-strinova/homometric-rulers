# 把额外对数缩到超出三次方的部分及一个双对数

2026 年 12 月 17 日。v15 后主稿，合并[双层费用与逆向](rev-logF.md)、[正向多窗](fwd-logF.md)和[早期预算下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)式 (7)。这里用的是逐点的 Bayes 风险下界，不是对 v7 上包络求逆。本文为研究草案。

## 1. 结论

沿用[相变稿](phase.md)的模型。$d\ge2$，$|a|\le1/2$，$0<r\le1$，$n\ge1$。真实参数为距给定三对角中心算子范数至多 $r$ 的正定 Toeplitz 矩阵。两把完整尺 $A,B$ 的非负距离重数 $m_h$ 完全相同。$\mathcal M$ 是观测独立高斯向量在给定点集上的子向量、估计完整矩阵的平方 Frobenius 极小极大风险。定义
$$
       H=\left(\frac{1+r}{1-2|a|+r}\right)^{1/2},\qquad
       \beta=H^3,\quad F=\max(1,dr^2/n^3),\quad D=\log(4d).
$$

**定理 C。** 对任何有序完整同差尺对，有绝对常数使
$$
      \boxed{\displaystyle
         \frac{\mathcal M_A}{\mathcal M_B}\lesssim
                    \beta+\log F+\log D .}                        \tag{1}
$$
该定理本身不需要采样预算。若 $F=O(1)$，用[三次范围定理 A](phase.md)可直接去掉两项对数。若 $F\le D^b$，固定 $b$，则 (1) 至多为 $O_b(\beta+\log\log(4d))$。不主张双对数必要。

## 2. 选择截尾阈值

若 $nr^2\le1$，中心估计和 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 得常数比值。若 $nr^2>1$，则
$$
              d/(nr^2)\le F n^2/r^4\le F n^4 .
$$
置 $W_* = n^2/(F H^2 D^{64})$。如果 $d>n^5$，则 $F>n$。若 $W_*<nr^2$，则 $n<F H^2 D^{64}r^2\le2F D^{64}$。在任一情形，$\log(1+d/(nr^2))\lesssim 1+\log F+\log D$，旧 v7 式 (1) 直接给 (1)。因此只须处理
$$
            d\le n^5,\qquad W_*\ge nr^2 .
$$
可额外设 $d> n^3/r^2$，否则定理 A 给出更强结论。本段所有常数独立于 $F,H,D$。

记 $\ell=n/r^2$，$J_t=\{0\le h<d:h\le d-t\}$，$W_t=\sum_{h\in J_t}(m_h\vee\ell)^{-1}$。取 $0\le t\le d+1$ 中使 $W_t\le W_*$ 的最小整数。若 $t>0$，则 $t\ge2$，因 $W_0=W_1$。置
$$
      u_h=\frac{r^2\mathbf1_{\{h\in J_{t-1}\}}}
                   {W_{t-1}(m_h\vee\ell)}.
$$
则 $\sum u_h=r^2$，$nm_hu_h\le nr^2/W_{t-1}\le1$，且
$$
                \frac d{r^2}\max_h u_h
     \le \frac{dr^2}{n W_{t-1}}\le F^2 H^2 D^{64}.
$$
支撑上 $(2-\mathbf1_{h=0})(d-h)\ge t-1\ge t/2$。取 $B_0=1+\log(1+F^2H^2 D^{64})$，v7 的截断先验不等式 (7) 给
$$
      r^2t\lesssim(\beta+\log F+\log D)\mathcal M_B,              \tag{2}
$$
因为 $\log H\le H^3$。$t=0$ 时同样成立。若 $8t\ge d$，只用中心估计和 (2) 即得 (1)，也涵盖 $t=d+1$。

## 3. 两端如何使用同一实验

下设 $8t<d$。取 $s=4t$ 和[窗口稿第 2 节](windows.md)的乘子 $\chi$。$t=0$ 时取恒等乘子。完整位移记为 $E(x)$，其中 $x_h$ 是真实滞后偏移乘 $\sqrt{(2-\mathbf1_{h=0})m_h}$。有
$$
        \operatorname{supp}\chi\subseteq J_t,\qquad
        \|E(\chi x)\|\le7r,\qquad
        \|E(\chi x)-E(x)\|_F^2\le16 t r^2.
$$
用 $\mathcal H_\sigma$ 表示从 $\chi x+\sigma g/\sqrt n$ 估计 $E(\chi x)$ 的极小极大风险。这里 $g$ 是 $d$ 维标准高斯，参数 $x$ 遍历同一个原模型，映射后的参数无须再满足原始半径限制。

* 因 $W_t\le n^2/(FD^{64})$，[正向多窗](fwd-logF.md)给 $\mathcal M_A\lesssim\mathcal H_\sigma+t r^2+dr^2/n$，取其要求的固定噪声。两轮删除后只读一份极高费用主块的平移，对低费用的行在前若干轮用许多窄窗，末轮用两扇窗。每轮的边界只需逐渐移动，最后一轮误差已足够小。对预备高块的样本替换只进行一次。
* 因 $W_t\le n^2/(F H^2)$，[逆向双层费用](rev-logF.md)给 $\mathcal H_\sigma\lesssim H^3\mathcal M_B$，适用于上条选定的同一个噪声。此处按余数分组后只须删去两层，费用使用 $1/m_h$，小重数距离总数用 $(n/r^2)W_t$ 控制。没有把倒数权重替换成封顶值计算设计的谱范数。

取两稿的维数参数 $K=1,L=5$。代入 (2) 和 $dr^2/n\lesssim\mathcal M_B$，即证 (1)。本证明的维数多项式条件已在第 2 节通过分情况解除。

## 4. 一致的预算推论

按旧预算下界的范围 $Q_0\le Q\le d$ 及 $p^2\le Qd$，令 $L=d/(nr^2)$，$\Phi=1+\min\{Q^{3/5},\beta,Q/L\}$。旧的，[相变稿](phase.md)中的和本文的上界可以同时取小。特别地，
$$
 \Phi\lesssim \mathcal R \lesssim
 1+\min\left\{Q^{3/5}, Q/L,\ \beta+
       \min\{\log(1+L),\,\log F+\log D,\,Qr^{8/3}d^{-2/3}\}\right\}.
                                                                    \tag{3}
$$
若 $F$ 一致有界，定理 A 取代最后一项中的对数部分。若 $\log F+\log D=O(\beta)$，也已闭合。这些都是充分条件。如果 $\mathcal R/\Phi$ 可以无界，则必须沿某个子列同时有
$$
 F\to\infty,\quad Q^{3/5}/\beta\to\infty,\quad
 Q/(L\beta)\to\infty,\quad
 \frac{\log F+\log\log(4d)}{\beta}\to\infty .
$$
例如固定 $a=0,r=1$，$d=\lfloor n^3(\log n)^b\rfloor$，固定 $b>0$，此时预算允许 $Q=d$，(1) 将 $O(\log n)$ 改为 $O_b(\log\log n)$。对于 $d=j^8,n=\lceil j^{5/2}\rceil$，$F\asymp j^{1/2}$，(3) 仍为对数级。它没有排除这一序列上的发散。
