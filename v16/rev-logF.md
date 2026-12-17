# 双层费用估计与逆向的对数改进

2026 年 12 月 17 日，v15 后的 AI 研究草案。这里核对有效费用、分母下界及逆向比较。与正向拼接需要相同窗口的单独正向证明。以下把近三次区间的附加上界改为 $\log(1+F)$，没有证明该项是必要的。

## 1. 有效费用与截尾

沿用[相变稿](phase.md)记号。设
$$
 H=\left(\frac{1+r}{1-2|a|+r}\right)^{1/2},\quad
 \beta=H^3,\quad F=\max(1,dr^2/n^3),\quad \ell=n/r^2.
$$
完整尺的滞后重数为 $m_h$。对整数 $0\le t\le d+1$ 定义
$$
 J_t=\{h:0\le h<d,\ h\le d-t\},\qquad
 W_t=\sum_{h\in J_t}\frac1{m_h\vee\ell}.
$$
$v\vee w$ 表示两个数的较大值。注意 $W_0=W_1$，$W_{d+1}=0$。

固定常数 $C\ge1$。以下用 $W_*=n^2/(CFH^2)$，也可以更保守地把 $H^2$ 换为任一固定更高幂。若 $nr^2\le1$，原中心风险至多 $dr^2$，由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 得同差比值至多固定常数。若 $nr^2>1$，则
$$
       \frac d{nr^2}\le F n^2/r^4\le F n^4 .
$$
因此在以下两种情形中，由 [v7 式 (1)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md) 直接得到所有有序同差对 $\mathcal M_A/\mathcal M_B\lesssim_C\beta+\log(1+F)$。

* $d>n^5$，此时 $F\ge dr^2/n^3>n$。
* $W_*<nr^2$，此时 $n<CFH^2 r^2\le CFH^2$，故 $\log n\le\log C+\log F+2\log H$。实际上 $H^2r\le2$，也可用 $n<2CF$。

其余范围有 $d\le n^5,\ W_*\ge nr^2$。令 $t$ 是 $W_t\le W_*$ 的最小非负整数。如果 $t>0$，则 $t\ge2$，取
$$
   W=W_{t-1}>W_*,\qquad
   u_h=\frac{r^2\,\mathbf1_{\{h\in J_{t-1}\}}}
                    {W(m_h\vee\ell)} .
$$
有 $\sum_hu_h=r^2$ 且 $nm_hu_h\le nr^2/W\le1$。另有
$$
       (d/r^2)\max_h u_h\le \frac{d r^2}{nW}\le C F^2 H^2.
$$
支撑上 $\omega_h=(2-\mathbf1_{h=0})(d-h)\ge t-1\ge t/2$。代入 [v7 式 (7)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)，取 $B_0=1+\log(1+CF^2H^2)$，得到
$$
   \boxed{\quad t r^2\lesssim_C (\beta+\log(1+F))\,\mathcal M_B.\quad} \tag{1}
$$
$t=0$ 时 (1) 显然成立。这里没有对最优分配的最大坐标作任何假设，用的是 v7 对任意可行分配的下界。如果正向需要 $s=2^j t$，其中 $j$ 是预先固定的整数，则 $2s\ge d$ 时可直接用中心估计与 (1)，其余时按[窗口稿](windows.md)第 2 节取平滑截尾 $\chi$。

## 2. 逆向命题

事实上本节只需 $d\le K n^L$，固定 $K,L$，以及 $W_t\le K' n^2/(FH^2)$。取任意已知实乘子 $\chi$，支持于 $J_t$，且对合法位移有 $\|E(\chi x)\|\le C_\chi r$。固定常数 $\sigma,C_\chi,K'>0$。令 $\mathcal H_\sigma$ 是观察
$$
                  z+\sigma g/\sqrt n,\qquad z=\chi x
$$
时估计完整位移 $E(z)$ 的极小极大风险，原始 $x$ 遍历原模型。令 $B$ 为任一实现该表的分母尺。则
$$
                  \boxed{\quad\mathcal H_\sigma\lesssim H^3\mathcal M_B.\quad}       \tag{2}
$$
常数仅依赖上述固定量。若 $J_t$ 为空，命题平凡。对窗口稿中的乘子有 $C_\chi=7$。

沿用[余数分组稿](rev-eta.md)的正负剩余类，合并后把每一组同 $J_t$ 取交，记所得非空集合为 $J$。当 $H>d$ 时每组至多两个距离，直接按该稿第 3 节末段处理。以下假设 $1\le H\le d$，因此
$$
                     |J|\le 2+2d/\lceil H\rceil\le4d/H .
$$

## 3. 两次删除始终使用真实费用

对 $R\subseteq B$ 定义
$$
  w_R(u)=\sum_{v\in R:\, |u-v|\in J} \frac1{m_{|u-v|}},
 \qquad R_0=B,\quad R_{i+1}=\{u\in R_i:w_{R_i}(u)>n/H\},\quad i=0,1.
$$
点对即使在小重数距离上也按 $1/m_h$ 支付，不是按 $1/(m_h\vee\ell)$ 支付。后者只用来估计剩余点数。令 $k_i=|R_i|$。由有向点对总费用
$$
                 k_1\le\frac{2H|J|}{n}\le\frac{8d}{n}
                           \le 8F n^2/r^2 .                     \tag{3}
$$
在 $R_1$ 内按 $m_h<\ell$ 或 $m_h\ge\ell$ 分出两类。任意 $u\in R_2$ 至少一类费用超过 $n/(2H)$。

* 小重数距离一共不超过 $\ell W_t$ 条，全体有向点对的真实费用总和不超过 $2\ell W_t$。因此因这部分超过半阈值的点数至多 $4H\ell W_t/n=4H W_t/r^2$。不能对小重数直接使用下面的平方和。
* 大重数距离对每一行用 Cauchy 不等式，再对行求和。若 $\widetilde w(u)$ 是该行的大重数费用，则
$$
 \sum_{u\in R_1}\widetilde w(u)^2
 \le k_1\!\!\sum_{\substack{u,v\in R_1:\\ |u-v|\in J,\,m_{|u-v|}\ge\ell}}
                 \frac1{m_{|u-v|}^2}
 \le 2 k_1 W_t .
$$
这一类超过半阈值的点数至多 $8H^2 k_1 W_t/n^2$。合并两项，再代入 (3)，得到
$$
  \boxed{\quad k_2\le\frac{4H W_t}{r^2}+
                  \frac{8H^2 k_1 W_t}{n^2}
             \le \frac{68 F H^2 W_t}{r^2}\le\frac{68K'n^2}{r^2}.\quad}       \tag{4}
$$
$H^2$ 而非更高幂来自第一层只数单个剩余类。此处估的是每组各自的剩余点数，未主张所有组能共用同一剩余集。

## 4. 为什么两层可以直接拼到逆向主块

固定该组的 $z_J$，用 $V_h$ 及 $D(z_J)$ 表示分母尺上原始完整重数归一的基与位移。每组先验从 $\chi\mathcal X$ 的相应投影选取，因此 $\|E(z_J)\|\le2C_\chi r$，$\sum_{h\in J}z_h^2/c_h\le C_\chi^2 r^2$，后者来自 $E(z)$ 第一列。组数仍至多 $2H$。沿用余数分组稿第 2 节，以 $\theta=\alpha H^{-3/2}$ 合并独立先验，选小的固定 $\alpha$ 即保持所有组合的合法性。给定其余组参数后，白化中心仍为 $C=(T_0+rI/2)_{BB}$。以下写 $W=C^{-1}$，它与标量 $W_t$ 不同。

以 $P_i$ 为 $R_i$ 上的点投影，$L_i=P_i-P_{i+1}$，$i=0,1$。定义
$$
      A_i(z_J)=L_iD(z_J)(L_i+2P_{i+1}),\qquad
      M_i(z_J)=H^{-3/2} W^{1/2} A_i(z_J) W^{1/2}.
$$
逐对条目检查
$$
       D(z_J)=\operatorname{sym}A_0(z_J)+\operatorname{sym}A_1(z_J)
                                      +P_2D(z_J)P_2 .
$$
第 $i$ 个矩形真实信号的算子范数在白化和缩放后至多 $O(C_\chi\sqrt H r)=O(C_\chi)$。按余数分组稿式 (7)、(9)，各自的线性映射 Frobenius 范数有固定上界，输出平方和范数至多
$$
                  C' H\max_{u\in R_i\setminus R_{i+1}} w_{R_i}(u)\le C'n .
$$
原因是保留的列只在 $R_i$，行和证明中的 $w$ 相应换为 $w_{R_i}$。白化始终用全尺中心 $W$，不要求 $P_i$ 与 $W$ 交换，空层直接略过。

对 $P_2D(z_J)P_2$，取原表重数 $m_h>\tau n/r^2$ 为大重数部分，$\tau\ge1$ 固定。由余数分组稿式 (10)、(11) 及 (4)，小重数部分缩放白化后的平方 Frobenius 半径至多 $C'' C_\chi^2\tau n$，大重数部分输出平方和范数至多
$$
                       C'' k_2 r^2/(\tau n)\le68 C'' K'n/\tau .
$$
因此该稿的预备平移、投影与小矩阵球论证均可原样应用。为免样本数误读，现将原来的四块换成五块。平移复制五份，噪声系数为 $\sqrt5\,\sigma$。一份作高块预备值，两份分别替换上述矩形，两份分别处理高块的预备误差和小矩阵球。
另有一块由已知投影预备值直接抽样。各自用 $n$ 列独立样本，五个协方差的扰动系数用 $5\alpha$，相加除以 $\sqrt5$。先定 $\tau$ 使高块预备值在固定算子阈值内的失败概率不超过 $(4dn)^{-3}$，再定 $\alpha$ 满足合法性、正定性和各替换要求。平移上的辅助随机化可取条件均值。然后逐组使用余数分组稿第 5 节的有限先验、揭示其余组以及正交求和论证，坏预备值项由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 吸收，得 (2)。

## 5. 拼接时的边界

若分子端对同一 $\chi$ 已得 $\mathcal M_A\lesssim\mathcal H_\sigma+t r^2+dr^2/n$，由 (1)、(2) 得
$$
                \frac{\mathcal M_A}{\mathcal M_B}
                        \lesssim \beta+\log(1+F).
$$
这里的逆向只需要 $\chi$ 的支持和算子范数界。正向如何处理未截尾的真实样本，需要另行证明，不能把 (4) 单独当成样本到截尾平移的规则。
