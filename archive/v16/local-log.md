# 用分母风险控制有效费用及局部对数

2026 年 12 月 17 日。v15 之后的推导。依赖 [v7 截断先验](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)、[v14 小样本界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)、[两窗比较](fwd-no-loglog.md)、[逆向分组](rev-logF.md)及其依赖的算子引理。本稿给出适用于任意完整同差对的风险界。它的改进取决于分母风险相对 $n^3$ 的大小。各结论是待独立审查的数学推导。

## 1. 结论

沿用 [sharp.md](sharp.md) 的模型。设 $R=\mathcal M_B$ 为估计完整矩阵的平方 Frobenius 极小极大风险，不除以维数。令
$$
 H=\left(\frac{1+r}{1-2|a|+r}\right)^{1/2},\qquad
 \beta=H^3,\qquad F=\max(1,dr^2/n^3).
$$
对 $x\ge1$，置 $L_0(x)=x,\ L_{j+1}(x)=1+\log L_j(x)$。则对每个固定正整数 $k$，
$$
 \boxed{\displaystyle
 \frac{\mathcal M_A}{\mathcal M_B}
    \ \lesssim_k\ \beta+\log(1+R/n^3)+L_k(F) .}                  \tag{1}
$$
可以用下述完全由重数表决定的上界替换式 (1) 的 $R$。按 v7 式 (2)，
$$
 G=\max\left\{\sum_{h=0}^{d-1}(2-\mathbf1_{h=0})(d-h)u_h:
           0\le u_h\le1/(nm_h),\ \sum_h u_h\le r^2\right\},
 \qquad R\le18G\le36dr^2.
$$
有界 $G/n^3$ 时，任意预先固定层数的迭代对数都足以控制余项。更一般地，可以把 $R$ 换成任一已证的单尺风险上界。没有证明 $k$ 增大时常数有统一上界，也没有在 $\log(1+R/n^3)$ 无界且与 $\log F$ 同阶时去掉一般对数。

## 2. 把先验截断中的维数换成尾宽

记 $s_h=d-h$，$\ell=n/r^2$，$W_s=\sum_{h:s_h\ge s}(m_h\vee\ell)^{-1}$。允许 $s>d$，此时 $W_s=0$。下式对所有整数 $s\ge1$ 成立。
$$
 W_s\ge nr^2\quad\Longrightarrow\quad
 sr^2\le C R\left[\beta+
                    \log\left(1+\frac{s}{\ell W_s}\right)\right].
                                                                      \tag{2}
$$
证明设 $W_s\ge nr^2$。把这些滞后按 $2^js\le s_h<2^{j+1}s$ 分层，$j\ge0$，记该层费用 $w_j$。至少有一层满足 $w_j\ge c2^{-j/2}W_s$，例如 $c=(1-2^{-1/2})/2$。仅在这一层分配
$$
 \gamma_j=\min\{1,w_j/(nr^2)\},\qquad
 u_h=\frac{\gamma_j r^2}{w_j(m_h\vee\ell)} .
$$
其余位置取零。则 $\sum_hu_h=\gamma_j r^2,\ nm_hu_h\le1$，且 $\gamma_j\ge c2^{-j/2}$。该层所在滞后区间长度至多 $q=2^j s$，首项可取对应区间与 $[0,d-1]$ 交集的左端。v7 第 5 节等差数列引理证明中的先验下界，直接用于这笔可行分配，给出
$$
 R\gtrsim
 \frac{\sum_h(2-\mathbf1_{h=0})s_hu_h}
      {\beta+\log(1+q\max_h u_h/r^2)}
 \gtrsim
 \frac{2^{j/2}s r^2}
      {\beta+j+\log(1+s/(\ell W_s))}.
$$
第一步只用其证明中由坐标分部积分得到的分母风险下界。没有从比值上界逆推，也不要求这笔分配是 $G$ 的最优解。第二步用 $q\max u_h/r^2\le c^{-1}2^{3j/2}s/(\ell W_s)$。由 $(1+j)2^{-j/2}=O(1)$ 得 (2)。

特别地，存在绝对常数 $C_1,c_1>0$，使得
$$
 sr^2\ge C_1\beta R\quad\Longrightarrow\quad
 \frac{W_s}{n^2}\le \frac{r^2}{n}
              + C_1\frac{sr^2}{n^3}\exp(-c_1 sr^2/R).             \tag{3}
$$
若 $W_s<nr^2$，第一项即足够。否则由 (2) 得到 $\log(1+s/(\ell W_s))\ge c_1sr^2/R$，增大 $C_1$ 使 $e^{c_1sr^2/R}-1\ge e^{c_1sr^2/R}/2$，即证 (3)。在 $nr^2$ 量级以下不能继续无条件地断言指数衰减。

## 3. 统一尺度与轮数

记
$$
 D=\beta+\log(1+R/n^3)+L_k(F).
$$
当 $nr^2\le1$、$n$ 有界或 $F=1$ 时，由 v14 定理 2、中心估计或 [sharp.md](sharp.md) 的一般上界可直接得 (1)。若 $nr^2>1,\ F\ge n^2$，则 $R\gtrsim dr^2/n$，故 $R/n^3\gtrsim F/n\ge\sqrt F$。一般上界也给出 (1)。

以下取 $n$ 充分大，$nr^2>1,\ 1<F<n^2$，于是 $d\le n^6$。选充分大的固定 $a_0\ge C_1$，令
$$
       t=\lceil a_0 D R/r^2\rceil,\qquad
       U=\max(1,tr^2/n^3).
$$
因 $R/r^2\gtrsim d/n\ge n^2$，对充分大 $n$ 有 $tr^2\le 2a_0DR$。若 $2^9t\ge d$，中心估计立即给出所需结论。其余情形
$$
         1\le U\le F,\qquad U\le 1+2a_0D R/n^3\lesssim a_0 e^{2D}.
$$
对任意整数 $j\ge1$，由 (3) 有
$$
           W_{jt}/n^2\le r^2/n+C_1 j U e^{-c_1 a_0 D j}.             \tag{4}
$$

正向按 $J_t$ 中的实际行费用分层，阈值为 $n/\kappa$，$\kappa=U^{1/8}/c$，其中 $c>0$ 固定且充分小。逆向逐个余数组与 $J_t$ 的交集分层，取 $\kappa=H$。两边只需各 $k+10$ 个低层，不足时补空层。故可先按这个固定层数选 $c$，再选 $a_0$。下文记 $K_0=\max(H,U^{1/8}/c)$。有
$$
             K_0\lesssim_c n^{1/4},\qquad
             K_0U\lesssim_c a_0^2 e^{4D}.
$$
第一式用了 $r>n^{-1/2}$，故 $H\le(2/r)^{1/2}$。第二式来自 $H^3\le D$。逆向若有超过维数的 $H$，可按 [rev-logF.md](rev-logF.md) 第 2 节用小组直接处理。此处 $d\ge n^3$，充分大 $n$ 时没有这一情况。

## 4. 剩余点数的递推

令 $X_a$ 为任一方向第 $a$ 次删除后剩余点数乘 $r^2/n^2$，逆向每组分别计数。初始总费用给 $X_1\le2\kappa F\lesssim_c n^{9/4}$。对任意整数 $j\ge1$，滞后满足 $t\le s_h<jt$ 的有向总费用至多 $2jt$，其余滞后按 $m_h<\ell$ 与 $m_h\ge\ell$ 分开。前两部分合并用总费用，最后一部分用逐行 Cauchy。若剩余点数为 $N_a$，第一类总费用至多 $2jt+2\ell W_{jt}$，第二类费用的行平方和至多 $2 N_a W_{jt}$。至少一类超过阈值的一半，故
$$
 X_{a+1}
 \le4\kappa j U +(4\kappa+8\kappa^2 X_a)\frac{W_{jt}}{n^2}.
                                                                     \tag{5}
$$
取 $j=\lceil\log(2+X_a)\rceil$。对充分大固定的 $a_0$，式 (4) 的指数项代入 (5) 的贡献至多固定常数。确实 $X_a\le e^j$，$K_0^2U\lesssim_c a_0^3 e^{8D}$，故足够大 $a_0$ 时 $C_c a_0^3 e^{8D}j e^{j-c_1 a_0Dj}$ 有界。余下的第一项由 $j\lesssim\log(2+X_a)$ 控制，$r^2/n$ 给至多 $C_c n^{-1/2}(1+X_a)$。从而存在只依赖固定 $k,c$ 的 $C_2$ 使得
$$
 X_{a+1}\le C_2 K_0U\log(2+X_a)+C_2 n^{-1/2}X_a .                  \tag{6}
$$
不需要为每个 $j$ 增设窗口。这里的 $j$ 仅用于证明同一个固定阈值分层的点数上界。

具体计算轮数。各 $X_a$ 随删除不增。先在 (6) 中将对数项统一用 $\log(2+X_1)$ 控制，连用六次。因为 $(C_2 n^{-1/2})^6 X_1\lesssim_c n^{-3/4}$ 且 $n$ 足够大，
$$
 X_7\lesssim_k K_0U\log(2+2K_0F)+1
            \lesssim_k a_0^3e^{6D} L_1(F).
$$
从这一步起，(6) 的末项至多固定常数。为此区分两种情形。若 $D\ge (\log n)/100$，因 $F<n^2$，已由 [sharp.md](sharp.md) 直接得到 (1)。故可从开始就限于 $D<(\log n)/100$。此时 $X_7\lesssim_k a_0^3 n^{6/100}(1+2\log n)$，所以 $n^{-1/2}X_a\le1$ 对所有 $a\ge7$ 及充分大的 $n$ 成立。

再迭代 $k-1$ 次，用 $1+\log L_i(F)=L_{i+1}(F)$ 归纳得
$$
 X_{k+6}\le C_k a_0^{b_k} e^{b_kD} L_k(F)
             \le C_k a_0^{b_k}e^{(b_k+1)D}.
$$
这里 $C_k,b_k$ 是只依赖 $k$ 和已选 $c$ 的有限常数，可与 $a_0$ 无关。归纳中对 $a_0^b e^{bD}L_i(F)$ 取对数得到 $O_b(1+\log a_0+D+L_{i+1}(F))$，再乘 $K_0 U$ 即可。

最后一轮直接在全部 $J_t$ 上按小、大重数分割，不加式 (5) 的 $4\kappa jU$。这一步很重要。由 (4) 取 $j=1$ 得
$$
 X_{k+7}
 \le (4\kappa+8\kappa^2 X_{k+6})
            [r^2/n+C_1Ue^{-c_1 a_0D}]\lesssim_k 1.                 \tag{7}
$$
第一项已由 $n^{-1/2}(1+X_{k+6})$ 控制。第二项取 $a_0$ 足够大使指数衰减超过上式中的固定 $b_k$ 即可。补足 $k+10$ 轮后点数只会更小。

## 5. 只需局部粗读数

令 $P_i$ 为 $J_{2^it}$ 上的坐标投影，$0\le i\le 8$。取宽度 $2^8t$ 的 [窗口乘子](windows.md)，则 $\chi P_8=\chi$，$\|E(\chi x)\|\le7r$，完整目标的平方误差改变量至多 $2^{10}tr^2$。使用 [fwd-logF-review.md](fwd-logF-review.md) 第 6 节的固定多轮联合反演。为使这项调用不依赖任何额外费用假设，现写出所需内容。

先令 $R_A$ 表示正向剥离后的最终点集。按 (7) 有 $|R_A|r^2\lesssim_k n^2$。预留 $N=\lfloor n/4\rfloor$ 个样本，用一步中心替换整份 $D_{R_A}(x)+\sigma_R g_R/\sqrt n$ 上的规则。另取 $N$ 个独立样本，仅观察
$$
         S=A\cap([0,2t-1]\cup[d-2t,d-1]).
$$
$J_t\setminus J_{2t}$ 的每一对都在 $S$ 内，因而这些距离的原表重数不变。全部局部非负距离位于 $[0,2t-1]$ 或 $[d-4t+1,d-1]$，至多 $6t$ 种。按 $U^{-1/2}$ 缩小位移，即取 $U^{-1/4}Y+\sqrt{1-U^{-1/2}}G$，已知中心相应缩小相邻系数。下列局部粗平移上的规则可由这批数据替换
$$
               v+\sigma_0\sqrt{U/n}\,g_0,\qquad
               v=(P_0-P_1)x.                                     \tag{8}
$$
理由是对局部距离仅在实际出现的滞后上归一并保留其余全部局部坐标作为干扰。一步中心 [fwd-cubic.md](fwd-cubic.md) 第 7 节的高行数估计改用 $12t/(\delta_0 N)$，因为总有向行费至多 $12t$。乘缩放后半径平方 $r^2/U$ 得 $O(N^2)$，满足该节式 (19)。低行基仍为 Frobenius 正交族的限制，输出界和按代表比例分类的低行反演逐字适用。局部第一列能量使用完整 Toeplitz 位移的第一列，不要求 $S$ 自身覆盖全部距离。完整维数 $d\le n^6\le5^6 N^6$ 仍在固定多项式范围内。只读取缺口坐标，再对平移信号除以 $U^{-1/2}$ 即得 (8)。对零信号坐标可独立补噪。目标始终为 $E(\chi x)$，每次替换附加风险为 $O(dr^2/n)$。有界规则与独立侧信息的处理可用 [复核稿](fwd-logF-review.md) 第 2 节的有限先验逼近。

以 $p=k+10$，$q=8$，每轮两窗，每窗每低层 $2m$ 个样本，$m=\lfloor n/(16pq)\rfloor$。前两批和低行批总计 $2N+4pqm\le n$。同一份主块平移每步只按本步的距离投影，不复制噪声。矩形矩界取固定幂阶大于 $12$，用 $U\le n^2$，则 $\log(4dn)d^{1/k_0}=o(n/U^{1/8})$。固定层数和轮数后可先使 $c$ 充分小，再令 $n$ 足够大，得到共轭不变、概率至少一半的联合好设计，在其上
$$
  R_i\mathcal L_i=P_{i+1}+H_i,\qquad
  H_i=H_i(P_i-P_{i+1}),\quad
  \|R_i\|\le2,\quad \|H_i\|\le\delta=\tfrac12 U^{-1/16}.
$$
用粗平移槽初始化 $z_0=v$，再令 $z_{i+1}=R_i y_i-H_i z_i$。这里写的是真值处归一化输入，在完整线性变换中粗平移槽的输入系数为 $\sigma_0\sqrt{U/n}$。因为 $H_0v=H_0x$，真实点有 $z_1=P_1x$ 并递推得 $z_8=P_8x$。粗平移到末端的系数范数至多 $\sigma_0\sqrt{U/n}\,\delta^8\le\sigma_0/\sqrt n$。低行与主块的总系数至多 $2(m^{-1/2}+\sigma_R/\sqrt n)/(1-\delta)=O_k(n^{-1/2})$。逐槽全锥反演所用的真中心恰为 $\chi x$，故与两窗稿同样得到
$$
              \mathcal M_A\lesssim_k \mathcal H_\sigma
                                    +tr^2+dr^2/n.                 \tag{9}
$$
逆向按 (7) 在每一余数组用 $p$ 个低层和一个最终主块。低层均以 $n/H$ 作真实费用阈值，主块大小乘 $r^2$ 为 $O_k(n^2)$。按 [rev-logF.md](rev-logF.md) 第 4 节，将平移副本和参考协方差改为各 $p+3$ 份，分别对应 $p$ 个低层、主块预备误差、小矩阵球及预备值。平移副本中预备值对应制作预备估计，参考协方差中则用该预备估计直接抽样。合成样本时扰动系数乘 $p+3$，平移噪声乘 $\sqrt{p+3}$。层数固定，选足够小固定缩放保证全部参考协方差正定及逐次替换。取同一 $\chi,\sigma$ 得 $\mathcal H_\sigma\lesssim_k\beta R$。把它和 $tr^2\lesssim_k DR,\ dr^2/n\lesssim R$ 代入 (9) 即得 (1)。

## 6. 结论边界与进一步障碍

式 (1) 对 $R/n^3$ 有界的固定设计有效。举例说，当 $F$ 无界、$G/n^3$ 有界、$\beta$ 有界时，可对任意预先指定的 $k$ 写出 $O_k(L_k(F))$，不代表有一个与 $k$ 无关的常数。原证明需要同一批次处理 $p$ 个低层，每个低层使用独立样本或独立的平移副本。单纯将早期层样本数按几何级数缩减，会使这些层独有的目标坐标噪声上升。指数尾 (3) 约束的是 $1/(m_h\vee\ell)$ 的总和。仅靠这条式子不足以在相应早期层直接删去所有小重数坐标，因单个滞后就可携带 $r^2$ 量级的能量。特别地，小重数项的先验分配必须保留式 (3) 的 $r^2/n$，不能用整表重数倒数的指数尾替代。进一步去掉迭代对数需要额外论证。
