# 正向比较只需两扇窗和一份噪声较大的整表平移

2026 年 12 月 17 日，v15 后的研究草案。以下方法替换[多窗口稿](fwd-logF.md)第 3–6 节。先用固定比例的样本把原位移缩小至三次方条件内，由此得到一份噪声放大 $\sqrt F$ 倍的整表平移规则。两扇窗的非对角 Gram 块大小为 $O(F^{-1/2})$，恰能把这份平移带来的额外噪声降至常数量级。这里的两次平移替换都只比较规则的平方风险。

## 1. 结论

沿用[逆向稿](rev-logF.md)的记号。固定 $K,L\ge1$，设 $d\le K n^L$，
$$
 F=\max(1,dr^2/n^3)\le\sqrt n,\qquad
 W_t=\sum_{h\in J_t}\frac1{m_h\vee(n/r^2)},\qquad
 J_t=\{h:0\le h<d,\ h\le d-t\}.
$$
若 $0\le t\le d$ 为整数，且
$$
                       W_t\le \frac{n^2}{F^3},                    \tag{1}
$$
则对某个仅依赖 $K,L$ 的固定 $\sigma>0$ 有
$$
 \boxed{\qquad
      \mathcal M_A\lesssim_{K,L}
             \mathcal H_\sigma +r^2t+dr^2/n .\qquad}              \tag{2}
$$
其中 $s=2t$，$\chi$ 为[窗口稿](windows.md)第 2 节的截尾乘子，$s=0$ 时取恒等。$\mathcal H_\sigma$ 为在原模型上观察 $\chi x+\sigma g/\sqrt n$ 估计 $E(\chi x)$ 的极小极大平方风险。若 $2s\ge d$，单独 $r^2t$ 已足够控制整个中心估计风险，完全不需要截尾试验。以下取 $2s<d$，故 $\chi$ 支持于 $J_{2t}$，$\|E(\chi x)\|\le7r$，$\|E(x)-E(\chi x)\|_F^2\le8tr^2$。有界小 $n$ 用中心估计与 $dr^2/n$，以下设 $n$ 充分大。

## 2. 先准备两份独立的理想平移

设 $A$ 是分子尺，$D_A(x)=\sum_h x_h V_h$ 为观测子阵的位移，$C=(T_0)_{AA}$。取足够小的固定 $c>0$，令 $b=cn/F$。用[多窗口稿](fwd-logF.md)第 2 节的分割再多做一层。具体地，$A_0=A$，对 $a=0,1,2$ 令
$$
 A_{a+1}=\left\{u\in A_a:
  \sum_{v\in A_a:\ |u-v|\in J_t}1/m_{|u-v|}>b\right\},
 \quad L_a=A_a\setminus A_{a+1},\quad R=A_3 .
$$
由总费用及有效费用的两类估计，
$$
 \begin{aligned}
  |A_1|&\le2d/b\le2n^2F^2/(cr^2),\\
  |A_{a+1}|&\le 4nW_t/(r^2b)+8|A_a|W_t/b^2\quad(a=1,2).
 \end{aligned}
$$
第二行的第一项用 $m_h<n/r^2$ 的全部有向费用至多 $2nW_t/r^2$。对其余距离，在每行用 Cauchy 再对行求和，费用平方和至多 $2|A_a|W_t$。代入 (1) 得
$$
               |A_{a+1}|\le\frac{4n^2}{c r^2 F^2}
                           +\frac{8|A_a|}{c^2 F}\quad(a=1,2).
$$
故 $|A_2|\lesssim_c n^2F/r^2$，$|R|\lesssim_c n^2/r^2$。三层的理由是 $b$ 也含 $1/F$，两层未必已得最后的常数上界。

取 $N=\lfloor n/4\rfloor$，用两批各 $N$ 份独立样本分别替换下面两份理想平移上的规则，实际其余样本与二者独立。所有规则输出和目标都可限制在半径 $R_0=7r\sqrt d$ 的球中。每次替换逐点至多乘固定常数，并加 $O(R_0^2/n)$。

**高块。** 取
$$
             T_R=D_R(x)+\sigma_R g_R/\sqrt n,\qquad
             D_R(x)=(D_A(x))_{RR}.
$$
$g_R$ 是实对称矩阵空间的标准高斯。因 $|R|r^2=O_c(n^2)$，使用[多窗口稿](fwd-logF.md)第 2 节高块推论。它来自[一步中心稿](fwd-cubic.md)读取整块对称矩阵，参见[中间重数稿](fwd-info-cubic.md)第 2 节。$\sigma_R$ 是充分大的固定数。这里保留全部高块距离，包括 $J_t$ 外的条目。

**整表。** 取
$$
                    T_0'=x+\sigma_0\sqrt{F/n}\,g_0 .              \tag{3}
$$
用 $\alpha=F^{-1/2}$。对每份实际样本 $Y$ 加上独立标准高斯 $G$，组成 $\sqrt\alpha\,Y+\sqrt{1-\alpha}\,G$。对应完整协方差的中心为 $\alpha T_0+(1-\alpha)I$，相邻系数为 $\alpha a$，位移为 $E(\alpha x)$，半径为 $\alpha r$。于是
$$
                 d(\alpha r)^2\le n^3\le 125 N^3
$$
对充分大 $n$ 成立，而 $d$ 仍为 $N$ 的固定次多项式以内。由[一步中心稿](fwd-cubic.md)第 6、7 节，可用这批数据替换 $\alpha x+\sigma_0 g_0/\sqrt n$ 上的规则，其中 $\sigma_0$ 是充分大固定数。把平移输入除以 $\alpha$ 即得 (3)。独立加噪最后可取条件均值。

**为何可用一般有界规则。** 这里用的是一步中心稿证明中的逐规则结论。其第 6 节先对任意有界平移规则平滑，在真实平移输入处以 Hermite 等距比较关于任意固定目标 $v$ 的平方误差。行数筛选和其余低行的联合反演都只用 $v$ 作为零阶减数。$v$ 可以随真值变化，估计量的构造不使用 $v$。把末尾的输出球半径换成 $R_0$，原式 (8) 的失败概率 $1/N$ 至多贡献 $4R_0^2/N$，一致截断误差可任意小。特别地，本处对 (3) 的规则从一开始就用目标 $v=E(\chi x)$ 的尺度，不把替换误差再乘 $1/\alpha^2$。条件于任何其他独立数据时同样适用，所需可测性来自统一有限阶截断或先对辅助输入作简单函数逼近。

## 3. 只用两扇窗口的设计

写 $P_0,P_1$ 为距离集 $J_t,J_{2t}$ 的坐标投影。取两窗 $[0,d-t]$、$[t-1,d-1]$，当 $t=0$ 两窗均取全尺。窗内距离属于 $J_t$，$J_{2t}$ 的任一点对至少在一窗内。对每一窗 $j$ 及每一层 $a=0,1,2$ 分配 $2m$ 份独立样本，$m=\lfloor n/32\rfloor$。总数 $2N+12m\le n$。读取的子阵为 $A_a$ 与窗口的交集。记 $D_{j,a}(z)$ 为 $D_A(z)$ 在该子阵中只选 $L_a$ 行的矩形矩阵。定义
$$
  \mathcal L z=\left(
      (m^{-1/2}D_{j,a}(z)G_{j,a})_{j,a},
                 \mathscr P_0 D_R(z)\right),
$$
其中 $G_{j,a}$ 为各自 $m$ 列的独立标准圆对称复高斯矩阵，$\mathscr P_0$ 在 $R\times R$ 内保留 $J_t$ 的条目。最后一项无设计随机性。于是 $\mathcal L(I-P_0)=0$。$D_*=\mathbb E\mathcal L^*\mathcal L$ 为对角阵，$P_1$ 上的对角元至少 $1/2$，因为每一对至少一个方向由最早被删除的行或最后的 $R$ 读取。

每个 $D_{j,a}$ 的 Frobenius 映射范数至多一，输出平方和范数至多 $b$，输入平方和范数至多 $d$，用真实有向重数的行和及总迹即可。由[矩形矩界](fwd-rectangular.md)式 (1) 取固定整数幂阶 $k_0>2L$ 和矩阶 $\lceil20\log(4dn)\rceil$。其参数满足
$$
 u\le C_{k_0}\{b+O(\log(4dn)d^{1/k_0})\}\le 2 C_{k_0}c n/F
$$
对充分大 $n$ 成立，因为 $F\le\sqrt n$ 且 $L/k_0<1/2$。先取 $c$ 充分小，在六组用 Markov 及并集界，得共轭不变好设计集合，概率至少一半，在其上
$$
                  \|\mathcal L^*\mathcal L-D_*\|
                                      \le 1/(8\sqrt F).
$$
$R_G$ 记 $\mathcal L$ 限制到 $P_1$ 的左伪逆，值域嵌回整个坐标空间。则
$$
  \|R_G\|\le2,\qquad
  H_G=R_G\mathcal L(P_0-P_1),\qquad
                          \|H_G\|\le 1/(2\sqrt F).                 \tag{4}
$$
最后一步使用 $D_*$ 的非对角块为零，以及受限 Gram 逆的范数至多四。对真实均值有精确等式
$$
                    \chi\{R_G\mathcal L x-H_G x\}=\chi x .         \tag{5}
$$
其中第二项将由 (3) 提供。这里不需要估计剩余干扰的 Frobenius 范数，也没有对 $J_t\setminus J_{2t}$ 假设任何最少保留比例。

## 4. 联合反演与常数

令六个协方差块的增量分别为 $X_{j,a}$，令 $V_{j,a}$ 表示该块的选行投影。高块平移和整表平移的均值变量分别写成 $u,v$。联合全锥及平移设计为
$$
      \mathcal B_G(X,u,v)=
       \left((V_{j,a} X_{j,a}G_{j,a})_{j,a},
                 \sqrt n\,u/\sigma_R,\ \sqrt{n/F}\,v/\sigma_0\right).
$$
对其输出 $(w,w_R,w_0)$ 定义线性映射
$$
      Q_G(w,w_R,w_0)=
        \chi\left[R_G(m^{-1/2}w,\,
                    \sigma_R\mathscr P_0 w_R/\sqrt n)
                        -\sigma_0\sqrt{F/n}\,H_G w_0\right].
$$
(4) 直接给 $\|Q_G\|\le C/\sqrt n$，其中 $C$ 不依赖 $F$。在每个好设计及真实点，$Q_G\mathcal B_G$ 由 (5) 恰等于同一个实向量 $\chi x$。两份理想平移的真实输入独立，分别按其自身精度纳入似然核。特别地，整表平移的精度为 $n/(\sigma_0^2F)$，不是 $n/\sigma_0^2$。

具体地，令 $K_j$ 为单位协方差和零平移处联合似然的 $j$ 阶系数 Gram 算子。联合似然二阶核为六个行列式因子和两个平移指数因子的乘积。另以 $j$ 指总次数，对任意相应张量 $w$，
$$
         \mathbb E\|\mathcal B_G^{\otimes j}w\|^2
                             \le j!\langle w,K_jw\rangle .
$$
理由同[联合反演](rev-info-forward-mask.md)式 (5)，先比较无行投影时各纯幂的系数，再逐槽投影。令 $P$ 为任一有界规则在噪声系数 $\sigma$ 下平滑后的零点 Taylor 截断，$P_j$ 为第 $j$ 阶导数除以 $j!$。对 $P(Q_G\mathcal B_G)$ 在好集合上作条件平均，使用任意独立变化的正定协方差变量减去对应的已知中心来代入 $X$。在真值处，第 $j$ 阶系数与 $w$ 的配对平方至多
$$
     2(C^2/n)^j\,\|P_j(\chi x)\|^2\,j!\langle w,K_j w\rangle .
$$
按同一联合反演的合同变换与完备性论证，得到使用低行真实样本及两份理想平移的无偏统计量，关于目标 $v_*=E(\chi x)$ 的平方风险至多
$$
       2\sum_{j\ge0} j!(9 C^2/n)^j\|(P-v_*)_j(\chi x)\|^2 .
$$
真实点的协方差合同变换逐槽代价至多三，平移基点改变在导数上的线性部分为恒等。相应的联合充分统计量在正定锥和两个平移空间的直积上完备。

取充分大的固定 $\sigma$，按 [v14 全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md)的统一 Taylor 截断与实 Hermite 等距取极限即可。每一步输出裁剪到半径 $R_0$，依次固定其他独立数据，按第 2 节替换两份理想平移，风险代价至多固定常数及 $O(dr^2/n)$。最后用截尾目标误差得到 (2)。

常数依次选定。先取第 3 节的 $c$，再用高块大小与 $d(\alpha r)^2\le125N^3$ 确定 $\sigma_R,\sigma_0$，最后取联合反演的 $\sigma$。所有设计只依赖已知参数和尺，不依赖真实协方差。

## 5. 与逆向合并

在[逆向稿](rev-logF.md)第 1 节把阈值改为
$$
                     W_*=\frac{n^2}{F^3H^2}.
$$
它同时不超过 (1) 和逆向原阈值。当 $nr^2>1$ 且 $F>\sqrt n$ 时，由 $d/(nr^2)\le F n^4$，原 [v7 对数界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)已是 $O(\beta+\log(1+F))$。若 $W_*<nr^2$，则 $n<F^3H^2r^2\le2F^3$，同理可用原对数界。其余情形 $d\le n^5$。对 $W_t\le W_*$ 的第一个 $t$，若 $t>0$，用逆向稿的 $W=W_{t-1}$ 和可行先验分配，最大归一化幅度上界放宽为 $F^4H^2$，因而仍得
$$
              t r^2\lesssim(\beta+\log(1+F))\mathcal M_B.
$$
如 $t=d+1$ 或 $4t\ge d$，直接用该式和中心估计，不使用 (2)。其他情形将 (2) 及逆向稿的 $\mathcal H_\sigma\lesssim \beta\mathcal M_B$ 代入，用 [v14 小样本下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)吸收 $dr^2/n$。$nr^2\le1$ 时也由该稿直接得到常数。因此任意有序完整同差尺均有
$$
 \frac{\mathcal M_A}{\mathcal M_B}
        \lesssim\beta+\log\!\left(1+\frac{dr^2}{n^3}\right).
$$
这里 $\beta\ge1$ 吸收了 $F=1$ 时的固定常数。没有证明 $dr^2/n^3$ 无界时的对数是否必要。
