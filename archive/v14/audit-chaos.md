# 用高斯多项式的升降算子去掉样本门槛中的对数

2026 年 12 月 17 日。独立核算稿。下文直接由 Hermite 递推及有限维算子不等式证明，不依赖外部文献中的矩阵范数结论。未经形式化验证或人类审稿。

**判断。** 建议的双槽乘积界成立，实、复标准高斯两种设计都满足同一个加性误差界。还须单独处理 [comparison.md](comparison.md) 中低负载主块的拒绝概率。第 5 节用同一方法把这一步所需的对数也去掉。因此在此前双向比较证明的其余步骤成立的前提下，样本门槛可取 $n\ge C\sqrt d$。这一步并不改变原有的 $\eta^{-2}$ 因子。

## 1. 结论和记号

设 $B_h$ 为 $p$ 阶实对称矩阵，$1\le h\le d$，$B(z)=\sum_h z_h B_h$，假定
$$
 \|B(z)\|_F\le\|z\|_2,\qquad N=\sum_h B_h^2\preceq b I_p,\qquad b\ge1 .
$$
实向量上的第一条对复向量也成立。令 $G$ 为 $p\times m$ 独立标准实高斯或标准复高斯矩阵，复情形实部和虚部的单项方差各为 $1/2$。令 $L_G z=B(z)G$，$M=(\operatorname{tr}B_i B_j)_{i,j=1}^d\preceq I_d$。对每个正整数 $s$ 置
$$
 r=2s+2,\qquad a_r=2b+r\sqrt b,\qquad
 D_s=r+a_r+2\sqrt{(m+r)a_r}.
$$
则有
$$
 \mathbb E\operatorname{tr}(L_G^*L_G-mM)^{2s}\le d D_s^{2s}.             \tag{1}
$$
特别地，若 $0<\delta\le1$ 且 $m\ge256\delta^{-2}(b+r^2)$，则
$$
 \boxed{\quad
 \Pr\!\left\{\exists z\in\mathbb C^d:
    \left|\frac1m\|B(z)G\|_F^2-\|B(z)\|_F^2\right|>\delta\|z\|^2\right\}
 \le d e^{-2s} .\quad}                                                 \tag{2}
$$
原来的 $M$ 可以奇异。固定失败概率和 $\delta$ 后，所需 $m=O_\delta(b+\log^2(4d))$。对复设计不只控制实部的 Gram 矩阵。

## 2. 两个不同槽为何只需付 $b$

以下所有有限维 Hilbert 空间均复化，星号表示共轭转置。先证明一个一般引理。设 $K$ 自伴，作用于 $\mathcal P\otimes\mathcal I$，并满足
$$
 \|K\|\le b,\qquad \operatorname{Tr}_{\mathcal P}(K^2)\preceq b I_{\mathcal I}.       \tag{3}
$$
偏迹不除以维数。令 $K_{01},K_{02}$ 分别作用在公共槽 $\mathcal P$ 和两个不同的 $\mathcal I$ 槽上，则
$$
 \|K_{01}K_{02}\|\le b .                                              \tag{4}
$$

在 $\mathcal P$ 的基上把 $K$ 写成块矩阵 $[H_{uv}]$，各块作用于 $\mathcal I$。记 $C_v=(H_{uv})_u$ 为第 $v$ 个块列，$R_v=(H_{vw})_w$ 为第 $v$ 个块行。把输入顺序排成 $\mathcal I_1\otimes(\mathcal P\otimes\mathcal I_2)$，输出顺序排成 $(\mathcal P\otimes\mathcal I_1)\otimes\mathcal I_2$，乘积就是
$$
 \sum_v C_v\otimes R_v .
$$
先以列算子把输入送至所有 $(C_v\otimes I)$ 的直和，再以行算子用 $(I\otimes R_v)$ 收缩求和。二者范数平方分别为 $\|\sum C_v^* C_v\|$、$\|\sum R_vR_v^*\|$。由 $K=K^*$，两者均等于 $\|\operatorname{Tr}_{\mathcal P}(K^2)\|$，证得 (4)。输入、输出的置换不影响范数。

允许在公共槽和每个单独槽各附带一份同维列标签空间。若 $P_i$ 是 $K_{0i}$ 张乘公共列标签与第 $i$ 个列标签的交换，则 $P_i$ 自伴，$\|P_i\|\le b$。列标签交换与全部 $K_{0j}$ 对易，故 $i\ne j$ 时 $\|P_iP_j\|\le b$，无需不同交换彼此对易。没有附加标签时也适用。

对 $q\ge1$，先在**未对称化**的张量积上计算。定义 $Wv=(P_i v)_{i=1}^q$，则 $WW^*$ 是块矩阵 $[P_iP_j]_{i,j}$。由对角块范数至多 $b^2$，其余至多 $b$，块行列和界给
$$
 \left\|\sum_iP_i^2\right\|=\|W^*W\|=\|WW^*\|\le b^2+(q-1)b .
$$
于是
$$
 \boxed{\quad
 \left\|\sum_{i=1}^q P_i\right\|^2
 \le b^2+(q^2-1)b,\qquad
 \left\|\sum_{i=1}^q P_i\right\|\le b+q\sqrt b .
 \quad}                                                               \tag{5}
$$
各个 $P_i$ 不必保持对称子空间，和式保持该空间。因此先在环境空间证 (5)，再限制即可。$q=0$ 时和为空。

## 3. 单列系数与两个单槽算子

设 $\mathcal E=\mathbb C^d$、$\mathcal P=\mathbb C^p$、$\mathcal I=\mathbb C^p$，后两个分别代表输出行、输入行。令 $T_i:\mathcal E\to\mathcal P$ 为 $T_i z=B(z)e_i$。则
$$
 \sum_i T_i^*T_i=M,\qquad \sum_i T_i T_i^*=N.
$$
另一个关键关系是，对 $w\in\mathcal I$，$T(w)=\sum_i w_iT_i$ 的第 $h$ 列为 $B_h w$，从而
$$
 \|T(w)\|_F^2=\sum_h\|B_h w\|^2=w^*Nw\le b\|w\|^2 .                 \tag{6}
$$
这里使用实对称性。

第一单槽算子 $J$ 作用于 $\mathcal E\otimes\mathcal I$，关于输入行指标的块为 $J_{ij}=T_j^*T_i$。对 $v=(v_i)_i$，
$$
 |\langle v,Jv\rangle|
 =\left|\sum_{ij}\langle T_jv_i,T_iv_j\rangle\right|
 \le\sum_{ij}\|T_jv_i\|^2\le\|v\|^2 .
$$
故 $\|J\|\le1$。第二单槽算子 $K$ 作用于 $\mathcal P\otimes\mathcal I$，块为 $K_{ji}=T_iT_j^*$。用同一计算把 $T_i$ 换成 $T_i^*$，得 $\|K\|\le b$。其平方关于公共输出行的偏迹为
$$
 [\operatorname{Tr}_{\mathcal P} K^2]_{ji}
   =\sum_l\operatorname{tr}(T_lT_j^*T_iT_l^*)
   =\operatorname{tr}(T_j^*T_i M).
$$
因此其在 $w$ 上的二次型为 $\operatorname{tr}(T(w)^*T(w)M)\le\|T(w)\|_F^2\le b\|w\|^2$，满足 (3)。若直接改取整个附加列标签空间的偏迹，会多付列数，此处先把交换独立提取是必要的。


## 4. 由高斯多项式得到设计的矩界

### 4.1 升降算子约定

将所有独立实标准高斯变量的线性空间复化，记为 $\mathcal K$。第 $q$ 阶标准正交 Hermite 多项式空间与 $\operatorname{Sym}^q(\mathcal K)$ 等距。具体地，多重指标 $\alpha$ 对应归一化的对称张量，占据数为 $\alpha_i$。记产生算子 $c^*(u)$ 对 $u$ 线性，湮灭算子 $c(u)$ 为其伴随，对 $u$ 共轭线性。对实标准基向量 $e_i$，前者将 $\alpha$ 升至 $\alpha+e_i$ 并乘 $\sqrt{\alpha_i+1}$，后者降至 $\alpha-e_i$ 并乘 $\sqrt{\alpha_i}$。实变量乘法即两者之和。由此直接得到
$$
 c(u)c^*(v)-c^*(v)c(u)=\langle u,v\rangle I,\qquad
 c^*(v)c(u)\big|_q=\sum_{\ell=1}^q (|v\rangle\langle u|)_\ell .
$$
第二式按第 $\ell$ 个张量槽作用后求和。仅在有限阶多项式上使用这些恒等式，无需处理无界算子的闭包。

实高斯时取 $u_{ia}=v_{ia}=e_{ia}$。复高斯时把 $G_{ia}$ 写成两个实标准高斯的 $(g_{ia}+i g'_{ia})/\sqrt2$，并令
$$
 u_{ia}=(e_{ia}+i e'_{ia})/\sqrt2,\qquad v_{ia}=\bar u_{ia}.
$$
两族各自正交归一。于是 $G_{ia}$ 的乘法算子为 $c^*(u_{ia})+c(v_{ia})$。特别地，取伴随时复数被共轭，得到的就是 $\bar G_{ia}$ 的乘法，不会漏掉 $G$ 的实部和虚部之间的交叉项。

### 4.2 计算两个乘积

令 $\mathcal A=\mathbb C^m$ 为列标签空间，$R_{ia}z=T_i z\otimes e_a\in\mathcal P\otimes\mathcal A$。在向量值 Hermite 多项式上，$L_G$ 的乘法算子写为 $\mathscr L=\mathscr C+\mathscr A$，
$$
 \mathscr C=\sum_{ia}R_{ia}\otimes c^*(u_{ia}),\qquad
 \mathscr A=\sum_{ia}R_{ia}\otimes c(v_{ia}).
$$
$\mathscr C$ 升一阶，$\mathscr A$ 降一阶。由交换关系，
$$
 \begin{aligned}
 \mathscr C^*\mathscr C
 &=mM\otimes I+
   \sum_{ija} T_i^*T_j\otimes c^*(u_{ja})c(u_{ia}),\\
 \mathscr A\mathscr A^*
 &=N\otimes I_{\mathcal A}\otimes I+
   \sum_{ijac} T_iT_j^*\otimes |e_a\rangle\langle e_c|
                       \otimes c^*(v_{jc})c(v_{ia}).
 \end{aligned}                                                       \tag{7}
$$
第一式在第 $q$ 阶的修正项是 $q$ 个 $J$ 的和，列标签保持不变。第二式的单槽从输入行 $i$、列 $a$ 到行 $j$、列 $c$，同时把公共输出列从 $c$ 换到 $a$，故正是 $K$ 张乘列交换。复情形修正项只在相应的 $u$ 或 $v$ 槽子空间上非零，可对其正交补取零，等价于多乘一个槽投影，乘积界不变。由 (5) 得
$$
 \|(\mathscr C^*\mathscr C-mM)|_q\|\le q,\quad
 \|\mathscr C|_q\|^2\le m+q,\quad
 \|(\mathscr A\mathscr A^*)|_q\|\le2b+q\sqrt b .
$$
上式最后一项给 $\|\mathscr A|_{q+1}\|^2\le2b+q\sqrt b$，在零阶 $\mathscr A=0$。这核对了阶数平移的方向。

### 4.3 取矩

乘法算子 $\mathscr W=\mathscr L^*\mathscr L-mM$ 对应 $W=L_G^*L_G-mM$。它的四个部分为
$$
 (\mathscr C^*\mathscr C-mM),\quad \mathscr A^*\mathscr A,\quad
 \mathscr C^*\mathscr A,\quad \mathscr A^*\mathscr C .
$$
在输入总阶不超过 $2s$ 的空间上，这四项的算子范数分别至多 $r,a_r,\sqrt{(m+r)a_r},\sqrt{(m+r)a_r}$，其中 $r=2s+2$ 覆盖中间升阶。固定的升降次序把不同输入阶送到不同输出阶，故每一项分别取各阶范数的最大值即可。$\mathscr W$ 每次最多升两阶。从零阶的常向量 $e_j$ 出发连用 $s$ 次，
$$
 \mathbb E\operatorname{tr}W^{2s}=\sum_{j=1}^d\mathbb E\|W^s e_j\|^2
 \le d D_s^{2s}.
$$
这证明 (1)。由 $a_r\le3(b+r^2)$、$r\le b+r^2$ 可知，若 $m\ge256\delta^{-2}(b+r^2)$，则
$$
 D_s/m\le4\delta^2/256+2\delta\sqrt{3(1+1/256)/256}<\delta/e .
$$
使用 $\|W\|^{2s}\le\operatorname{tr}W^{2s}$ 及 Markov 即得 (2)。

## 5. 另一处对数也可消除，低负载主块的拒绝概率

只用设计矩界 (2) 还不够。原来的拒绝概率估计 $4p e^{-cn/(\tau^2 b)}$ 在 $b$ 为 $n$ 的固定小倍数时没有给出 $O(1/n)$。现直接控制 $Y=B(g)$，$g\in\mathbb R^d$ 为独立标准实高斯。

用相同的 Hermite 多项式空间令 $\mathscr D=\sum_h B_h\otimes c^*(e_h)$，则 $Y$ 的乘法算子为 $\mathscr D+\mathscr D^*$。$\mathscr D^*\mathscr D$ 的零次项为 $N$，修正项为 $q$ 个单槽算子 $\widetilde K$ 之和，其第 $j,i$ 块是 $B_i B_j$。由第 3 节相同的二次型估计，$\|\widetilde K\|\le b$，而
$$
 [\operatorname{Tr}_{\mathcal P}\widetilde K^2]_{ji}
   =\operatorname{tr}(B_j B_i N),\qquad
 \operatorname{tr}(B(w)^*B(w)N)\le b\|B(w)\|_F^2\le b\|w\|^2 .
$$
所以 (5) 再次适用，得到 $\|\mathscr D|_q\|^2\le2b+q\sqrt b$。在不超过 $s$ 阶的输入上，乘法算子范数至多 $2\sqrt{2b+s\sqrt b}$。第一次作用于所有零阶基向量的平方范数和正好为 $\sum_h\|B_h\|_F^2\le d$。其余 $s-1$ 次再取统一上界，得
$$
 \mathbb E\operatorname{tr}Y^{2s}\le d\, [4(2b+s\sqrt b)]^{s-1},
 \qquad
 \Pr\{\|Y\|>2e\sqrt{2b+s\sqrt b}\}\le d e^{-2s}.                     \tag{8}
$$
这个界在 $p>d$ 时也不需要改成 $p$ 倍。实部和虚部分别用 (8) 再取并集，可控制 $B(g+ig')$ 的算子范数。这里与第 4 节有区别，此处只估计复矩阵范数的上界，三角不等式足够。

若 $n\ge C\sqrt d$，$s=\lceil\log(4dn)\rceil$，则 $s\le 1+\log(4n^3)$，$s^2=O(n)$。取 $b=\max\{1,c_0 n\}$ 并令 $\tau$ 为充分小的绝对常数，则
$$
 \Pr\{\|\tau B(g+ig')/\sqrt n\|>1/32\}\le 2 d e^{-2s}\le1/n .
$$
常数 $1/32$ 可换成任一固定正数。这一步用于实际接受事件，应在未经真值白化的系数上使用。白化后的系数另用于第 4 节的设计界。


## 6. 代回两条风险转移

**从协方差样本估计平移规则。** 在 [universal-A.md](universal-A.md) 中，$m=\lfloor n/4\rfloor$，高负载子空间维数 $s_H\le m/4096$，低块参数 $b=\max(1,8192d/m)$。用本稿 (2) 代替该稿原式 (4)，取 $\delta=1/100$ 及 $s=\lceil 4\log(4d)\rceil$。对 $m$ 和 $m-s_H$ 列都适用，后一种仍可条件于高行使用，因为右零空间上的列压缩保留标准复高斯分布。由 $\log^2(4d)\lesssim\sqrt d$，只需 $n\ge C\sqrt d$ 即可满足门槛。低块映射未必正交归一，但 (2) 只用收缩假设，故不会引入最小重数条件。余下高块最小奇异值估计、两个协方差的全锥延拓及方差界不变。

**从平移观测估计协方差规则。** 在 [comparison.md](comparison.md) 第 3 节，将低块阈值改成 $n/C_0$ 并取 $C_0$ 为足够大的绝对常数，则高块维数至多 $C_0 d/n$。对 $n\ge C\sqrt d$，高块维数可按要求压到 $c_0n$。低块的平方和界在白化并除以二之后仍成立，取 $m=\lceil n/2\rceil$，用本稿 (2) 得 [kernel.md](kernel.md) 式 (2) 的好集合概率至少一半。由 $M\preceq I$ 可取设计上界 $\sqrt{2m}$。对实际拒绝事件按第 5 节控制，无须限制 $n/d$。高块与跨块的其余条件保持不变。因此两方向合并后，
$$
 n\ge C\sqrt d
 \quad\Longrightarrow\quad
 \mathcal M_S\le\mathcal G_{128}\lesssim\eta^{-2}\mathcal M_S.
$$
对两把完整同差尺使用同一平移风险即可比较。

**所有样本量。** 由 [audit-comparison.md](audit-comparison.md) 第 4 节的小样本界，当 $n<C\sqrt d$ 时，有序风险比 $\lesssim1+nQr^2/d\lesssim1+Qr^2/\sqrt d$。故对任意固定 $C_1$，
$$
 Qr^2\le C_1\sqrt d
 \quad\Longrightarrow\quad
 \sup_{n\ge1}\mathcal R\lesssim_{C_1}\eta^{-2} .
$$
尤其 $d=j^8,\ Q=j^4,\ a=0,\ r=1$ 时，这次已经覆盖全部正整数 $n$，包括 $n$ 随 $j$ 任意变化。原来基于 $\sqrt{d\log(4d)}$ 门槛的保留意见需在文稿中同步更新。预算大于这一范围或希望在谱退化时把 $\eta^{-2}$ 改进至 $\eta^{-3/2}$，还要另行证明。

## 7. 与同期短稿及小规模计算的核对

我先独立推导前五节，再检查 [chaos.md](chaos.md)（SHA-256 前缀 C788EF5F7CB13E2C）。该稿式 (1) 至 (7) 与上述推导一致。式 (4) 中采用与本文相反的槽乘积次序，两者互为伴随。建议补上第 5 节中非固定失败概率的选阶方式，则 $n>4d$ 时也可直接走同一论证。数学推导不包含对短稿所引文献的优先权核查。

另用有限阶 Hermite 占据数基直接组装产生矩阵。取 $(p,d)=(1,1),(2,3),(3,4),(3,6)$，每组分别用对称矩阵单位正交基的前 $d$ 项和随机对称收缩族，$m=1,2$，$q=0,1,2$，合计 48 组。核对 $\|\operatorname{Tr}_{\mathcal P}K^2\|,\|K_{01}K_{02}\|\le b$、(7) 的升降矩阵范数界，以及 $q=1$ 时从矩阵乘法得到的两个修正块与手工组装的槽矩阵。最后一项最大算子范数误差 $5.66\times10^{-16}$。组装只需活跃标签，复情形另一类标签上的作用为零。有限计算只检验指标方向和归一化，不替代理论证明。

