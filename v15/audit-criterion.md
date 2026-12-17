# 预备投影、矩阵比较与形状截断的独立审查

2026 年 12 月 17 日。核对文本为 [criterion.md](criterion.md)、[matrix-ball.md](matrix-ball.md)、[shape.md](shape.md)，SHA256 前 12 位依次为 8545E8CC2344、074BFC6377E1、898F00A99998。审查以 [Schur 核谱](schur-kernel.md) 和 [支撑公式](schur-support.md) 为上游引理，独立核对它们之后的参数传递、导数和误差界。

**结论。** 认可判据 (3)。两次预备投影都成立，B 端的 Frobenius 半径还可减半。矩阵比较两条引理与形状截断的输入、输出一致。未发现阻碍这三个文件拼接的漏洞。判据仍要求 A 端预先存在合适的 $H$，没有推出全部完整尺都满足该判据。

下面另给三个可选改进。第 2 节用级数极限去掉正向比较的指数余项。第 3 节给逆向导数界的复样本证明。第 4 节直接把预备估计的失败率做到 $O(1/n)$，包括 $n>d$。这些改进均非原结论成立的必要条件。

## 1. 形状引理需要哪些条件

记 $n$ 为比较尺度，$m=\lfloor n/32\rfloor$，$A_*,B_*$ 为形状引理中的两项固定半径上界，$L$ 为导数权。行数筛选要求整函数及
$$
 \sqrt{k!}\|F_k(X)\|\le D(t\sqrt n)^k ,
$$
列数筛选要求在 $\|Z\|<10A_*$ 内全纯、长于 $2n$ 行的块消失，且
$$
 \sqrt{k!}\|\Pi_\xi F_k(X)\|\le Dt^k
       \big[\prod_i(n)^{\uparrow \xi_i}\big]^{1/2}.
$$
两者均须 $\|X\|\le A_*,\ \|X\|_F^2\le B_*n$，$t$ 依赖 $A_*,B_*,L$ 取得足够小。$D$ 可随真值变。下文的规则计算不读取 $D$。

重算 [shape.md](shape.md) §2–4 中的常数传递。$h$ 个筛选槽中取 $a$ 个自由槽，固定槽数 $l=h-a$，总阶 $k=l+j$，其余 $j-a$ 个自由槽来自函数在移动点的导数。组合因子为 $\binom ha\binom kh$，连同 $|c_\lambda|\le2^h$ 总计至多 $8^k$。非空支撑有 $h>m$ 且 $nr(\lambda)\le nh/(m+1)\le32k$。固定槽上的分拆 $\mu\subseteq\lambda$，故即使删去很多格子，Durfee 正方形也不能增大。

在列数筛选的整项投影后，若最终自由槽宽度 $\nu_1\le m$，初始行型 $\xi$ 参与 $\mu,\nu$ 的分枝，则 $\xi$ 被 $\mu+\nu$ 支配，$\ell(\mu)\le2n$。由离散凸性及 $4n-i+1\ge n+m$ 对 $i\le2n$ 成立，
$$
 \prod_i(n)^{\uparrow\xi_i}
 \le(n+m)^j\prod_i(n+m)^{\uparrow\mu_i}
 \le(n+m)^j(4n)_\mu .
$$
$4n$ 只用于钩内容估计。由 $j!/k!\le1/l!$，这个阶乘正好与 $(4n)_\mu f^\mu/l!=s_\mu(I_{4n})$ 对上。行数筛选则用 $n^lf^\mu/l!\le e^{2nr(\lambda)}$。两条路线里，$s_\mu(X^*X)$ 的指数成本至多 $e^{C_{A_*}B_*nr(\lambda)}$ 乘 $C_{A_*}^l$。这说明同时给出两个半径的必要性。所有非零误差项都可按 $D(Ct)^k$ 求和，从 $k>m$ 开始，取 $t$ 小得到指数衰减。这里投影到 $\nu_1\le m$ 是对整个平移后多项式所作，未对单个求和项擅自添加宽度假设。

列数截断只需零点至多 $mp$ 阶的导数，$\|X\|\le A_*$ 时 $\|Z-X\|<9A_*$ 内可由 $X$ 处 Taylor 展开覆盖零点邻域，满足逐次传递所需的全纯范围。行数截断可能有无穷次数，下节给出直接的绝对可和估计。

## 2. 从协方差样本取得平移规则

用 $C_{\rm base}$ 表示已知对称基点，避免与判据的 $C_0$ 混淆。真实协方差为 $\Sigma=C_{\rm base}+X\succ0$，$\|\Sigma\|\le3$。不要求 $C_{\rm base}$ 正定。

对 $F(W)=\mathbb E f(U(\operatorname{sym}W)+\sigma g/\sqrt n)$，固定真值及目标 $v$，记 $D^2=\mathbb E\|f(Y)-v\|^2$。正阶导数对常数 $v$ 为零，实 Hermite 正交和 $\|U\circ\operatorname{sym}\|\le1$ 给
$$
 \sum_{k\ge1} k!(\sigma^2/n)^k\|F_k(X)\|^2\le D^2 .
$$
因此行数筛选可取 $t=1/\sigma,L=200$，再令 $\sigma$ 足够大，特别取 $\sigma^2>2L$。形状引理的余项用在 $PF-F$，原函数正阶项再用上式，得到
$$
 \|(PF)(X)-F(X)\|\le D e^{-cn},\qquad
 \sum_{k\ge1} k!(L/n)^k\|(PF)_k(X)\|^2\le C D^2.                \tag{A}
$$

若 $N\in[n/4,n]$ 为实际样本数，保留 $2s$ 列，$s=\lfloor N/2\rfloor$。由 $s-m+1\ge n/8-n/32=3n/32$ 得 $9/(s-m+1)\le96/n$，且大 $n$ 时 $s\ge m$。先在全矩阵上平移 $M-C_{\rm base}$ 并作白化合同，再限制到实对称矩阵。平移和左右乘保留行数，白化的每个张量槽至多放大三倍。用 [核谱稿](schur-kernel.md) 式 (11) 的全矩阵压缩界，方差权为 $j![9/(s-m+1)]^j$，与 (A) 兼容。此处用全矩阵范数，没有误把一般坐标投影当成保秩映射。无偏估计可固定在正定锥的单位点构造，$C_{\rm base}$ 即使奇异也只进入多项式系数。

### 可选加强，正向也能去掉加法余项

把 $PF$ 在零点的第 $k$ 个同次项记为 $p_k$，用同一批数据对 $p_k(M-C_{\rm base})$ 构造无偏估计 $\widehat p_k$。在第 $k=j+l$ 项，平移到 $X$ 后的 $j$ 次系数满足
$$
 \sqrt{j!(L/n)^j}\,\|(p_k)_j(X)\|
 \le\|f\|_\infty(\sqrt{2L}/\sigma)^j
                (\sqrt{2n}\|X\|_F/\sigma)^l/\sqrt{l!}.            \tag{B}
$$
由原点 Hermite 界、正交投影收缩和 $\binom{k}j\le2^k$ 即得。$j=0$ 同样成立，控制均值。对每个固定 $n$，右边对全部 $j,l\ge0$ 双重求和有限，因 $j$ 方向几何可和，$l$ 方向有阶乘，$\|X\|_F\le\sqrt{B_*n}$。结合上述方差权，有
$$
 \sum_k\ \sup_X\|\widehat p_k\|_{L^2(\mathbb P_{\Sigma})}<\infty .
$$
因此定义单一规则 $\widehat f_\infty$ 为 $\sum_k\widehat p_k$ 在绝对收敛处的和，其余处取零。逐项是固定基点的 Borel 多项式统计量，故该规则 Borel。对任一真值，Tonelli 保证绝对收敛概率为一，且部分和在 $L^2$ 收敛。独立预备样本给出的基点与输入规则也可以作为可测参数一起带入。

对有限部分和先用联合多项式的方差界，再由 (B) 在加权导数范数下取极限，得到
$$
 \mathbb E\widehat f_\infty=(PF)(X),\qquad
 \operatorname{Var}\widehat f_\infty\le C D^2 .
$$
最后 $\|F(X)-v\|\le D$，结合 (A) 可得 $\mathbb E\|\widehat f_\infty-v\|^2\le C'D^2$。这只改进去掉加法余项，未把乘法常数降为一。原稿要求有限截断时保留原证明即可。

## 3. 从平移观测取得协方差规则

原稿证明核对如下。$V=I+\alpha X$，$\|V^{-1}\|\le2$。白化合同在对称矩阵的分拆块内作用。$\rho$ 块的第 $k$ 次系数平方范数至多
$$
 D^2(2\alpha)^{2k}
 \frac{1}{k!}\prod_{i=1}^{\ell(\rho)}
       ((n-i+1)/2)^{\uparrow\rho_i},
$$
长于 $n$ 行时为零。等距嵌入到全矩阵对应在输入上先取对称部分。对角酉作用下若与 $\xi$ 块有重叠，Littlewood–Richardson 系数 $c_{\xi,\xi}^{2\rho}>0$，故 $\xi\subseteq 2\rho$ 且 $2\rho$ 被 $2\xi$ 支配。于是 $\ell(\xi)\le n$，$\prod_i(n)^{\uparrow\rho_i}\le\prod_i(n)^{\uparrow\xi_i}$。对至多 $2^k$ 个 $\rho$ 作三角不等式，得到列数模型所需的 $t=4\alpha$ 以及比所要求的 $2n$ 更强的行数上界。

取 $L=\max(1,\sigma^2)$，再取 $\alpha$ 足够小并满足 $10A_*\alpha<1/4$，实高斯密度的全纯延拓满足规定球域。先截断后与 $U$ 复合，这一步只需范数收缩。设 $P F$ 为宽度截断后多项式，$G=PF\circ U$。对 $x+\sigma g/\sqrt n$ 作独立虚高斯平均，系数由
$$
 \mathbb E_{g'} e^{t^\top(g+i g')}=e^{t^\top g-t^\top t/2}
$$
的逐次比较变成实 Hermite 系数。故均值为 $G(x)$，方差权恰为 $j!(\sigma^2/n)^j$。取实部时方差不增加。偏差用 $\|F(X)-v\|\le D$ 和形状稿 (4)，可得矩阵比较式 (2)。

### 可选的逆向短证，直接使用复样本的整矩阵核

也可完全绕过这一步的对角群分枝。取 $s=\lceil n/2\rceil$，若 $n$ 为奇数则声明规则忽略多出的一列。将实样本的每一对合并为 $y_a=(u_a+i v_a)/\sqrt2$。对全矩阵 $W$ 定义
$$
 l_W(y)=\det(I+W)^{-s}
 \exp\left\{\sum_{a=1}^s y_a^*(I-(I+W)^{-1})y_a\right\}.
$$
在实对称 $W$ 上这正是 $2s$ 个实样本的似然比。$\|W\|<1/4$ 时密度积分全纯，且
$$
 \mathbb E_0 l_W\overline{l_H}=\det(I-H^*W)^{-s}.
$$
用 $(I+H^*)\big[(I+W)^{-1}+(I+H^*)^{-1}-I\big] (I+W)=I-H^*W$ 和复高斯积分即可。取 $F_{\rm pair}(M)=\mathbb E_0[f\,l_{\alpha M}]$，实对称 $M$ 上仍等于目标均值。若要所有实矩阵上取实值，可再将 $F_{\rm pair}(M)$ 和 $\overline{F_{\rm pair}(\overline M)}$ 做平均。

真点 $X$ 白化后，增量为 $W=\alpha V^{-1/2}(M-X)V^{-1/2}$。由于显式密度可直接重写，同一个全矩阵延拓在各真值处均有该局部核。左右乘保留分拆块，故由整矩阵谱
$$
 \sqrt{k!}\|\Pi_\xi (F_{\rm pair})_k(X)\|
 \le D(2\alpha)^k\sqrt{(s)_\xi}
 \le D(2\alpha)^k\left[\prod_i(n)^{\uparrow\xi_i}\right]^{1/2},
$$
且长于 $s$ 行的块为零。可取 $t=2\alpha$。这一证明是对同一实验另选全矩阵延拓，没有断言两种延拓在非对称点相等。

## 4. 预备样本和两次投影

下文恢复判据的 $C_0\ge1$，写 $c_h=(2-\mathbf1_{h=0})m_h$，$\delta_h=t_h-\mathbf1_{h=0}$。以 $N_0=\lfloor n/2\rfloor$ 为预备样本数，$n\ge2$ 时 $N_0\ge n/3$。在 A 尺上记 $\Sigma=T_{AA}$。单样本坐标估计误差为
$$
 Z_h^0=Y^\top V_hY-\operatorname{tr}(\Sigma V_h).
$$
因 $V_h$ 正交归一，$\|\Sigma\|\le2$，对任意实 $a$ 有
$$
 \operatorname{Var}\sum_h a_hZ_h^0
 =2\|\Sigma^{1/2}(\sum_h a_h V_h)\Sigma^{1/2}\|_F^2
 \le8\|a\|_2^2.
$$
这也覆盖 $h=0$，正滞后的两个方向已计入 $c_h$。

### 4.1 完整位移算子范数

令 $S_I=\sum_{h\in I}1/m_h$，$x'=(\widehat x_I,x_J)$。$E(x'-x)$ 的 $2d$ 阶循环嵌入的每个特征值为某个中心化二次型的样本均值，原始滞后系数为 $1$ 或 $2\cos(\pi k h/d)$。换成规范坐标后系数平方和至多 $2 S_I$，再白化的 Frobenius 范数至多 $2\sqrt{2S_I}$。实标准正态平方的矩母函数给，除去概率 $4d e^{-u}$，
$$
 \|E(x'-x)\|\le4\sqrt{2S_I}\big(\sqrt{u/N_0}+u/N_0\big).       \tag{C}
$$

原稿 $n\le d$ 时取 $u=5\log(4d)$ 足够。另可统一取 $u=\log(4dn)$。$n\le d^2$ 时 $u\le3\log(4d)$，用判据 (1) 和 $n\ge\log(4d)$。$n>d^2$ 时用 $S_I\le d<\sqrt n$ 和 $u\le C\sqrt n$。两段均有 $u/N_0\lesssim1$ 及 $S_Iu/N_0\lesssim C_0$，故 (C) 给 $\|E(x')\|\le K$，失败率至多 $1/n$。这样不必对 $n>d$ 另调 v14 主定理。

### 4.2 A 上的投影

令 $P=\{h\in I:m_h(H)>C_0 n\}$，$r_h=m_h(H)/m_h$，$Z_h=\sqrt{r_h}Z_h^0$ 只计 $P$。在 $H$ 上不同滞后的指示阵仍正交，因此投影前的误差平方精确为
$$
 \|D_H(\widehat x_P)-D_H(x)\|_F^2
 =\|\bar Z\|^2+\sum_{h\notin P}(2-\mathbf1_{h=0})m_h(H)\delta_h^2.
$$
对 $J$ 用 $m_h(H)\le m_h\le C_0 n$，对 $I\setminus P$ 用定义，第二项至多 $2C_0 n\sum_h\delta_h^2\le2C_0 n$。末步由完整位移第一列平方和至多一。

设 $V_Z=\operatorname{Cov}Z$。由 $r_h\le1$ 及 (2)，$\|V_Z\|\le8$，$\operatorname{tr}V_Z\le8C_0 n^2$。对 $\sum_i b_i(g_i^2-1)$，四阶矩为 $12(\sum_i b_i^2)^2+48\sum_i b_i^4$，至多二阶矩平方的 15 倍。因此 Cauchy–Schwarz 给 $\mathbb E\|Z\|^4\le15(\operatorname{tr}V_Z)^2$。样本间独立且中心化，直接展开得
$$
 \mathbb E\|\bar Z\|^2=\operatorname{tr}V_Z/N_0,\qquad
 \operatorname{Var}\|\bar Z\|^2=
 \frac{\operatorname{Var}\|Z\|^2}{N_0^3}
 +\frac{2(N_0-1)}{N_0^3}\operatorname{tr}(V_Z^2).
$$
第二项用 $\operatorname{tr}(V_Z^2)\le8\operatorname{tr}V_Z$。均值至多 $24C_0 n$，方差 $O(C_0^2 n)$，故 $\|\bar Z\|^2\le25C_0 n$ 的失败率 $O(1/n)$。不需要同一样本中的各滞后独立。

对任意闭凸集的 Frobenius 投影 $\Pi$ 和集内 $T$，$\|\Pi Z-T\|_F\le\|Z-T\|_F$。真位移 $D_H(x)$ 是完整位移的主子阵，故在对称算子单位球内。于是
$$
 \|W_H\|\le1,\quad \|D_H(x)-W_H\|\le2,\quad
 \|D_H(x)-W_H\|_F^2\le27 C_0 n.                                \tag{D}
$$
增大 $K$ 至至少 $27C_0$ 即得判据 (4)。即使 $D_H(\widehat x_P)$ 的算子范数很大也不影响 (D)。

### 4.3 B 上的投影

$\|D_B(x')\|\le\|E(x')\|\le K$，故半径 $K$ 投影 $W_B$ 可直接使用同一个不增距性质。对 $\Delta=D_B(x')-W_B$ 有
$$
 \|\Delta\|_F\le\|D_B(x')-D_B(\widehat x_I)\|_F
 =\|D_B(x_J)\|_F\le\sqrt{2C_0 n},\qquad \|\Delta\|\le2K .       \tag{E}
$$
这比原稿的 $\|\Delta\|_F^2\le8C_0 n$ 强四倍。原稿用投影的最近点性质和三角不等式也正确。$D_B(x_J)$ 和 $D_B(\widehat x_I)$ 本身的算子范数在这里均未单独使用。

## 5. 固定预备样本后的顺序

可先固定 $\gamma_0=\min(1,\gamma)$。$J\ne\varnothing$ 时必有 $\gamma\le1$。对 $J$ 上的滞后，用 $H$ 子尺按自身重数归一的指示阵 $V_{H,h}$，写
$$
 (L_H M)_h=\sqrt{m_h/m_h(H)}\,\langle V_{H,h},M\rangle_F .
$$
正交性给 $\|L_H\|\le1/\sqrt{\gamma_0}$，且 $L_HD_H(x)=x_J$。

1. **先定半径。** A 的比较使用 $C_{\rm base}=I_H+W_H$，$X_H=D_H(x)-W_H$。由 (D) 可取 $A_*=2,B_*=K$。真实协方差为 $I_H+D_H(x)$，正定且谱至多二。即使投影后 $I_H+W_H$ 奇异，正向引理也不要求对此基点白化。剩余实际样本 $N_1=n-N_0\in[n/4,n]$。
2. **再定平移噪声。** 在正向引理用 $U=\sqrt{\gamma_0}L_H$，取 $\sigma_0$ 充分大。对输出平移变量作 $y\mapsto y/\sqrt{\gamma_0}+L_H W_H$，恰得 $x_J+\sigma g/\sqrt n$，$\sigma=\sigma_0/\sqrt{\gamma_0}$。实际是对依赖这个新变量的有界规则做替换。无需先生成分布完全相同的平移样本。
3. **最后定 $\alpha$。** 先保证 $\alpha K\le1/4$。则 $I_d+\alpha E(x')$ 是原模型的合法真值，$V=I_B+\alpha W_B\succeq3I_B/4$。白化后为 $I_B+2\alpha X$，$X=V^{-1/2}\Delta V^{-1/2}/2$。由 (E)
$$
 \|X\|\le4K/3,\qquad \|X\|_F^2\le8C_0 n/9 .
$$
   即使用原稿较松界，也可取 $A_*=2K,B_*=4C_0$。这两项固定上界不再依赖 $\alpha$。以这两个半径及 $L=\max(1,\sigma^2)$ 选逆向引理所需的小常数，要求引理参数 **$2\alpha$** 低于该阈值。没有互相依赖的选取。

写 $X=X_0+L_B x_J$，其中
$$
 L_By=V^{-1/2}D_B(y_J)V^{-1/2}/2,\qquad \|L_B\|_{2\to F}\le2/3.
$$
$X_0$ 仅用到已知的预备数据。对 $Y_J$ 作此仿射变换后，加独立对称矩阵高斯，按 Frobenius 正交坐标取协方差 $(\sigma^2/n)(I-L_B L_B^*)$。得到均值 $X$、协方差 $(\sigma^2/n)I$，所以逆向引理用恒等映射。这里没有把仿射变换冒充线性收缩，也不需要单独限制 $X_0$ 的算子范数。白化样本每列乘回 $V^{1/2}$ 后才输入 B 的原规则。

在好事件上预备样本固定，B 的风险界对每个合法 $x'$ 一致。设 B 的规则减中心后投影到半径 $\sqrt d$ 的球，目标 $v=\alpha E(x')$ 的范数至多 $\sqrt d/4$。先由逆向引理得到平移规则，投影并积分掉补充噪声，再由正向引理得到剩余 A 样本的规则。条件风险至多 $C\mathcal M_B+Cd e^{-cn}$。从头至尾基点、投影、已知仿射项及固定截断阶数均不使用真值。实际无需检验好事件。

令所得未缩放规则为 $Z$，最终输出位移为 $\Pi_{\sqrt d}(Z/\alpha)$。对真值位移有
$$
 \|\Pi_{\sqrt d}(Z/\alpha)-E(x)\|_F^2
 \le 2\alpha^{-2}\|Z-v\|^2+2\|E(x'-x)\|_F^2.
$$
这里只利用 $E(x)$ 在最终球内，即使 $E(x')$ 不在球内也成立。坏事件上左侧至多 $4d$。由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 和 $p\le d$，$\mathcal M_B\gtrsim d\min(1,d^2/(np^2))\ge d/n$。所以坏事件和有限截断的余项均可吸收。

## 6. 预备误差的匹配下界与边界情形

设 $\omega_h=(2-\mathbf1_{h=0})(d-h)$。预备估计风险
$$
 \mathbb E\|E(x'-x)\|_F^2
 \le \sum_{h\in I}\frac{8\omega_h}{N_0 c_h}
 \le24\sum_{h\in I}\frac{\omega_h}{n m_h}.
$$
下界取 $\epsilon=1/(32\sqrt{C_0})$，$h\in I$ 的幅度为 $\epsilon/\sqrt{n m_h}$，其余为零。每个循环特征值的符号和系数平方和至多 $4\epsilon^2 C_0/\log(4d)$。故任一特征值绝对值超过 $1/2$ 的并集概率至多 $4d\,e^{-\log(4d)/(32\epsilon^2 C_0)}<1/16$。每个方向配对，好边比例至少 $7/8$。两端协方差支配 $I/2$，单列白化差的 Frobenius 范数至多 $4\sqrt2\epsilon/\sqrt n<1/2$。用 $x-\log(1+x)\le x^2$，$n$ 列相对熵至多 $16\epsilon^2$，总变差至多一半。每个好边两端平均判错率至少 $1/4$。按原滞后正交方向与中心差的内积符号判断，即使原估计器输出任意矩阵，每位错误也损失至少 $\omega_h\epsilon^2/(nm_h)$。因此
$$
 \mathcal M_B\ge(7/32)\epsilon^2\sum_{h\in I}\omega_h/(nm_h).
$$
这就覆盖余下的预备误差。

若 $J$ 为空，直接用预备估计及本节下界，不需对零维 $H$ 使用比较引理。$I$ 为空时 $x'=x$，两预备中心取零即可。形状引理要求 $n$ 超过只依赖固定常数的下限，小于此阈值时由中心估计和 $\mathcal M_B\gtrsim d/n$ 得 $\mathcal M_A/\mathcal M_B\lesssim n$，可并入判据常数。判据中的粗条件 $|H|\sum_{h\in I}1/m_h\lesssim n^2$ 仅替代 (2) 的加权和条件，仍须保留 $J$ 的代表比例。

## 7. 辅助数值检查

用 NumPy 2.4.4、种子 20261217 对 320 组 $12\le d\le30$ 的小矩阵检验投影和白化代数。取完整区间 A、反序 B、含两端点的随机 $H$，选 $J=\{h:m_h\le n,\ m_h(H)>0\}$。为实际触发裁剪，测试用 $K=1.2$、$\alpha=0.2/K$，生成算子范数至多一的真位移，调整预备值使 $\|E(x')\|\le K$。A 上 158 次、B 上 58 次触发非平凡投影。两次不增距不等式最大正偏差 $4.89\times10^{-15}$，读取 $J$ 的最大误差 $4.45\times10^{-16}$，白化再还原的最大算子误差 $1.13\times10^{-14}$。另逐项检查 $32\le n\le10^6$ 最小允许样本数对应的 $9n/(s-m+1)$，最大值约 $95.99936$。这些检验只涉及有限维代数和取整，统计风险结论取自上述证明。
