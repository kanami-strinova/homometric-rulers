# 由两种不同的分割得到全样本比较

2026 年 12 月 17 日。v14 后的主结果，研究草案，未作端到端形式化。新增工具为 [按分拆局部逼近](shape.md) 和 [小半径矩阵比较](matrix-ball.md)。这里不要求尺有任何预设布局，也不要求距离重数集中在给定频带。

## 1. 模型与结论

沿用 [v14](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 的实零均值高斯模型。$T_0$ 为主对角 1、第一副对角 $a$、其他为 0 的 $d$ 阶对称 Toeplitz 矩阵，$|a|\le1/2$。允许所有实对称正定 Toeplitz 矩阵 $T$，$\|T-T_0\|_{\rm op}\le r$，$0<r\le1$。$S\subseteq\{0,\ldots,d-1\}$ 含 $p$ 个点，要求各 $m_h=\#\{i:i,i+h\in S\}>0$。从 $n$ 份独立 $N(0,T_{SS})$ 样本估计 $T$，$\mathcal M_S$ 是全矩阵平方 Frobenius 损失的极小极大风险，允许任意估计器。令
$$
 c_h=(2-\mathbf1_{h=0})m_h,\quad x_h=\sqrt{c_h}(t_h-t_h^0),\quad
 E(x)=T-T_0,\quad D(x)=E(x)_{SS}=\sum_hx_h V_h .
$$
$V_h$ 为滞后指示矩阵除以 $\sqrt{c_h}$，Frobenius 正交归一。记 $\mathcal G_\sigma$ 为改观察 $x+\sigma g/\sqrt n$ 的极小极大风险，参数集与目标相同，$g$ 为标准实高斯。记 $\eta=(1-2|a|+r)/(1+r)$。

**定理。** 有绝对常数 $\sigma,C$，使
$$
 \begin{aligned}
 n\ge C\{(dr)^{2/5}+d^{1/3}\log^{2/3}(4d)+\log^2(4d)\}
 &\implies \mathcal M_S\lesssim\mathcal G_\sigma+dr^2/n,\\
 n\ge C\{r\sqrt p+\log^2(4d)\}
 &\implies \mathcal G_\sigma\lesssim\eta^{-2}\mathcal M_S .
 \end{aligned}                                                     \tag{1}
$$
特别在 $r=1$ 时，两方向的门槛分别为 $C d^{2/5}$ 和 $C(\sqrt p+\log^2(4d))$。余项由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 的 $\mathcal M_S\gtrsim d\min\{r^2,d^2/(np^2)\}\ge cdr^2/n$ 控制。用于同差对的比较时，可直接用分母尺的下界吸收分子处余项。

**推论。** 同点数同差对满足
$$
 \sup_{n\ge1}\frac{\mathcal M_A}{\mathcal M_B}
 \lesssim \eta^{-2}
    +\frac{p^2r^2}{d^2}\left[(dr)^{2/5}+r\sqrt p+
                   d^{1/3}\log^{2/3}(4d)+\log^2(4d)\right].          \tag{2}
$$
在两个门槛以上用共同的平移风险。其余情况用 v14 的小样本界 $1+np^2r^2/d^2$。特别是固定正半径时，只要 $p=O(d^{4/5})$，所有样本量的比值都有常数上界，改善了 v14 的 $O(d^{3/4})$。同一结论适用于 $p^2\le Qd,\ Q=O(d^{3/5})$ 的最大比值。

## 2. A 端按点分割

本节的 $S$ 代表 A。令
$$
 w_i=\sum_{j\in S}1/m_{|i-j|},\quad H=\{i:w_i>c n\},\quad L=S\setminus H .
$$
$c$ 为固定小常数，$\sum_iw_i=2d-1$，故 $k=|H|\le2d/(cn)$。令 $J$ 为在 $H$ 内保留至少一半代表的距离，$I$ 为其余距离。对 $J$ 不设重数上界。

### 2.1 在 H 端构造平移输入

分别取 $N=\lfloor n/3\rfloor$ 份预备样本与另外 $N$ 份独立样本。对
$P=\{h:m_h(H)>n/r^2\}$ 用第一批完整样本逐距离乘积平均，得到 $\widehat x_P$，其余坐标补零。记 $D_H(x)=E(x)_{HH}$。则
$$
 \sum_{h\in P}m_h(H)/m_h
 \le\frac{r^2}{n}\sum_{h\in P}m_h(H)
 \le \frac{r^2 k^2}n\lesssim d^2r^2/n^3\lesssim n^2.              \tag{3}
$$
这是五次方门槛的来源。其余部分 $\|D_H(x_{P^c})\|_F^2\le2n$，由完整位移第一列的平方和至多 $r^2$。把 $D_H(\widehat x_P)$ 投影到对称算子半径 $r$ 球得到 $W$，则
$$
 \|D_H(x)-W\|_{\rm op}\le2r,\qquad
 \Pr\{\|D_H(x)-W\|_F^2>C n\}\le C/n .                              \tag{4}
$$
具体地，令 $Z$ 为单样本中心化坐标估计在 $P$ 上乘权 $\sqrt{m_h(H)/m_h}$，其协方差 $V$ 满足 $\|V\|\le18,\ \operatorname{tr}V\lesssim n^2$。每个坐标是中心化高斯二次型，四阶矩由二阶矩平方的常数倍控制。由独立性，
$E\|\bar Z\|^2=\operatorname{tr}V/N=O(n)$，
$\operatorname{Var}\|\bar Z\|^2\le N^{-3}E\|Z\|^4+2N^{-2}\operatorname{tr}V^2=O(n)$。
切比雪夫不等式及投影不增距给出 (4)。这只使用了 [预备投影](criterion.md) 中关于 $H$ 的部分，无需该文对带外倒数和的假设。

第二批只读 $H$。在 [小半径矩阵比较](matrix-ball.md) 式 (1) 取已知基点 $(T_0)_{HH}+W$，信号为 $D_H(x)-W$。该引理不要求基点本身正定，真协方差正定且谱上界为三。用 $H$ 内的标准化滞后投影读取 $J$，再按 $\sqrt{m_h/m_h(H)}\le\sqrt2$ 放大。事先把读取映射除以 $\sqrt2$ 即为收缩，最后加回已知位移和补齐固定噪声。故可在 (4) 的好事件上替换任意以
$Y_J=x_J+\sigma_J g_J/\sqrt n$
为输入的有界决策，$\sigma_J$ 充分大且固定。目标与规则投影到半径 $r\sqrt d$ 球内时，坏事件和指数余项共计 $O(dr^2/n)$。预备样本绝不用于选择 $I,J$。

### 2.2 以 L 为输出端的矩形设计

令 $A_h=(V_h)_{L,S}$，$A(z)=\sum z_h A_h$。$A$ 是 Frobenius 收缩，且
$$
 \|A(z_I)\|_F^2\ge\|z_I\|^2/4,\qquad
 \left\|\sum A_h A_h^\top\right\|\le cn .
$$
每个 $I$ 中的正滞后至少一半的点对有一端在 $L$，只读 $L$ 行仍保留其一个有向代表。零滞后直接数点。第二式由非负矩阵行和得到，每个正滞后的相邻数至多二，故第 $i$ 行的贡献至多相应邻点数除以 $m_h$。同理输入端限制到列集 $D$ 后，$\|\sum (A_h)_{:,D}^\top (A_h)_{:,D}\|\le\max_{i\in D}w_i$。

第三批取 $2m$ 份独立样本，$m=\lfloor n/6\rfloor$。令 $G$ 为 $p\times m$ 标准复高斯辅助矩阵。断言有概率至少一半的共轭不变事件，其上
$$
 \|z\mapsto A(z)G\|\le C_1\sqrt m,\qquad
 \inf_{\|z_I\|=1}\|A(z_I)G\|_F\ge c_1\sqrt m.                      \tag{5}
$$

**矩形矩界。** 记输出、输入平方和范数上界为 $b_o,b_i$，均至少为 1。若 $l\asymp n$，$G_0$ 有 $l$ 列，$Z$ 是 $z\mapsto A(z)G_0$ 的 Gram 矩阵减 $l A^*A$，则以 $s=\lceil 8\log(4d)\rceil$ 有
$$
 E\operatorname{tr} Z^{2s}\le
 d\left[2s+u+2\sqrt{(l+2s+2)u}\right]^{2s},\quad
 u=2b_o+(2s+2)\sqrt{b_i}.                                          \tag{6}
$$
复核 [v14 双槽估计](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 第 2–4 节即可。具体地，$T_i z=A(z)e_i$ 满足 $\sum T_i^*T_i\preceq I$、$\sum T_iT_i^*\preceq b_o I$ 和 $(\operatorname{tr}T_i^*T_j)_{ij}\preceq b_i I$。单槽 $K_{ji}=T_iT_j^*$ 的范数至多 $b_o$，共享输出的两槽乘积至多 $b_i$。重复列标签只是酉交换。因而 $q$ 槽的和范数至多 $\sqrt{b_o^2+q^2b_i}$，湮灭项的平方界改为 $2b_o+q\sqrt{b_i}$。产生项的中心化平方界仍为 $q$。将 (7) 的有限阶界迭代 $s$ 次便是 (6)。

**分离极大列。** 取 $D_1=\{i:w_i>c'n^2/\log^2(4d)\}$，$D_0=S\setminus D_1$。令 $b=|D_1|$。由 $b\le2d\log^2(4d)/(c'n^2)$，(1) 第一行的门槛常数足够大时 $b\le m/4096$。按列写 $A(z)=[A_0(z),A_1(z)]$，按行写 $G=(G_0^\top,G_1^\top)^\top$。高斯网格估计给
$mI/2\preceq G_1 G_1^*\preceq2m I$
的概率至少 $7/8$。令 $Q$ 是 $G_1$ 右零空间的正交基，条件于 $G_1$，$G_0Q$ 为标准复高斯。对 $A_0$ 有 $b_o\le\max(1,cn),\ b_i\le\max(1,c'n^2/\log^2(4d))$。先固定 $\epsilon=10^{-3}$，再取 $c,c'$ 充分小，最后增大 (1) 的常数。由 (6) 和 Markov 不等式，对 $G_0,G_0Q$ 同时有
$$
 \left|l^{-1}\|A_0(z)G_*\|_F^2-\|A_0(z)\|_F^2\right|
 \le\epsilon\|z\|^2
$$
的概率至少 $7/8$，其中 $l$ 各为 $m,m-b$。空块按零处理。

上界由三角不等式。下界令 $\|z_I\|=1$，省略自变量，$v=\|AG\|_F/\sqrt m$。右乘 $Q$ 得 $\|A_0\|_F^2\le2v^2+\epsilon$，再由三角不等式和 $G_1$ 的最小奇异值，
$\|A_1\|_F^2\le4(v^2+\|A_0\|_F^2+\epsilon)$。
故 $1/4\le14v^2+9\epsilon$，证得 (5)。事件可取上述矩阵不等式的交，使用右零空间正交投影表达即与基选择无关。

### 2.3 消除 J 的干扰

用 [混合转移](forward-hybrid.md) 第 3 节，以下说明改动。第三批先加协方差 $2I-(T_0)_{SS}$ 的独立高斯并除以 $\sqrt2$，新协方差 $I+D(x)/2$ 的范数至多 $3/2$。在 (5) 的好事件上取 $z_I\mapsto A(z_I)G/2$ 的左伪逆 $R_G$，令 $H_G z_J=R_G A(z_J)G/2$，故 $\|R_G\|\lesssim1/\sqrt m,\ \|H_G\|\lesssim1$。

以 $M$ 表示任意环境协方差。对一致有限次数的多项式 $P_G$，构造 $\widetilde P(M)=E_+P_G(R_G[(M-I)G]_{L,:})$，其中 $E_+$ 是好事件条件平均。由于读取行是正交压缩，对称张量 $v$ 满足
$$
 E\|[W\mapsto (WG)_{L,:}]^{\otimes q}v\|^2
 \le E\|[W\mapsto WG]^{\otimes q}v\|^2=q!\langle v,K_q v\rangle.
$$
$K_q$ 是 $2m$ 列样本在单位协方差的似然 Gram 算子。故 [全锥延拓](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) 第 3 节的对偶范数证明和白化步骤不变，尤其左逆后只出现有界的 $H_G$。由 [混合稿式 (9)](forward-hybrid.md)，均值和方差合并后，平方损失至多
$$
 2 E_+ E_\xi\|P_G(x_I+H_Gx_J+\xi)-v\|^2,\qquad
 \xi\sim {\rm CN}(0,C_2 I/n).
$$
取 $v=E(x)$。先视 $Y_J$ 为可用的独立平移输入，加独立虚部得 $\widetilde Y_J=Y_J+i\sigma_Jg'_J/\sqrt n$。令 $P_G(w)=P(w-H_G\widetilde Y_J,\widetilde Y_J)$，$P$ 为任一有界平移规则的高斯平滑均值在原点的 Taylor 截断。代入后输入为 $x+(\xi-H_G e,e)$，其中 $e=\widetilde Y_J-x_J$。合成噪声是协方差算子至多 $C_3/n$ 的圆对称复高斯，尽管 $H_G$ 可能并非实矩阵。取 $\sigma$ 足够大。按混合稿实 Hermite 与复单项式正交及一致截断论证，极限风险至多原平移风险的两倍。对每个有限截断先投影到目标球，再用第 2.1 节的规则替换 $Y_J$，固定第三批数据后积分即可。由此得 (1) 第一行，没有在转移中读取未知参数。

## 3. B 端只按重数分割

以下 $S$ 代表 B。令 $T_*=T_0+3rI/4$，$s=1-2|a|+3r/4\asymp\eta$，$W=\sqrt s\,((T_*)_{SS})^{-1/2}$，$B(x)=W D(x)W$。按 [v14 白化](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 参数 $T_*+\alpha s E(x)$ 白化后给协方差 $I+\alpha B(x)$。$\alpha$ 是固定小常数，$\alpha s\le1/4$。$W$ 为对称收缩，$\|B(x)\|_{\rm op}\le r$。

重新令 $I=\{h:m_h>n/r^2\}$，$J=I^c$，与 A 端的分割无须相同。写 $B_I=B(x_I),B_J=B(x_J)$。于是
$$
 \|B_J\|_F^2\le 2n,\quad
 \left\|\sum_{h\in I}(WV_hW)^2\right\|
 \le\left\|\sum_{h\in I}V_h^2\right\|\le pr^2/n .                    \tag{7}
$$
第一条使用完整位移第一列，第二条使用非负矩阵行和。不能由此直接假设 $\|B_J\|_{\rm op}=O(1)$。

把高斯平移复制三份并在和为零的子空间补独立高斯噪声，得三份独立平移，噪声标准差均为 $\sigma' /\sqrt n$，$\sigma'=\sqrt3\sigma$。用第一份构造 $P=B((Y_1)_I)$，将其按 Frobenius 距离投影到实对称算子半径二球，称为 $P'$。由 (7) 及 [v14 乘法矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/audit-chaos.md) 式 (8)，取 $q=\lceil\log(4dn)\rceil$，门槛常数大时，以概率至少 $1-1/n$ 有 $\|P-B_I\|_{\rm op}\le1$。这里 $q^2\lesssim n$，且 $pr^2/n$ 可压到 $n$ 的任意小常数倍。

在此事件中 $P+B_J$ 属于投影球，故 $\|P-P'\|_F\le\|B_J\|_F$。分解
$$
 B(x)=U+V+P',\qquad U=B_I-P,\quad V=B_J+P-P'.
$$
于是 $\|U\|\le1,\ \|V\|\le4,\ \|V\|_F^2\le8n$。固定第一份输入。三个独立协方差实验分别取 $I+3\alpha U,I+3\alpha V,I+3\alpha P'$，均有 $n$ 列。相加除以 $\sqrt3$ 得所需协方差，第三份为已知分布。以下先把 B 端原规则减去 $T_*$、投影到半径 $2r\sqrt d$ 的球，目标为 $\alpha s E(x)$，每次替换后再投影。

* 第一个实验由第二份平移替换。用 [复似然核](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) 第 2 节和 [v14 合成](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 第 2.3 节低块的证明，仿射平移 $-P$ 在误差中消去。实际接受条件为 $\|3\alpha[B((Y_2+i\sigma'g'/\sqrt n)_I)-P]\|\le1/8$。好事件上拒绝概率 $O(1/n)$，白化后复误差至多 $1/4$。设计系数为 $WV_hW$ 再对白化基点 $I+3\alpha U$ 合同并除二，平方和仍以 (7) 控制。取 $3\alpha$ 足够小，则误差至多原误差常数倍加 $O(dr^2/n)$。
* 第二个实验由第三份平移替换。对其 $J$ 坐标作 $B$ 映射并加已知 $P-P'$，补高斯噪声到对称矩阵空间逐坐标方差 $(\sigma')^2/n$。以 $V$ 为参数、恒等为映射，用 [矩阵比较](matrix-ball.md) 式 (2) 即可。

取全部小常数约束的最小值确定 $\alpha$，其选择在 $\sigma$ 之后。两次替换均可给定余下输入施行，积分后得到相同误差界。实际计算不检测好事件，坏事件由投影付出 $O(dr^2/n)$。最后除以 $\alpha s$ 并加回 $T_0$。用小样本下界吸收余项即得 (1) 第二行。

## 4. 对新检验点的意义

$d=j^8,\ p\le j^7,\ n=j^3,\ a=0,\ r=1$ 时，A 端统一充分样本量为 $O(j^{16/5})$，B 端为 $O(j^{7/2})$。这两个充分条件都尚未降到给定的 $j^3$。证明中实际只需下列条件。

1. 在 A 中 $H$ 由行费用决定，式 (3) 最左和为 $O(n^2)$ 即够，极大列的数量在此参数下仍为 $o(n)$。
2. 在 B 中只须 $m_h>C_4 n$ 的方向有足够小的负载，$C_4$ 为任意固定常数，所需矩阵比较半径相应增大。对 $a=0$ 这可用原始高重数项的行和直接验证。

上述条件对同一有序对同时成立时，风险比为常数量级。还可分别用 [子尺判据](criterion.md) 和 [频带证明](bands.md)。不保证所有设计都满足这些条件。
