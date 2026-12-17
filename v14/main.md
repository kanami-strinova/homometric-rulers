# 同差采样的有限样本风险比较

2026 年 12 月 17 日，v13 发布后的研究草稿。由 Codex 推导并作分项交叉核查。下文给出目前最强版本，证明与所链接的技术引理合读。尚未经人类同行审阅或端到端形式化。$\lesssim$ 隐去绝对正常数，带下标时允许依赖下标所示的固定常数。

## 1. 结论

$d,n$ 为正整数。$T_0$ 是主对角为 1、相邻对角为 $a$、其余为 0 的实对称 $d$ 阶 Toeplitz 矩阵，$|a|\le1/2$。参数集为所有 $T\succ0$ 的实对称 Toeplitz 矩阵，满足 $\|T-T_0\|_{\rm op}\le r$，$0<r\le1$。尺 $S\subset\{0,\ldots,d-1\}$ 含 $p$ 个点。记 $m_h=\#\{i:i,i+h\in S\}$，要求 $0\le h<d$ 时均为正。观测为 $n$ 个独立 $N(0,T_{SS})$ 向量。$\mathcal M_S(n)$ 为估计整个 $T$ 的平方 Frobenius 损失的极小极大风险，允许有偏估计和非线性规则。

写 $c_h=(2-\mathbf1_{\{h=0\}})m_h$，$x_h=\sqrt{c_h}(t_h-t_h^0)$，$T=T_0+E(x)$，$D(x)=E(x)_{SS}=\sum_hx_hV_h$。于是 $V_h$ 是滞后指示阵除以 $\sqrt{c_h}$，Frobenius 正交归一。定义 $\mathcal G_{128}(n)$ 为参数集与估计目标不变，改观察 $x+128g/\sqrt n$，$g\sim N(0,I_d)$ 时的极小极大风险。这个量对重数表相同的尺完全相同。另记
$$
 \eta=\frac{1-2|a|+r}{1+r},\qquad
 N_S=\sum_h V_h^2,\qquad
 u_S=\max_{1\le j\le p}\min\{j,\lambda_j(N_S)\},
$$
其中特征值按降序排列。$N_S$ 半正定且迹为 $d$，所以 $u_S\le\sqrt d$。

**定理 1。** 存在绝对常数 $C_0,C_1$ 使
$$
 n\ge C_0\big[u_S+\log^2(4d)\big]
 \quad\Longrightarrow\quad
 \mathcal M_S(n)\le\mathcal G_{128}(n)
        \le C_1\eta^{-2}\mathcal M_S(n).                         \tag{1}
$$
特别地，$n\ge C\sqrt d$ 对每把完整尺都足够，因 $\sup_{d\ge1}\log^2(4d)/\sqrt d<\infty$。对有序同差对 $(A,B)$，取两把尺中较大的门槛，便得 $\mathcal M_A/\mathcal M_B\le C_1\eta^{-2}$。未声称实际风险等于平移风险，未给出计算高效的算法。

**定理 2。** 对任意 $n\ge1$，
$$
 \mathcal M_S(n)\gtrsim d\min\left\{r^2,\frac{d^2}{np^2}\right\},
 \qquad
 \frac{\mathcal M_A(n)}{\mathcal M_B(n)}
 \lesssim 1+\frac{np^2r^2}{d^2}.                                \tag{2}
$$
第二式只需两尺同点数。令 $\mathcal R_d(Q;n,a,r)$ 是满足 $p^2\le Qd$ 的完整同差有序对的最大风险比，假定非空。切分 $n\ge C\sqrt d$ 与 $n<C\sqrt d$，分别用 (1)、(2)，得到
$$
 1\le \sup_{n\ge1}\mathcal R_d(Q;n,a,r)
 \lesssim \eta^{-2}+\frac{Qr^2}{\sqrt d}.                        \tag{3}
$$
下界亦逐个 $n$ 成立，因可交换顺序。若 $\eta\ge\eta_0>0$ 且 $Qr^2\le C_2\sqrt d$，则每个 $n$ 都有 $\mathcal R_d\asymp_{\eta_0,C_2}1$。固定正半径时点数可达 $O(d^{3/4})$，超过 [v11 的充分条件](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/phase.md) $O(d^{2/3})$。

**检验点。** $d=j^8,\ p\le j^6,\ Q=j^4,\ a=0,\ r=1$ 时，$\eta=1$ 且 $Qr^2=\sqrt d$。因此最坏比值有绝对常数上界，对每一个正整数 $n$ 同时成立，包括 $n=j^5$。若只计非镜像的不同尺，[v13 的构造](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/sparse-lift.md) 保证大 $j$ 时非空。该构造在 $n=j^5$ 时有逐滞后预算 $G/\mathcal M_S\asymp\log j$。分子 $G$ 为一种坐标估计上界，与本稿的平移极小极大风险 $\mathcal G_{128}$ 含义不同。两把尺均能比逐滞后基准好相同的数量级。

## 2. 定理 1 的证明

### 2.1 控制低特征值子空间

令 $B(z)=\sum_hz_hB_h$ 取值于实对称矩阵的复化，$\|B(z)\|_F\le\|z\|_2$，$N_B=\sum_h B_h^2\preceq b I$，$b\ge1$。令 $M$ 为这些系数的 Gram 矩阵，$Z$ 为标准复高斯矩阵，有 $l$ 列，实虚部方差各为 $1/2$。由 [Hermite 乘法估计](chaos.md) 第 2–4 节，$\mathcal L_Z z=B(z)Z$ 满足
$$
 l\ge C_\delta(b+\log^2(4d))\quad\Longrightarrow\quad
 \Pr\{\|\mathcal L_Z^*\mathcal L_Z-lM\|>\delta l\}\le(4d)^{-5}.      \tag{4}
$$
这里 $\delta$ 可取任意固定小正数。证明将高斯乘法在有限阶多项式上拆成升阶与降阶两部分。两个不同张量位置上的校正项即使不交换，乘积仍由公共空间上的偏迹控制，给出 $b$ 而非 $b^2$。重复的样本标签只产生酉交换。由此在 $q$ 阶的范数估计中出现 $2b+q\sqrt b$，再取 $q$ 为对数阶即可得到 (4)。这是替代旧条件 $l\gtrsim b\log d$ 的步骤。方法背景见 [Bandeira 等](https://arxiv.org/abs/2610.01982)。

另需控制实际的截断事件。对实标准高斯 $g$，[独立核算](audit-chaos.md) 式 (8) 给出
$$
 \Pr\{\|B(g)\|>2e\sqrt{2b+q\sqrt b}\}\le d e^{-2q}.
$$
取 $q=\lceil\log(4dn)\rceil$，在 $n\gtrsim b+\log^2(4d)$ 下 $q^2\lesssim n$，因 $(\log n)^2\lesssim n$。所以对任一固定阈值 $c_*>0$，选绝对常数 $\tau$ 充分小，可使
$$
 \Pr\{\|\tau B(g+ig')/\sqrt n\|>c_*\}\le 1/n,                     \tag{5}
$$
$g'$ 是独立副本。这包含 $n\gg d$。

有两个直接的谱事实。第一，若 $s_0$ 为大于 $u_S$ 的整数，取 $N_S$ 的前 $\min(p,s_0)$ 个特征向量为高块，则其余方向的最大特征值至多 $u_S$。压缩每个 $V_h$ 到低块再平方求和，只会使该块的平方和减小。第二，对任一实对称收缩 $W$，$B_h=WV_hW$ 满足
$$
 \sum_h B_h^2\preceq WN_SW,\qquad
 \lambda_j(WN_SW)=\lambda_j(N_S^{1/2}W^2N_S^{1/2})\le\lambda_j(N_S).
$$
故白化后的高块可重选，保留同一个 $u_S$ 上界。

### 2.2 从协方差观测估计平移规则

给各样本加独立 $N(0,2I_p-(T_0)_{SS})$ 后除以 $\sqrt2$。新协方差是 $I_p+D(x)/2$，谱在 $[1/2,3/2]$。对参数 $x/2$ 应用 [通用多项式延拓](universal-A.md)，所需的噪声 64 在原坐标恰对应 128。下面核对该引理在新条件下的适用性。

取 $m=\lfloor n/4\rfloor$，$k=\min(p,\lfloor m/4096\rfloor)$。若 (1) 的常数充分大，$k=p$ 或 $k+1>u_S$。取 $N_S$ 的前 $k$ 个方向作为高块，其余低块的 $b$ 可取 $\max(1,u_S)$。以 (4) 代替延拓稿第 2.1 节的尾界，取 $\delta=1/100$，分别用于 $m$ 列和 $m-k$ 列。对后者条件于高块的行，低块右乘高块右零空间的正交基仍为标准复高斯。高块的两个设计各自满足该稿第 2.2 节最小奇异值界，因 $k\le m/4096$。所以联合设计下界仍是 $m/32$，好事件概率至少一半。若低块为空只需第二个设计。两个样本组各取 $2m$ 个样本。延拓稿第 3–4 节中，同一个延拓多项式在所有真值处都适用，方差与一致逼近的论证只需这个设计下界。其式 (12)–(13) 即得 $\mathcal M_S\le\mathcal G_{128}$。辅助随机化均可由条件期望消除。

### 2.3 从平移观测估计协方差规则

取 $T_*=T_0+3rI_d/4$，$C_*=(T_*)_{SS}$，$s=1-2|a|+3r/4\asymp\eta$，$W=\sqrt s\, C_*^{-1/2}$。有 $\|W\|\le1$。取固定小常数 $\alpha>0$ 使 $\alpha s\le1/4$。$T'=T_*+\alpha s E(x)$ 仍在参数集内，在观测子阵白化后得到 $I+\alpha B(x)$，$B(x)=WD(x)W$。以 $\sum_h B_h^2$ 的前 $k$ 个方向为高块，此处 $k=\min(p,\lfloor c_0n\rfloor)$，$c_0>0$ 为充分小的固定常数。仍有低块 $b\le\max(1,u_S)$。写
$$
 B(x)=\begin{pmatrix}P(x)&M(x)\\M(x)^\top&Q(x)\end{pmatrix}.
$$
三个映射都是 Frobenius 收缩，真实输入的每个块算子范数至多 $r$。以下沿用 [合成稿](comparison.md) 第 3.1–3.2 节，替换其分块阈值和低块估计。

取三组独立样本，各有 $n$ 列。两组的协方差分别为高块 $I+3\alpha P$ 和低块 $I+3\alpha Q$，对缺少的行补独立标准高斯。第三组对角块为单位阵，跨块为 $X=3\alpha M$。三组相加除以 $\sqrt3$ 并逆白化后恰为 $T'_{SS}$ 的样本。将近最优的原规则减去 $T_*$ 并投影到半径 $R=2r\sqrt d$ 的 Frobenius 球，得到估计 $v=\alpha s E(x)$ 的规则，风险至多 $2\mathcal M_S$。

由一份平移观测复制三次，再在三份和为零的子空间加独立噪声，子空间上的方差为 $3\cdot128^2/n$，可得三份相互独立的平移观测，各自的噪声标准差为 $\sigma/\sqrt n$，$\sigma=128\sqrt3$。依次用一份平移观测替代一组数据。每一步固定其余输入，替代前后风险满足
$$
 R_{\rm after}\le C R_{\rm before}+C R^2/n.                     \tag{6}
$$

* 对低块，使用 [复似然核](kernel.md) 第 2 节的截断积分。实际观测 $Y$ 的接受条件是 $\|3\alpha Q(Y+i\sigma g'/\sqrt n)\|\le1/8$。取 $3\alpha\le1/10$，对未白化的 $Q$ 用 (5) 控制拒绝概率。接受时相对于 $V=I+3\alpha Q(x)$ 的误差范数至多 $(1/8+3\alpha)/(1-3\alpha)\le1/4$。对似然核使用 $V^{-1/2} Q_h V^{-1/2}/2$ 作为系数，因 $\|V^{-1/2}/\sqrt2\|\le1$，其平方和仍以 $b$ 控制。取 $l=\lceil n/2\rceil$，用 (4) 得到该稿式 (2) 的好事件。复噪声系数为 $6\alpha\sigma$，可选得足够小。该稿式 (3)–(5) 对规则与固定目标之差给出 (6)，拒绝时输出零即可。若 $n$ 为奇数，似然核中补入的一列不被规则读取。
* 对高块可直接使用合成稿的网格估计。也可在上一步取 $b=\max(1,k)$，因为对每个单位向量 $v$，映射 $z\mapsto P(z)v$ 范数至多一且秩至多 $k$，所以 $\sum_h\|P_hv\|^2\le k$。白化除二后同理。先取 $c_0$ 充分小，再取 (1) 的常数充分大，即可用 (4)、(5)。
* 对跨块，[跨块引理](cross.md) 的短边 $k\le n$，长边不限。选 $3\alpha\le\kappa$ 且 $3\alpha\sigma\le\lambda/\sqrt2$。对平移观测施加 $3\alpha M$ 并补独立高斯噪声，恰得逐元方差 $\lambda^2/(2n)$ 的平移数据，引理式 (1) 给出 (6)。其技术依据为 [积分形变](contour.md) 第 1–5 节和 [二次全纯映射与奇异值换元](quad-Fock.md)。积分形变在固定基点和样本后逐个有限阶 Taylor 系数进行，硬截断保留。参见 [跨块核查](audit-cross.md)。

每一步投影回球，再对其余输入积分。空块直接积分已知噪声。迭代三次的总风险至多 $C(\mathcal M_S+dr^2/n)$。由下节 (2) 与 $p\le d,r\le1$，$\mathcal M_S\gtrsim dr^2/n$。所得规则除以 $\alpha s$ 后加回 $T_0$ 即得 (1) 的第二个不等式。

## 3. 定理 2 的证明

以下使用 [合成稿复核](audit-comparison.md) 第 4 节的统一下界，不需要旧稿附录中的谱条件。对 $d\ge3$ 将 $T_0$ 的两个远角补成 $a$ 得循环矩阵 $C_a$。$2T_0-C_a$ 对称且对角占优，故 $T_0\succeq C_a/2$。取满足 $a\cos(2\pi i/d)\ge0$ 的共轭频率类，其实正交投影 $P_i$ 均为实对称 Toeplitz 矩阵，秩一或二。所选至少 $d/8$ 类，$\sum P_i\preceq 2T_0$。对 $d=1,2$ 取单个 $P_1=I_d$ 亦可。

令 $H=(T_0+rI/2)_{SS}$，$w_i=\operatorname{tr}(H^{-1}(P_i)_{SS})$。由 $\sum w_i\le2p$，至少 $d/16$ 类满足 $w_i\le32p/d$。只保留这些类，取
$$
 T_\theta=T_*+\delta\sum_i\theta_iP_i,\qquad
 \theta_i=\pm1,\quad\delta=\epsilon\min(r,d/(p\sqrt n)).
$$
$\epsilon\le1/4$ 时均可行，且 $V_\theta=(T_\theta)_{SS}\succeq H$。翻转一位产生的白化变化的 Frobenius 范数至多 $2\delta\operatorname{tr}(V_\theta^{-1}(P_i)_{SS})\le2\delta w_i\le64\epsilon/\sqrt n$。取 $\epsilon$ 充分小，利用 $x-\log(1+x)\le x^2$ 在 $|x|\le1/2$ 上成立，$n$ 列高斯样本的相对熵为 $O(\epsilon^2)$，总变差至多一半。均匀先验下逐位平均判错率至少四分之一。将估计减去 $T_*$，以其在 $P_i$ 上的内积符号作判断，错误一位在相应正交方向损失至少 $\delta^2\operatorname{rank}P_i$。求和即得 (2) 下界。中心估计上界为 $dr^2$，相除得到风险比界。

## 4. 仅用重数表进一步降低门槛

给 $t>0$，令 $R_t=\#\{h:m_h<t\}$，$H_t=\sum_{h:m_h\ge t}1/m_h$，$v_t=\min(p/t,2H_t)$。则
$$
 u_S\le \inf_{t>0}\frac{v_t+\sqrt{v_t^2+4R_t}}{2}
 \le \inf_{t>0}\big(\sqrt{R_t}+v_t\big).                    \tag{7}
$$
事实上，$N_S$ 中低重数项之和的迹恰为 $R_t$，高重数项之和的各行和至多 $v_t$。后者因为每个正滞后指示阵的行和至多二，平方后除以 $2m_h$，行和至多该行对应的邻点数除以 $m_h$。主对角项每行贡献 $1/p$。全行邻点数之和计上自己是 $p$。由非负对称矩阵行和界，$\lambda_j(N_S)\le R_t/j+v_t$。取 $j$ 及该式右侧的较小值，再对 $j$ 取最大即可。尤其 (7) 只用同差类共有的数据。若以 $B_m$ 表示 (7) 中间一项，(1) 与 (2) 还给出
$$
 \sup_n\frac{\mathcal M_A(n)}{\mathcal M_B(n)}
 \lesssim\eta^{-2}+\frac{p^2r^2}{d^2}\left[B_m+\log^2(4d)\right].
$$

**例子。** 取 $D\ge6$，$d=6D$，$F=\{0,\ldots,D-1\}\setminus\{1\}$。令 $U=\{0,1,2,3,5\}$，$V=5-U$，两尺为 $F+DU,F+DV$。外尺反射使有向差重数不变，内尺相同，表示唯一，故两尺同差。两尺不同，反射会把内尺缺口从 1 变为 $D-2$，故非镜像。

写 $h=qD+z$，$0\le z<D$。若 $q\le4$，外尺的 $q,q+1$ 均有实现，内尺对应 $z,z-D$ 的有向差合计至少 $D-4$ 个，因为删去一点各损失至多两个。若 $q=5$，重数至少 $D-z-2$，在 $z=D-2,D-1$ 时点对 $(0,z)$ 仍在。故两尺完整，$\sum_h1/m_h=O(\log D)$。在 (7) 取 $t=1$ 可得 $u_S=O(\log d)$。因此即使 $p=5(D-1)$ 为线性量级，$n\ge C\log^2(4d)$ 就可比较风险。这是对具体重数表的结论。

## 5. 一般相图仍有空档

记 $\beta=\eta^{-3/2}$，$L=d/(nr^2)$。在 [已有预算上界](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/phase.md) 及 [复制下界](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v7/replicated.md) 的适用范围内，尚需比较
$$
 1+\min\{Q^{3/5},Q/L,\beta\}
 \ \lesssim\ \mathcal R_d
 \ \lesssim\ 1+\min\{Q^{3/5},Q/L,\beta+\log(1+L),\eta^{-2}+Qr^2/\sqrt d\}.
$$
当 $n\ge C\sqrt d$ 时上界的最后一项可直接取 $\eta^{-2}$。这里沿用前期预算结论，未重新核验全部旧稿。定理 1、2 和 (3) 不依赖这些预算结论。

* 若 $\eta$ 有固定正下界，剩余困难包括 $Qr^2/\sqrt d\to\infty$、$n=o(\sqrt d)$、$nQr^2/d\to\infty$ 且重数表不足以触发 (1) 的情况。例如取 $a=0,r=1,d=j^8,Q=j^6,n=j^3$，上述最坏比值的通用上下界仍可能相差对数。这里仅指出界的缺口，未找到达到对数的尺对。
* 若 $\eta\to0$，即使能用 (1)，$\eta^{-2}$ 与 $\eta^{-3/2}$ 也可能相差 $\eta^{-1/2}$。当 $\log(1+L)\lesssim\beta$ 时，已有 [v7 上界](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v7/upper.md) 已足够。
* [专项查新和下界](novelty-comparison.md) 第 1 节的行列式例子说明，对任意有界目标和一般正交归一协方差方向，$n<\lfloor\sqrt d\rfloor$ 时甚至 $\mathcal M\le\mathcal G_\sigma$ 的精确顺序可以失败。其平方维数例 $p=2k,d=k^2,k\ge2$ 已满足 $p\le d$，结合本稿第 2.2 节的通用版本，最坏门槛在这个广义命题下达到 $\sqrt d$ 量级。反例的目标非线性，严格差距可能极小。由此不能推出同差尺也需要这么多样本，或推出常数倍比较失效。
