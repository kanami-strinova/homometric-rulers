# v15 逆向比较、分拆核与必要条件的独立核查

2026 年 12 月 17 日。核对版本为 [v15 主证明](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md) 第 3 节（文件 SHA-256 前缀 A1BF0ED19E8C）、[截断谱判据](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/trimmed.md)（D9E2A6D1F2E0）、[计数窗口](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/window.md)（CAB8E10FD000），以及下述技术稿。先从主稿及上游重建推导，再与已有审核稿核对。本文为 AI 交叉检查，未经人类同行评审，未做形式化验证。

**核查结果。** 没有发现推翻上述逆向结论的实质错误。谱判据可避开 v14 的跨块积分形变，只需一次小半径矩阵比较处理整个高块及其交叉项。还可把允许的高特征方向数从 $O(n)$ 放宽到 $O(n/r^2)$。原计数窗口是在给定正向定理前提下对大风险比的必要条件，不能单独用来推出大风险比的存在。

这份核查使用 [v14 主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 的定理 2、[矩阵乘法估计](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 和[截断似然核](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) 第 2 节。没有在此重新审查正向迭代和历次预算下界的全部上游证明。

## 1. 核谱及全矩阵延拓

[核谱稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/schur-kernel.md)（DC700E2B80A8）在张量坐标中取 $P_V(X)=\langle V,X^{\otimes k}\rangle$。Fischer 范数平方为 $k!\|V\|^2$。在全矩阵上，$k$ 次核 $\det(I-tY^*X)^{-s}$ 的 $\xi$ 块特征值为
$$
 g_\xi(s)=\frac{\prod_{(i,j)\in\xi}(s+j-i)}{k!}.
$$
可用 $Y=I$ 和 $W=GG^*$ 核对。此时 $G$ 为 $p\times s$ 标准复高斯，列独立，核系数相当于 $\mathbb E W^{\otimes k}/k!$。对最高权多项式 $\prod_i\det(W_{1:i,1:i})^{\xi_i-\xi_{i+1}}$ 求期望，行正交化后独立的残差平方为形状 $s-i+1$、尺度一的 Gamma 变量。于是得到所写特征值，$\ell(\xi)>s$ 时末个正幂子式恒零。对称块取实 $G$、$W=GG^\top/2$ 时，残差形状改为 $(n-i+1)/2$，所以特征值为
$$
 \frac1{k!}\prod_i ((n-i+1)/2)^{\uparrow \rho_i}.
$$
上述识别使用两个空间中各自的无重数酉分解。半阶参数、两种张量范数和一般矩阵延拓不能混用。

[矩阵球稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md)（6922EB538E5F）式 (2) 中 $F$ 取协方差 $I+\alpha\operatorname{sym} Z$ 下规则的均值。对 $\|Z\|<10A$ 与 $10A\alpha<1/4$，逆矩阵与单位阵之差范数小于 $1/3$，可在每个固定维数上由可积的高斯包络证明全纯。取实真值 $X$，$D^2=\mathbb E_X\|f-v\|^2$。白化后对称第 $k$ 阶导数系数块被对应核特征值开方乘 $(2\alpha)^kD$ 控制，因白化合同的范数至多 $2\alpha$，且保持每个块。将对称系数等距嵌入全矩阵后，对角酉群作用是 $Z\mapsto UZU^\top$。若 $\rho$ 块在 $\xi$ 上有非零分量，则 $S_{2\rho}$ 出现在 $S_\xi\otimes S_\xi$，故
$$
 \xi\subseteq 2\rho,\qquad \rho\preceq_{\rm dom}\xi,\qquad
 \ell(\xi)\le\ell(\rho)\le n .
$$
由离散凸性 $\prod_i(n)^{\uparrow\rho_i}\le\prod_i(n)^{\uparrow\xi_i}$。先在对称空间按正交块求和再投影至 $\xi$，可用 $\sqrt{k!}\|\Pi_\xi F_k(X)\|\le D(2\alpha)^k\prod_i[(n)^{\uparrow\xi_i}]^{1/2}$，因为不同块的似然系数像空间互相正交。原文取 $4\alpha$ 也成立。这一论证不要求对称化与分拆投影交换。

还有一个完全不经上述对角群分枝的证明。将 $2s$ 列实观测两两合并为 $s=\lceil n/2\rceil$ 个圆复样本，奇数时原规则忽略补入的一列。全矩阵延拓改用
$$
 L_W(y)=\det(I+W)^{-s}
 \exp\{\operatorname{tr}(y^*(I-(I+W)^{-1})y)\}.
$$
在实对称矩阵上给出同一密度，真点白化后仍是这个式子。复高斯积分的 Gram 核恰为全矩阵核，无需比较两个空间的块。此路线和原稿分别定义延拓，不能声称两者在非对称点的值相同。与先前 [v15 审查稿第 3 节](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/audit-criterion.md) 的备选证法一致。

## 2. 宽度筛选为什么不受环境维数影响

复核 [支撑稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/schur-support.md)（5D9516F0729D）及 [分拆逼近](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/shape.md)（898F00A99998）。令 $m=\lfloor\delta n\rfloor$。当地切断需要的是乘以负指数后的系数 $c_\lambda$，不应将这些数当作正交投影的特征值。

1. 在标准表形状链上作二项反演。对 $k$ 阶纯幂中的前 $h$ 槽取行类型 $\lambda$，再平均全部槽的位置，作用在 $\xi$ 型上的系数是 $f^\lambda f^{\xi/\lambda}/f^\xi$。乘上 $\binom{k}h$ 后对 $h$ 求和，正好还原行数或宽度的选择函数。因此稿件式 (5) 的微分展开成立，并有 $|c_\lambda|\le2^h$。
2. 对行数投影的有限三角矩阵证明，令 $r\ge\max(m,\ell(\lambda))$，$A_i=\lambda_i+r-i$，基准指标 $B_i=r-i$。Cauchy–Binet 求和后，列 $r-m,\ldots,r-1$ 是单位列，所以都须出现在 $A$。基准中缺失指标恰为 $r-1-b_i$，于是非空支撑有每条对角腿 $b_i\ge m$。宽度投影对转置分拆同理。只用必要性即可给 $h>m$ 与 Durfee 边长 $u\le h/(m+1)$。这一步不依赖系数乘积的精确符号。
3. 取真点 $X$ 处第 $j$ 次项。在前 $h$ 槽选 $a$ 个自由槽，$l=h-a$，$k=l+j$。导数因子与 $|c_\lambda|$ 的乘积不超过 $8^k$。对 $l$ 个固定槽只需保留 $\mu\subseteq\lambda$ 的投影。若最终 $j$ 槽的行类型为 $\nu$，贡献非零要求 $\xi$ 在限制到 $S_l\times S_j$ 时包含 $\mu\otimes\nu$。全体 $k$ 槽的中心投影和前 $h$ 槽的中心投影交换。前 $h$ 槽和末尾 $j$ 槽的中心投影通常不交换，核查中没有调换这两个投影。宽度限制 $\nu_1\le m$ 应在整个平移后表达式上先施加，再逐项估计。
4. $\xi\preceq_{\rm dom}\mu+\nu$ 且 $\ell(\mu)\le n$。因而 $\prod(n)^{\uparrow\xi_i}\le(n+m)^j(4n)_\mu$。由钩内容公式与 $j!/k!\le1/l!$，收缩后的范数乘 $\sqrt{j!(L/n)^j}$ 后至多
$$
 D(16\alpha)^k (2L)^{j/2}
 \big[s_\mu(I_{4n})s_\mu(X^*X)\big]^{1/2}.
$$
半标准表按头 $u$ 行和余下 $u$ 列放宽，使用完全齐次和初等对称函数的生成函数。若 $\|X\|\le A,\|X\|_F^2\le Bn$，括号开方至多 $C^l e^{Cnu}\le C_1^k$。最后一步靠 $nu\le k/\delta$，不能仅凭算子半径推出。每阶的指标总量至多指数级，先定 $L\ge \max(1,\sigma^2)$ 再取 $\alpha$ 小，得到所有非空误差项总和 $O(De^{-cn})$。
5. 空项在 $j=0$ 保留原常数，$j\ge1$ 只保留宽度 $\le m$ 的各块，于是用 $(n+m)^j$ 控制上升阶乘积。按真正的投影求和只到 $mp$ 阶。先取真点 Taylor 多项式，再在零点邻域通过极限是合法的，因为球 $\|Z\|<10A$ 包含以 $X$ 为中心、半径 $8A$ 的球。最终复合任意 Frobenius 收缩只需不增范数，无须保形状。

最后，对复多项式 $Q$ 用 $\mathbb E_{g'} Q(x+\sigma(g+i g')/\sqrt n)$ 再取实部。实 Hermite 生成函数给出期望为 $\operatorname{Re}Q(x)$，方差至多 $\sum_{j\ge1}j!(\sigma^2/n)^j\|Q_j(x)\|^2$。直接对虚噪声用 Jensen 则应出现 $2^j$，不能把两套常数混为一谈。由此认可矩阵球的式 (2)。

## 3. 逆向主定理的拼接

令 $E(x)$ 为完整位移，$D(x)=E(x)_{SS}$，$T_*=T_0+3rI/4$，$s=1-2|a|+3r/4$。选足够小的固定 $\alpha>0$，使 $\alpha s\le1/4$，则
$$
 T'=T_*+\alpha s E(x)\succeq T_0+rI/2,\qquad
 \|T'-T_0\|\le r .
$$
已知 $\eta$ 满足 $3\eta/4\le s\le2\eta$。可先处理协方差 $I+\alpha D(x)$。只须将合成样本左乘 $\sqrt{s}\,I$ 再加独立协方差 $(T_*)_{SS}-sI\succeq0$ 的高斯噪声，就得到 $T'_{SS}$ 的样本。这个后处理与主稿的已知收缩白化等价，不影响结论。保留原滞后坐标的优点是，无需预先将平方和及其特征向量送入白化合同。

取 $I=\{h:m_h>Kn/r^2\}$，$J=I^c$，其中固定 $K>0$，$D_I,D_J$ 为相应的线性映射。第一列和行和界给出
$$
 \|D_J(x)\|_F^2\le 2Kn,\qquad
 \left\|\sum_{h\in I} V_h^2\right\|\le pr^2/(Kn).
$$
只用这两个不同的范数界。单个遮罩后的算子范数可能很大。将平移观测复制三次，加协方差 $\sigma^2(3I-\mathbf1\mathbf1^\top)\otimes I_d/n$ 的高斯，得到三份独立观测，选择的新增噪声在三份之间有负相关。

若 $n\ge C_\sigma\{r\sqrt p+\log^2(4d)\}$，第一份的 $P=D_I(Y_1)$ 满足 $\|P-D_I(x)\|\le1$，失败概率至多 $1/n$。这是 v14 矩界中 $q=\lceil\log(4dn)\rceil$ 及 $b=\max(1,pr^2/(Kn))$ 的直接代入。设 $\Pi$ 是到算子半径二球的 Frobenius 投影。好事件上 $P+D_J(x)$ 在球中，从而
$$
 U=D_I(x)-P,\quad V=P+D_J(x)-\Pi P,\qquad
 \|U\|\le1,\quad\|V\|\le4,\quad\|V\|_F^2\le 2Kn.
$$
最后一式用投影不增距。即便只用三角不等式也能给出 $8Kn$，足够。

固定第一份数据，设 $\gamma=3\alpha$。三组独立样本的协方差分别为 $I+\gamma U,I+\gamma V,I+\gamma\Pi P$，各 $n$ 列，相加除以 $\sqrt3$ 即为所需协方差。第三组的分布已知并始终合法。对于第一组，第二份平移的 $I$ 坐标减去第一份的已知值，得到 $U$ 对应的仿射平移。复输入接受条件是 $\|\gamma(D_I(Y_2+i\sqrt3\sigma g'/\sqrt n)-P)\|\le1/8$。白化到真实协方差后，相对偏差范数至多 $(1/8+\gamma)/(1-\gamma)<1/4$，其中取 $\gamma\le1/32$。对白化后的系数除以二，Frobenius 收缩及平方和条件保持。按 v14 核界，接受部分风险至多原风险常数倍，拒绝部分代价由 $O(1/n)$ 概率和有界输出吸收。对第二组，用第三份平移的 $J$ 坐标加已知偏置 $P-\Pi P$，补足独立高斯噪声到矩阵空间的各 Frobenius 正交坐标，应用第 2 节核对的矩阵球反向替换。

这三个实验仅用于证明好预备值下的风险。实际规则在所有预备值上都用同一接受条件、有限多项式与有界投影。无须验证未知的好预备事件。目标为 $\alpha s E(x)$，每次投影到半径 $r\sqrt d$ 球，坏事件损失至多 $4dr^2$。先固定 $\sigma,K$，再取样本门槛常数足够大，最后取 $\alpha$ 足够小。由 $\mathcal M_S(n)\gtrsim dr^2/n$，除回 $\alpha s$ 后的风险为 $O(\eta^{-2}\mathcal M_S(n))$。

顺带可核对该下界的要点。将最近邻中心补为循环矩阵 $C_a$，$2T_0-C_a$ 对角占优，取 $a\cos(2\pi i/d)\ge0$ 的实投影，总和至多 $2T_0$。在观测子阵上按白化迹筛出 $\gtrsim d$ 个方向，单个迹至多 $32p/d$。围绕 $T_*$ 取步长 $\epsilon\min(r,d/(p\sqrt n))$ 的符号立方体，每条边的相对熵至多常数乘 $\epsilon^2$。正交方向判错下界给出 $d\min(r^2,d^2/(np^2))$，小维数直接取单位方向。这里没有用 $p$ 与 $n$ 的相对次序。

## 4. 截断谱判据的简化与扩展

**新推论。** 固定 $K,K'>0$。取 $I$ 如上，令 $N_I=\sum_{h\in I}V_h^2$。存在 $c>0,C$ 使
$$
 n\ge C\log^2(4d),\qquad
 \#\{j:\lambda_j(N_I)>c n\}\le K' n/r^2
 \ \Longrightarrow\
 \mathcal G_\sigma(n)\lesssim_{K,K',\sigma}\eta^{-2}\mathcal M_S(n).   \tag{R}
$$
令 $P$ 为上式大特征值投影，秩 $k$，$L=I_p-P$。低主块 $LD(x)L$ 按第 3 节处理，因 $\sum_{h\in I}(LV_hL)^2\preceq LN_I L$。其余整体写为
$$
 H(x)=D(x)-LD(x)L=PD(x)+LD(x)P.
$$
映射 $D\mapsto H$ 是 Frobenius 正交投影，且两项在该内积下正交。故
$$
 \|H(x)\|\le 2r,\qquad
 \|H(x)\|_F^2
 =\|PD(x)\|_F^2+\|LD(x)P\|_F^2
 \le 2kr^2\le2K'n .
$$
低块和整体余块各使用一个独立实验，信号系数改为 $2\alpha$，两者相加除以 $\sqrt2$。平移先复制两份，低块内部再复制三份。余块直接用矩阵球式 (2)。所有复制次数和常数都固定，故得 (R)。原谱判据若 $u_I\le cn$，则大特征值个数至多 $cn$，立即包含于此。证明完全避开了 v14 的高维 Fourier 积分变形。

由非负行和控制，若至多 $K'n/r^2$ 个点满足 $\sum_{\ell:|i-\ell|\in I}1/m_{|i-\ell|}>cn$，则满足 (R)。这比只允许 $O(n)$ 个点的原判据宽。也可在 (R) 中把 $\log^2(4d)$ 换成对固定 $\sigma$ 足够的其他矩阵集中门槛，但此处不声称无条件取消。

## 5. 计数窗口

在 $d=j^8,n=j^3,p\le j^7,a=0,r=1$，接受正向式 $\mathcal M_A(n)\lesssim\mathcal G_\sigma(n)+d/n$ 为前提。整数 $N\ge n$ 时，平移在参数集的星形性下有 $\mathcal G_\sigma(n)\le(N/n)\mathcal G_\sigma(N)$，因为将观测乘 $\sqrt{n/N}$ 产生缩放参数的 $N$ 端观测，估计位移再除回去即可。协方差端只用 $\mathcal M_B(N)\le\mathcal M_B(n)$。

删去 $m_h\le N$ 后，每行在 $m_h>C_1p/N$ 的尾和至多 $N/C_1$。若中间重数 $N<m_h\le C_1p/N$ 的行和超过 $cN$ 的行数至多 $cN$，取 $c$ 充分小、$C_1$ 充分大，即触发 (R)。于是 $R=\mathcal M_A(n)/\mathcal M_B(n)\le C_2 N/n$。区间为空时同理。反过来，若 $R\ge4C_2$，取 $N=\lfloor Rn/(2C_2)\rfloor$，必有 $\gtrsim N$ 行各有 $\gtrsim N^2$ 个合格邻点。每个距离的所有有向权重之和最多为二，故至少 $\gtrsim N^2$ 个不同距离，重数均在
$$
 c'Rj^3<m_h\le C' j^4/R
$$
内。取 $R\gtrsim\log j$ 时得到稿件的对数窗口。限制的是满足特定计数的子集，不能由此说全部重数、典型重数或多数重数一定在该区间中。

这些推论复核的是 v15 文字中的逻辑。后续若已有适用于全部该参数尺的逆向定理，窗口的前提在渐近意义下将不再出现，旧的必要性推论仍逻辑成立。
