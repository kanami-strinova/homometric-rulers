# v13 递推转移的独立核查与三项加强

2026 年 12 月 17 日。核查对象为 [recursive-transfer.md](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/recursive-transfer.md)，SHA-256 前 16 位为 `9EB8022E683DF98E`，与 v13 清单相符。[v10 正文](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v10/main.tex) 和 [附录](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v10/appendix.tex) 的对应前缀为 `1D411168664AF308`、`AE9506733AC5B0B6`。以下为 AI 的独立数学审查，未作形式化验证或文献优先权判断。

**结论。** 原稿式 (1) 至 (7) 的论证可以保留。最值得改写的是第 5 节。允许频带有任意缺口时，还能去掉带内最高重数条件，把带外倒数和的上限放宽一倍对数，并给出每把尺的风险量级。证明不需要递推。第 4 节的简化可以严格劣于简单分割，下面给出非镜像真尺例子。第 6 节可以刻画逐项展开所能得到的衰减速度。第 7 节的显式上界仍有对数损失，主项系数可以算出。这些结果都没有解决任意重数表上真实风险比是否有常数界的问题。

统一采用 $d=j^8,n=j^5,a=0,r=1$。$m_h$ 为完整尺的重数，$c_h=(2-\mathbf1_{h=0})m_h$，$\omega_h=(2-\mathbf1_{h=0})(d-h)$，$\tau_h=dc_h/\omega_h$，$w_h=\min\{1,\log(4d)/m_h\}$。记
$$
 g=\max\left\{\sum_h\frac{\omega_h}d u_h:0\le u_h\le\frac1{nm_h},\ \sum_h u_h\le1\right\},
 \qquad \mu_S=\mathcal M_S(n)/d,\quad\mu=\mu_B .
$$

## 1. 第 5 节可以直接得到单尺风险

沿用 [v11 频率引理](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/all-coefficients.md) 的结论及原稿的 $q=\lfloor(\log j)/20\rfloor,\ K=\lceil q^{5/2}\rceil,\ L=\log(2K)$。取任意正整数 $U$，$p_i=C+H'b_i$，$H'>12U$，假设各带 $E_i=[p_i,p_i+4U]\cap\mathbb Z$ 落在 $[7d/12,3d/4]$ 内。每条带任取 $J_i\subseteq E_i$，可空，记
$$
 P=\{0,\ldots,d-1\}\setminus\bigcup_i J_i,\quad
 S_0=\sum_{h\in P}1/m_h,\quad S_i=\sum_{h\in J_i}1/m_h.
$$
将 $S_i$ 降序排列成 $S_{(i)}$。若某个固定 $C_0>0$ 满足
$$
 \boxed{\quad S_0\le C_0 n/q,\qquad
     \max_{1\le i\le K}S_{(i)}\log(ei)\le C_0 n/q^2,\quad}        \tag{A}
$$
则每一个实现都有
$$
 \boxed{\qquad \mu_S\asymp_{C_0}\min\{g,1/q\}.\qquad}           \tag{B}
$$
频率引理的常数视为固定绝对常数。不需要关于连续段、非镜像实现数量或点数的条件。

**如何使用。** 更简便的充分条件是 $S_0\lesssim n/q$ 且 $\max_i S_i\lesssim n/(q^2L)$。特别地，当 $U\lesssim n/(q^2L)$ 时，完整性已保证后一条。原稿取 $U=\lfloor n q^{1/4}/K\rfloor$，因 $q^2LU/n=O(q^{-1/4}L)=o(1)$，可以把式 (7) 整体换为 $\sum_{h\notin E}1/m_h\lesssim n/q$，取 $J_i=E_i$ 即可。原稿允许某些频带中全是大重数，(B) 在这种情况下会自动保留可能更小的 $g$。

### 1.1 上界

给任意有限先验，在 A 或 B 的观测后取两个条件独立的后验副本，设半差为 $X$。有 $\|T(X)\|_{\rm op}\le1$，且贝叶斯风险为 $2\mathbb E\sum\omega_h X_h^2$。对固定实向量 $v$，
$$
 \Pr(|v^\top X|>u)\le2\exp\!\left(-\frac{n u^2}{72\sum_h v_h^2/m_h}\right).       \tag{C}
$$
为核对这一工具，取 $\langle z,x\rangle_c=\sum c_hz_hx_h$。固定 $\|T(z)\|_{\rm op}\le1$，则 $n\langle z,\tilde t-t\rangle_c$ 是 $n$ 个独立中心二次型之和，其中 $\tilde t$ 为逐滞后的乘积均值。白化系数的算子范数、Frobenius 范数分别至多 $2,2\|z\|_c$。对角化并用两个副本的 Cauchy–Schwarz 不等式给
$\log\mathbb E e^{sn\langle z,X\rangle_c}\le18ns^2\|z\|_c^2$，$|s|\le1/12$。取 $z=\mathbb E[X\mid B]$、$s=1/36$，对正概率事件 $B$ 用 Jensen 得 $n\|z\|_c^2\le72\log(1/\Pr(B))$。取 $B$ 为单侧偏离事件，并用 $c_h\ge m_h$ 即得 (C)。这是先验和观测的联合界。

令
$$
 P_i(\theta)=\sum_{h\in J_i}(1-h/d)X_h e^{i(h-p_i)\theta}.
$$
沿用 [sparse-lift.md 第 3.1 节](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/sparse-lift.md) 的频带分离。下面说明两处变化。

* 用单位复指数向量测试 $T(X)$，所得多项式的上确界至多一。用 $V_{\lfloor d/8\rfloor}=2F_{2\lfloor d/8\rfloor}-F_{\lfloor d/8\rfloor}$ 在 $\lfloor2d/3\rfloor$ 处截取，算子代价至多三。保留下来的非 $J_i$ 坐标记为 $N$，在移去公共相位 $e^{iC\theta}$ 以前计算其上确界。频率为绝对值小于 $d$ 的整数，系数乘子模至多一。由 (C) 及 $8d$ 点网格插值，$\mathbb E\|N\|_\infty^2\lesssim S_0\log(4d)/n\lesssim_{C_0}1$。只需要有界。网格插值用 $V_{2d}$，离散平均绝对值至多三，因频差小于 $8d$ 不会混叠。
* 对固定 $\theta$，(C) 分别用于实部和虚部，给 $\Pr(|P_i|>u)\le4\exp[-cnu^2/S_i]$，空带忽略。按 (A) 排序后，在 $u=v/q$ 处并集上界为 $4\sum_{i=1}^K(ei)^{-cv^2/C_0}$。$v$ 大于固定常数后此和至多 $C e^{-c'v^2}$。积分得 $\mathbb E\max_i|P_i(\theta)|^2\lesssim_{C_0} q^{-2}$。

记 $M=3+\|N\|_\infty$。有 $\|\sum_i e^{iH'b_i\theta}P_i(\theta)\|_\infty\le M$。对 $z_i=e^{iH'b_i\theta}P_i(\theta)$，频带分离给 $\sup_x|\sum z_i e^{ib_ix}|\le C M$。先对 $\pm x$ 取平均，再对实部和虚部分别用 v11 引理。最大的 $q$ 项之和控制对应平方和除以最大项，其余项平方和至多 $C M^2/q$。因此
$$
 \sum_i |P_i(\theta)|^2\lesssim M\max_i|P_i(\theta)|+M^2/q .
$$
由 Cauchy–Schwarz、Parseval 及带内 $1-h/d\ge1/4$ 得 $\mathbb E\sum_{h\notin P}X_h^2\lesssim 1/q$。带外逐坐标积分 (C) 给 $\mathbb E\sum_{h\in P}X_h^2\lesssim S_0/n\lesssim 1/q$。这就控制了任意有限先验的贝叶斯风险。投影后的规则在固定标准高斯参考测度的 $L^2$ 中构成弱紧凸集，各参数风险可由截断似然比给出弱下半连续性，有限参数风险上集分离及有限交性质给出极小极大上界。另有逐坐标收缩界 $\mu_S\le18g$，合并即 (B) 的上半边。

**频率是否必须为整数。** 原稿中取 $0\le l<H'$ 的离散平均时应注明 $H',p_i$ 为整数，构造出的尺满足此条件。若第 5 节按字面也允许实数，则补下面一步即可。取光滑函数 $\chi$ 在 $[-4,4]$ 为一，在 $[-8,8]$ 外为零，记 $k$ 为其逆 Fourier 变换，约定 $\chi(\xi)=\int k(t)e^{-i\xi t}dt$。置 $t_l=(x+2\pi l)/H'$。对任意实 $s\in[0,4U]$，
$$
 \frac{2\pi}{H'}\sum_{l\in\mathbb Z} U k(Ut_l)e^{is t_l}=1.
$$
事实上左侧作为 $x$ 的周期函数，第 $m$ 个 Fourier 系数是 $\chi((mH'-s)/U)$，只有常数项为一。由 $|k(t)|\lesssim(1+t^2)^{-1}$ 和网格步长 $2\pi U/H'<1$，上式权重绝对值之和一致有界。把这一平均施加在 $\theta+t_l$ 的带内多项式，因 $b_i$ 为整数，恰好留下 $e^{ib_i x}$。Parseval 只逐带使用，$|P_i|$ 不受带首实数相位影响。故实数带首也成立。

### 1.2 下界及由此得到的简化

下述符号检验在本稿多次使用。任意 $u_h\ge0$ 满足 $n m_h u_h\le1$ 和 $\sum u_h\le C_1/\log(4d)$，则
$$
 \mu_S\ \gtrsim_{C_1}\ \sum_h\frac{\omega_h}d u_h .               \tag{D}
$$
在 $7I_d/4$ 处叠加独立符号乘 $\epsilon\sqrt{u_h}$。$2d$ 阶循环嵌入的特征值符号系数绝对值至多 $2\epsilon\sqrt{u_h}$，范数超过 $1/4$ 的概率至多 $4d\exp[-1/(128\epsilon^2\sum u_h)]$。取 $\epsilon$ 依赖 $C_1$ 足够小，使失败概率至多 $1/16$，坏符号改成基点。每一方向至少 $7/8$ 的边两端合法，观测协方差特征值至少 $3/2$，改一位的观测矩阵平方距离至多 $8\epsilon^2m_hu_h$，相对熵 $O(n\epsilon^2 m_hu_h)$。令总变差至多一半，沿好边检验该符号。任意输出投影到对称 Toeplitz 空间后，判错该符号损失至少 $\omega_h\epsilon^2u_h$。沿各方向平均并求和即得 (D)。

若 $S=\sum_i S_i\ge n/q$，在 $J_i$ 内用 $u_h=1/(q S m_h)$，其余为零。总和 $1/q$，不超过各点上限，且 $\omega_h/d\ge1/2$，故 $\mu_S\gtrsim1/q$。若 $S<n/q$，全体的上限和 $(S+S_0)/n\le(1+C_0)/q=O(1/\log d)$。取全部 $u_h=1/(nm_h)$ 即可应用 (D)，得 $\mu_S\gtrsim g$。这证明 (B)。只对原稿式 (7) 的适用范围而言，甚至只需在原稿已经证明的 $O(1/q)$ 上界之后接上本段下界。

**非空性。** 变重数构造取 $\rho=\lfloor q^{1/4}\rfloor,\ M=\lfloor q^{1/2}\rfloor$ 时，改用原稿第 5 节的 $U$ 只造成相对 $o(1)$ 的变动。粗网格的 $H$ 依实际 $U$ 重新向下取整。带内每个计数至多 $12\rho_i$，带外倒数和 $O(K^2j^4\log^2d)=o(n/q^2)$。没有要求正比例的 $\rho_i$ 取最小值。同样，保留 [review-variable.md](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/review-variable.md) 的一般 $U=\lfloor n\rho/K\rfloor$ 时，$S_i\lesssim U/\rho_i\lesssim n/K$，也满足 (A)。所以在指定点该构造去掉低重数频带的比例条件后仍有 (B)。这里没有将任意样本量下的四段下界推广到无比例条件的情形。

## 2. v10 高斯系数、单步转移与递推

### 2.1 两个恒等式

对实对称增量 $W,V$，$\|W\|_{\rm op},\|V\|_{\rm op}<1$。$n$ 个标准实高斯样本的协方差似然比满足
$$
 \langle\ell(W),\ell(V)\rangle=\det(I-WV)^{-n/2}.
$$
积分中的精度矩阵 $(I+W)^{-1}+(I+V)^{-1}-I$ 正定，用 $I+W$ 左乘及 $I+V$ 右乘得 $I-WV$，无交换性假设。以 $tW,uV$ 展开，核只依赖 $tu$，故各阶正交。阶 $k$ 的似然张量算子 $U_k$ 满足
$$
 \langle U_k W^{\otimes k},U_k V^{\otimes k}\rangle
 =\frac1{k!}\sum_{\pi\in\mathfrak S_k}(n/2)^{\#\mathrm{cycles}(\pi)}
   \prod_{C\text{ 为 }\pi\text{ 的环}}\operatorname{tr}((WV)^{|C|}).
$$
每个乘积由 $W_{i_s j_s}$ 与 $V_{j_s i_{\pi(s)}}$ 逐项配对并求和得到，即环境张量空间的槽位置换，范数一。纯幂张成对称张量空间，因而 $\|U_k\|^2\le(n/2)_k/k!$。取伴随作用于规则的每个中心化分量再相加，给 v10 式 (4)，输入按有序槽位求平方和，不能再乘 $k!$。对单一 $W$，核在 $V=tW$ 的幂级数于 $t=1$ 收敛，逐阶内积等于相应阶平方范数，故确有 $L^2$ 展开。白化后结论在任意正定基点成立。

对 $N$ 个同均值、独立且协方差不超过 $vI$ 的输入，按不同样本的乘积估计多项式。逐个写成真均值与中心化误差的和。每个 $k$ 元样本子集的误差系数是 $Q_k(x')/\binom Nk$，其中 $Q_k=D^k Q/k!$。不同子集的交叉期望因有只出现一次的样本而为零，同子集的张量协方差至多 $v^k I$。故得 v10 式 (5)。此处只需二阶矩。

### 2.2 条件误差与缩放

下文按原稿第 2 节记号，$b=n/N$，$I=J\cup H$，$A_P=\log(4d)\sum_P1/m_h\,/n$。第一列约束和同差性分别给
$\sum_h(t_h-t_h^0)^2\le1$、$\|E(y)_{BB}\|_F=\|y\|_2$。单样本标准化乘积向量的协方差实际上不超过 $8I$，原稿保留 $18I$ 无妨。初估拼接后有
$$
 D=\|p_I-x_I\|^2,\qquad \mathbb E D\le T a'+18|H|/N .
$$
前一项直接用 $c_h\le T\omega_h/d$，不要求各层的 $J$ 相同。

固定真参数、原估计及第一批。设两次验证均值的中心化误差协方差为 $\Sigma_1,\Sigma_2$。若 $v=x_I-p_I$，则
$$
 \operatorname{Var}(V\mid p)=v^\top(\Sigma_1+\Sigma_2)v+
 \operatorname{tr}(\Sigma_1\Sigma_2)
 \lesssim D/N+d/N^2 .
$$
失败概率上界 $O(1/N+d/N^2)=O(d^{-1/4}\log^4d)$ 与 $D$ 无关。61 对取中位数需至少 31 对失败，故为 $o(d^{-3})$。成功时 $(1+D)/2\le1+(\widehat D)_+\le3(1+D)/2$。第一批在 $P$ 上的算子界也成立。每个循环特征值的白化单样本二次型矩阵两种范数都至多 $4\sqrt{\sum_P1/m_h}$。二次型尾界及 $2d$ 个频率的并集给原稿式 (5)，因 $N\ge\log(4d)$ 可吸收线性项，不必限制 $A_P$。

在两个成功事件上，$\alpha^{-2}\asymp C_2 b(1+A_P+D)$。可取 $C_2$ 使 $\alpha\|E(x')\|_{\rm op}\le1/4$，$\alpha\max(1,\sqrt D)\le\epsilon/\sqrt b$。于是 $T_*+\alpha E(x')$ 合法，$C_{x'}\succeq3I/2$，$C_p\succeq7I/8$。算法只检查可算的 $C_p$。给定原估计、第一批和验证批后，$\alpha,p$ 固定，末批仍独立。$F$ 的求导持 $\alpha$ 不变。任取已投影的可测有界 B 规则，局部高斯密度及其有限阶导数受可积函数支配，故系数随基点和缩放联合连续。

### 2.3 余项与合并

$m=\lfloor N/4\rfloor$。对 $k\le m$，
$$
 \frac{(n/2)_k}{k!\binom Nk}
 =\prod_{i=0}^{k-1}\frac{n/2+i}{N-i}\le b^k ,
$$
因为 $i\le N/4$ 且 $b\ge1$。实际均值 $x'$ 处的方差和中把 $Q_k$ 换为 $F_k$ 后，得上界 $2d\mu\sum_{k\ge1}(Cb\alpha^2)^k$。此处用 $C_{x'}$ 下规则的风险。展开基点 $p$ 未必是模型中的完整协方差，但规则投影保证 $\operatorname{Var}_{C_p}f\le d$，因为它距中心的 Frobenius 范数至多 $\sqrt d$。

对 $\ell>m$，$\ell>N/4$，故 $(n/2)_\ell/\ell!\le[e(1+n/(2\ell))]^\ell\le(3eb)^\ell$。白化后的固定增量的 Frobenius 范数及自由方向映射的算子范数均至多 $C\epsilon/\sqrt b$。每项取 $k$ 阶系数产生 $\binom\ell k$，由 $2^\ell$ 控制。选定 $\epsilon$ 后，在稍大邻域仍绝对收敛，平移余项的每阶 Hilbert–Schmidt 范数至多 $\sqrt d\sum_{\ell>m}v^\ell$，$v<1/10$。连同零阶，按方差权求和至多
$$
 C d(m+1)18^m v^{2m+2}\le C d e^{-cN}=o(d/(n\log d)).
$$
这也说明为何所用的上升阶乘仍要含 B 的 $n$，不能换成末批 $N$。

先算最终投影前的分块损失，再利用总损失投影不增。成功事件之外的归一化损失至多四。前一半滞后可各置 $u_h=1/(nd)$，由 (D) 甚至有 $\mu\gtrsim1/n$。$P$ 初估的无条件损失用 (D) 中 $u_h=1/[(1+A_P)nm_h]$（只在 $P$ 上）控制。合并给略强的单步式
$$
 a\ \le\ C_*\mu\{ b(1+A_P)+b^2 |H|/n+bTa'\}.                   \tag{E}
$$
$D$ 只在成功事件上以 $(\widehat D)_+$ 替代，随后用非负性及无条件 $\mathbb E D$ 上界。故反馈项确实不含 $1+A_P$ 或 $|H|/n$。

### 2.4 原稿第 1、3 节的结论

$v7$ 在指定点所需的 $\mu\gtrsim g/\log(4d)$ 可直接用 (D) 对最优预算除以 $\log(4d)$ 得到。末层使用 $\lfloor n/4\rfloor$ 个样本时，预算至多变为 $5g$，故归一化风险为 $O(\mu\log(4d))$。原稿总样本不超过 $3n/4$，固定 $p=1/\gamma>1$ 时各批满足下限。按 $T_t=1/(16C_*b_t\mu)$ 划分，反馈积至多 $16^{-t}$。$y=(\mu\tau_h)^{-1}$ 的坐标进入求和须 $b_t>y/(16C_*)$，所以须 $t+1>c y^{1/p}$。用 $(t+1)^{2p}\lesssim_p 4^t$ 即得式 (1)。首个推论的积分可写成 $\min(1,u^s)=s\int_0^1 v^{s-1}\mathbf1_{\{u>v\}}\,dv$。完整对数比值若成立，则 $\mu\lesssim g/\log d$，指数的方向正好给原稿式 (2)。


## 3. 第 4 节的简化可能严格损失

式 (6) 的右侧连续严格递减，在 $1$ 时大于一，在 $1+d/n$ 时不大于 $1+d/n$，故有唯一根 $z$。由 $R=\mu_A/\mu_B\le18g/\mu$ 和原稿式 (1)，若 $R>C'z$，取 $c(C'/18)^\gamma\ge1,\ C'>C$ 即矛盾。

当 $\tau_h>z/g$ 时，式 (6) 的指数因子大于 $e^{-1}$，故这组的 $\sum w_h/n\le e(z-1)$。集合 $D=\{\tau_h\le z/g,\ m_h>2z\}$ 满足 $(d-h)/d=m_h/\tau_h>2g$，即使 $h=0$ 也有 $\omega_h/d>2g$。若 $D$ 的上限和至少一，在此集合内装满一便与最优值 $g$ 矛盾。于是全体 $D$ 可同时达到上限，每坐标至少贡献 $g/(nz)$，得 $|D|\le nz$。

对每个 $u\ge1$ 可在 $m_h\le u$ 处取零初估，标准化误差平方和至多 $2u$。余下项按 $w_h$ 分类，取 $N=\lfloor n/3\rfloor$，在 (E) 的证明里把 $Ta'$ 替换为 $2u$ 得
$$
 R\lesssim\inf_{u\ge1}\left(u+\frac1n\sum_{m_h>u}w_h\right).
$$
取 $u=2z$ 重得上述比较。下面说明这条直接界与 $z$ 的差距可以大于对数。

### 3.1 一对真实非镜像尺

取充分大的偶数 $j$，令 $k=j^4/2$，$d=4k^2$。设
$$
 S=\{0,\ldots,k-1\}\cup\{k,2k,\ldots,(k-1)k\}\cup\{k^2-1\},
 \quad A=4S\oplus\{0,1,3\},\quad B=4S\oplus\{0,2,3\}.
$$
低尺每个滞后可由右侧最近的 $k$ 倍数或末端点减去不足 $k$ 的余量。除了首块内部、倍数间及涉及末端点的 $O(k)$ 种滞后，其余每个滞后恰有一次表示，因为首块到正倍数的差区间彼此不交。同差性由两个掩码互为反射及直和唯一得到。$A$ 含一而 $B$ 不含一。反射 $A$ 后，基点集换成 $4(k^2-1-S)$，与 $4S$ 不同，因为 $1\in S$ 而 $k^2-2\notin S$，故 $B$ 也不是 $A$ 的镜像。两尺点数 $6k\le j^6$。

设 $r_y=m_y(S)$，约定 $r_{k^2}=0$。精确重数为
$$
 m_{4y}=3r_y,\qquad m_{4y+s}=r_y+r_{y+1}\quad(1\le s\le3).
$$
故两尺完整，除 $O(k)$ 个例外，依次为 $3,2,2,2$。取 $u=3$ 的直接比较为 $O(1+k/n)=O(1)$，而式 (6) 的根满足
$$
 \boxed{\quad z\sim \sqrt{\frac92\,\Gamma(1+1/\gamma)}\,\sqrt{d/n} .\quad}       \tag{F}
$$
先注意 $g\to2$，因为最前 $4n$ 个正滞后中可取 $3n$ 个非例外，各放 $1/(3n)$，且 $n/d\to0$。式 (6) 若有界，则非例外项总贡献至少为常数乘 $d/n$，矛盾，故 $z\to\infty$。又 $z\le1+d/n$，故 $z/d\to0$，$zk/d=o(1)$。令 $l=d-h$，乘式 (6) 两边以 $nz/d$。常数项移至左侧，右侧忽略或补回 $O(k)$ 项只影响 $o(1)$。分模四剩余类作 Riemann 和，四类的重数分别为 $m=3,2,2,2$，且 $w_h=1$。每类的极限是
$$
 \frac14\int_0^\infty e^{-(v/(2m))^\gamma}\,dv=\frac{2m}4\Gamma(1+1/\gamma).
$$
被积函数单调且尾部有统一可积上界，故可取无穷上限。合计即得 $nz(z-1)/d\to(9/2)\Gamma(1+1/\gamma)$。和 v7 通用界取较小者后不会出现这一多项式损失。

### 3.2 有限交叉核算

独立枚举全部有向点对的非负差，取 $\gamma=1/2$，按 $\omega_h$ 降序填充得到 $g$，二分 40 次计算式 (6)。$k=4,8,18,32,50,72,98,128,162,200$ 共十组，均核实完整、同差、非镜像及 $\#\{m_h>3\}\le24k$。样本数按 $d^{5/8}$ 四舍五入，表中 $d=256,65536$ 恰为指定整数点。以下数值仅检验组合和公式，未计算真实极小极大风险。

| $k$ | $d$ | $n$ | $\#\{m_h>3\}$ | $g$ | $z$ | $z/\sqrt{d/n}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 256 | 32 | 78 | 1.4751 | 4.9458 | 1.7486 |
| 32 | 4096 | 181 | 366 | 1.8410 | 9.7578 | 2.0512 |
| 128 | 65536 | 1024 | 1518 | 1.9503 | 19.0241 | 2.3780 |
| 200 | 160000 | 1789 | 2382 | 1.9656 | 23.4122 | 2.4756 |

## 4. 第 6 节的加强及逐项方法的边界

令 $\phi:[0,\infty)\to[0,\infty)$ 连续严格递增，$\phi(0)=0$ 且无界，写 $f=\phi^{-1}$。原稿逐层选阈值、用反馈乘子展开的证明，可以用
$$
 \exp[-\phi(c y)]\,\mathbf1_{\{y<C\log\log(4d)\}},\qquad y=(\mu\tau_h)^{-1}        \tag{G}
$$
替代式 (1) 的指数因子，只要
$$
 \int_1^\infty\frac{du}{f(u)}<\infty .                            \tag{H}
$$
常数可依赖 $\phi$。若要求展开后的每个坐标系数对所有 $y>0$ 都统一受 $C\exp[-\phi(c y)]$ 控制，并将末层的通用对数余项压至常数，则 (H) 还是必要条件。

**充分性。** 令 $L_*=\lceil4\log\log(4d)\rceil$，$0\le t<L_*$。设
$$
 F_t=\min\{f(t+1),2^t,L_*\},\qquad N_t=\lfloor\delta n/F_t\rfloor .
$$
因为 $\sum_{t<L_*}1/F_t\le\sum_{k\ge1}1/f(k)+2+1<\infty$，可选固定 $\delta$ 使三批总开销至多 $n/2$。充分大时 $b_t=n/N_t\le 2F_t/\delta$，各批满足原稿下限。仍取反馈 $1/16$。若某坐标进入第 $t$ 层的收费项，则 $y<16C_*b_t\le C F_t$，从而 $\phi(y/C)\le t+1$ 且 $y<C L_*$。其折后系数至多 $C16^{-t}4^t=C4^{-t}$，求尾即得 (G)。此外所有常数项的和有界，末层照旧吸收。取 $f(u)=u\log^{1+\epsilon}(eu)$ 于 $u\ge1$，向下连续延拓，就可用 $e^{-c y/\log^{1+\epsilon}(e+y)}$，其中 $\epsilon>0$ 固定。原稿第 6 节相当于 $\epsilon=1$。

**必要性的准确含义。** 只考查如下展开方式。每层可独立设正阈值 $x_t=1/(\mu T_t)$，形式反馈 $\lambda_t=C_*b_t/x_t$，累计乘子 $p_0=1,\ p_{t+1}=p_t\lambda_t$。$b_t\ge1$ 且 $\sum_t1/b_t\le1$。层数 $l$ 可以变化。假定
$$
 \sum_{t<l}p_t b_t^2\mathbf1_{\{y<x_t\}}\le C e^{-\phi(c y)}
 \quad\text{对所有 }y>0,\qquad p_l\lesssim1/\log(4d).
$$
令 $A_t=\log(eC/p_t)$，增大 $C$ 使 $C\ge1$。逐项令 $y\uparrow x_t$ 得 $A_t\ge1$ 且 $x_t\le f(A_t)/c$。于是
$$
 A_{t+1}-A_t=\log\frac{x_t}{C_*b_t}\le\frac{f(A_t)}{c C_* b_t}.
$$
对正增量用 $1/f$ 递减，对非正增量直接用积分非正，得
$$
 \int_{A_0}^{A_l}\frac{du}{f(u)}
 \le\frac1{c C_*}\sum_{t<l}\frac1{b_t}\le\frac1{c C_*}.
$$
$A_l\to\infty$ 即得 (H)。同一必要性证明只用去掉 $w_h/n$ 后的层费用至少是 $p_t$，故 (E) 中用 $b_t$ 代替部分 $b_t^2$ 无碍。特别 $\phi(y)=y$ 不可行，$\phi(y)=y/\log(e+y)$ 也不可行，后者的逆函数在无穷处同阶于 $u\log u$。这里讨论的是对任意实 $y$ 的逐项统一控制。它没有排除按实际表合并各项、利用更好的末层风险或改变统计论证后得到纯指数乃至常数比较。

## 5. 第 7 节可算出显式上界的首项

取 $\rho=M=\lfloor j/20\rfloor$，$\rho_i=\rho$，$U=\lfloor n\rho/K\rfloor$。此时步长 $t_i=1$，$D_i=\{0,\ldots,U\}$，$n_b=\min(\rho,U-b+1)$。因而除每带末尾 $O(\rho)$ 个滞后外，每四个坐标恰为 $3\rho,2\rho,2\rho,2\rho$。尾部在 $\sum w_h/n$ 中的总贡献至多 $O(K\rho/n)=o(1)$，带外至多
$$
 O\left(\frac{\log(4d)}n\,[K^2j^4\log^2d+\log U]\right)=o(1).
$$
在其余坐标上，$\rho/\log d\to\infty$，故 $w_h=\log(4d)/m_h$。由 $KU/(n\rho)\to1$ 得
$$
 1+\frac1n\sum_h w_h
 =\left(\frac13+\frac32+o(1)\right)\log d
 =\left(\frac{11}6+o(1)\right)\log d .
$$
带内 $S_i\asymp U/\rho$，总和 $\asymp n$，权重 $\omega_h/d\ge1/2$，故 $g\asymp1$。由 (A)、(B) 有 $\mu_S\asymp1/q$。这一步也可直接使用变重数稿已证明的四段式。主贡献坐标上 $y=O(q/\rho)=o(1)$ 一致成立，所以原稿式 (1) 方括号、第 6 节替换后的方括号以及 (G) 替换后的方括号都有同样的 $(11/6+o(1))\log d$ 首项。式 (6) 右侧先以不带指数的和控制，得 $z=O(\log d)$，故 $z/(g\tau_h)=O(\log d/\rho)=o(1)$，其根也有相同首项。该系数只属于显式和式或正根，式 (1) 外的未知乘法常数仍在，更不能按此推断真实风险比增长。

