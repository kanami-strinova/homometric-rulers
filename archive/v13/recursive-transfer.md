# 递推转移与重数表上的指数权重

2026 年 12 月 17 日，v12 发布后的工作稿。Codex 推导。固定分割、变动分割及指数权重均已作 AI [独立复核](review-recursion.md)。第 4、5、7 节是复核后的进一步推导，尚待另审。全文未经人类审稿或形式化验证。

## 1. 结论

取 [稀疏构造稿](sparse-lift.md) 的实高斯模型与 $G,m_h,\omega_h$，仅固定 $d=j^8,n=j^5,a=0,r=1$。对任意两把完整同差尺，无需连续段、频带结构或点数上限，令
$$
 \mu=\mathcal M_B(n)/d,\qquad g=G(n)/d,\qquad
 c_h=(2-\mathbf1_{h=0})m_h,\quad
 \tau_h=d c_h/\omega_h=d m_h/(d-h),\quad
 w_h=\min(1,\log(4d)/m_h).
$$
对每个固定 $0<\gamma<1$，存在只依赖 $\gamma$ 的正常数 $C,c$，使充分大 $j$ 时
$$
 \boxed{\displaystyle
 \frac{\mathcal M_A(n)}{\mathcal M_B(n)}
 \le C\left[1+\frac1n\sum_{h=0}^{d-1}
 w_h\exp\{-c(\mu\tau_h)^{-\gamma}\}\right].}                 \tag{1}
$$
可将右边的 $\mu$ 换成它的任意已证上界，如 $\min(1,18g)$。原式中的 $\mu$ 是固定设计的极小极大风险，允许用在证明存在性的规则中。此式不能保证右端对全部重数表有界，应和 [v7 的通用对数界](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v7/upper.md) 取较小者。

直接推论有两条。

* 若固定 $s>0$，$\frac1n\sum_h w_h\min(1,(\mu\tau_h)^s)=O(1)$，则风险比有界。因指数因子至多 $C_{s,\gamma}\min(1,(\mu\tau_h)^s)$。也可以要求 $\frac1n\sum_{\tau_h>y/\mu}w_h\le C_1(1+y^{-b})$ 对所有 $y>0$ 成立，其中 $b,C_1$ 固定，取 $s>b$ 积分即可。
* 若有一列尺对达到完整对数 $\mathcal M_A/\mathcal M_B\gtrsim\log d$，则 $\mu\lesssim g/\log d$。由 (1)，任意固定 $0<\gamma<1$ 均须有
$$
 \frac1n\sum_h w_h
 \exp\{-c'(\log d/(g\tau_h))^\gamma\}\gtrsim\log d .       \tag{2}
$$
其中 $c'>0$ 可依赖所假设的比值下界常数。这是对反例的必要条件，式 (2) 不保证尺对存在。

## 2. 单步不等式

预先把滞后分为 $P,H,J$，$I=H\cup J$。置
$$
 A_P=\frac{\log(4d)}n\sum_{h\in P}m_h^{-1},\quad
 T=\max_{h\in J}\tau_h\ \ (\max\varnothing=0).
$$
设已经有独立的 A 端完整估计，归一化最坏平方风险为 $a'$。再给三批独立的 A 样本，每批 $N$ 个，$n/(\log d)^2\le N\le n$。写 $b=n/N$。可构造新估计，其归一化最坏平方风险满足
$$
 a\le C_*\mu\{b^2(1+A_P+|H|/n)+b T a'\}.                   \tag{3}
$$
$C_*$ 是不依赖分割或 $b$ 的绝对常数。特别是误差反馈项 $bTa'$ 没有乘 $A_P$ 或 $|H|/n$。

### 2.1 拼接与验证

用 $x_h=\sqrt{c_h}(t_h-t_h^0)$，$E(y)=T_{\rm mat}((y_h/\sqrt{c_h})_h)$ 表示 Toeplitz 位移，这里 $T_{\rm mat}$ 是将滞后变为矩阵的映射。$\|E(y)_{BB}\|_F=\|y\|_2$。令 $Z$ 为 A 单样本在各距离的乘积平均，减去中心后乘 $\sqrt{c_h}$。有 $\mathbb E Z=x$，$\operatorname{Cov}Z\preceq18I_d$，由高斯配对和协方差算子范数至多二即得。所有输出都可正交投影到以单位矩阵为中心的闭 Toeplitz 算子球，投影采用 Frobenius 距离。

用原估计取 $J$ 上的初值，用第一批 $Z$ 平均取 $P,H$ 上的初值，合称 $p$。仅分析时设 $x'=(p_P,x_I)$。有
$$
 D=\|p_I-x_I\|_2^2,\qquad \mathbb E D\le T a'+18|H|/N .           \tag{4}
$$
条件于原估计与第一批，验证批分成 61 对不交子批，各子批 $\lfloor N/122\rfloor$ 例，每对用两份均值求
$V=\langle\bar Z_I^{(1)}-p_I,\bar Z_I^{(2)}-p_I\rangle$。
其条件均值为 $D$，由独立性及协方差界，方差至多 $C(D/N+d/N^2)$。故偏离超过 $(1+D)/2$ 的概率至多 $C(1/N+d/N^2)$。中位数 $\widehat D$ 失败率至多 $2^{61}[C(1/N+d/N^2)]^{31}=o(d^{-3})$，因 $n=d^{5/8}$。成功时 $1+(\widehat D)_+\asymp 1+D$。

将 $P$ 初估误差作 $2d$ 阶循环嵌入。每个特征值均是误差的一个线性组合，原始滞后单位中系数模至多二。对应单样本白化高斯二次型的 Frobenius 范数至多 $C\sqrt{\sum_P1/m_h}$，算子范数也至多这个数。高斯二次型尾界和并集界给出，除去 $O(d^{-3})$ 的概率，
$$
 \|E(x')\|_{\rm op}
 \le 1+C\sqrt{\textstyle\sum_P1/m_h}
 \left(\sqrt{\log(4d)/N}+\log(4d)/N\right)
 \le 1+C'\sqrt{b A_P}.                                          \tag{5}
$$
最后一步使用 $N\ge\log(4d)$，不要求 $A_P$ 有界。

### 2.2 从 B 的决策函数构造当前估计

取 $T_*=7I_d/4$，设
$$
 \alpha^{-2}=C_2 b(1+A_P+(\widehat D)_+),\qquad
 C_y=(T_*+\alpha E(y))_{BB}.
$$
$C_2$ 是足够大的绝对常数。在两个成功事件上，$\alpha\|E(x')\|_{\rm op}\le1/4$，且 $\alpha\max(1,\sqrt D)\le\epsilon/\sqrt b$，$\epsilon$ 可任意预先固定得足够小。故 $T_*+\alpha E(x')$ 在参数球内，$C_{x'},C_p\succeq(7/8)I$，这里 $\|E(p-x')_{BB}\|_{\rm op}\le\sqrt D$。只需实际检查 $C_p$，若失败输出中心。

固定 B 上 $n$ 样本的一条已投影的有界规则 $f$，风险至多 $2d\mu$。令 $F(y)=\mathbb E_{C_y}f$。条件于以上三批之中的前两批及原估计，$p,\alpha$ 已固定。用 $F$ 在 $p$ 展开到 $m=\lfloor N/4\rfloor$ 的 Taylor 多项式 $Q$，每个同次项用末批中不同样本的 $(p_P,Z_I)$ 之积平均估计。高斯积分在正定锥内逐阶可微，系数对基点及缩放联合连续，规则可测。整个论证不实际抽取任何 B 数据。

以下使用 [v10 正文](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v10/main.tex) 式 (4)、(5) 和 [系数证明](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v10/appendix.tex)。令下标 $k$ 表示 $k$ 阶导数除以 $k!$，限制自由方向在 $I$。上述多项式估计条件均值为 $Q(x')$，方差至多
$$
 \sum_{k=1}^m\frac{18^k}{\binom Nk}\|Q_k(x')|_I\|_{\rm HS}^2.
$$
将 $Q_k$ 换成 $F_k$，系数界给上界 $2d\mu\sum_{k=1}^m(C b\alpha^2)^k$，因为
$(n/2)_k/[k!\binom Nk]=\prod_{i=0}^{k-1}(n/2+i)/(N-i)\le b^k$，其中使用上升阶乘。对 $\ell>m$ 有 $(n/2)_\ell/\ell!\le (3eb)^\ell$。在 $p$ 白化后固定增量 $x'-p$ 的像及自由方向映射算子范数均至多 $C\epsilon/\sqrt b$。把 $F$ 在 $p$ 的尾项平移，结合 $\binom{\ell}{k}\le2^\ell$，得到
$$
 \|(F_k-Q_k)(x')|_I\|_{\rm HS}
 \le \sqrt d\sum_{\ell>m}(2\sqrt{3e}\,C\epsilon)^\ell,\qquad 0\le k\le m .
$$
零阶为输出范数。公比 $v<1/10$，稍大邻域也收敛，故可逐项求导。加权平方余项连同零阶至多 $C d(m+1)18^m v^{2m+2}=o(d/n)$。注意这里使用的是 $n/N$，没有将 B 的样本数误换成 A 的末批大小。

### 2.3 总风险

输出减去 $T_*$ 再除以 $\alpha$，只保留 $I$ 上的滞后，拼入 $P$ 初估，恢复中心后投影。成功时 $I$ 的条件风险至多 $C\alpha^{-2}d\mu$，由 (4) 和成功时的 $\widehat D$ 界可按无条件 $\mathbb E D$ 控制。失效贡献为 $O(d^{-3})$ 倍的归一化常数，可由单尺预算下界吸收。具体地，$m_h\le d$，对前一半的滞后各分 $1/(nd)$ 得 $g\gtrsim1/n$。[v7](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v7/upper.md) 即使只给 $\mu\gtrsim 1/(n\log d)$ 也足以吸收指数余项和 $d^{-3}$。

$P$ 的无条件风险至多 $C\sum_P\omega_h/(Nm_h)\lesssim b(1+A_P)d\mu$。后一式是在 B 上以 $T_*$ 为中心、各 $h\in P$ 放独立符号乘 $\epsilon/\sqrt{(1+A_P)n m_h}$。符号幅度平方和至多 $\epsilon^2/\log(4d)$，循环嵌入与有界和尾界保证至少 $15/16$ 的符号合法，坏符号改成基点。每方向至少 $7/8$ 边两端合法，单边高斯相对熵 $O(\epsilon^2)$。按符号配对检验并相加即得。结合 (4) 即为 (3)。

## 3. 变动分割

取 $p=1/\gamma>1$，$L=\lceil 4\log\log(4d)\rceil$，取 $\delta>0$ 使 $3\delta\sum_{i\ge1}i^{-p}\le1/2$。每层 $0\le t<L$ 三批各 $N_t=\lfloor\delta n/(t+1)^p\rfloor$ 个样本，均满足单步要求，且 $b_t=n/N_t\le (2/\delta)(t+1)^p$。末层 $L$ 另用 $\lfloor n/4\rfloor$ 个独立样本做 v7 的收缩估计，归一化风险 $a_L\le Cg\lesssim\mu\log(4d)$。这些样本跨层全部不交。

对每层设 $T_t=1/(16C_* b_t\mu)$。取 $J_t=\{\tau_h\le T_t\}$，其他滞后按 $w_h$ 由一或由 $\log(4d)/m_h$ 取到，分别放入 $H_t,P_t$。从末层向前递推得到
$$
 a_t\le C_*\mu b_t^2\left[1+\frac1n\sum_{\tau_h>T_t}w_h\right]+\frac1{16}a_{t+1}.
$$
展开后，末层贡献至多 $16^{-L}a_L=O(\mu)$。固定 $h$ 只在 $t+1>c_3(\mu\tau_h)^{-1/p}$ 时可能进入求和。故其总系数（除去 $\mu w_h/n$）至多
$$
 C\sum_{t+1>c_3(\mu\tau_h)^{-1/p}}16^{-t}(t+1)^{2p}
 \lesssim \exp[-c_4(\mu\tau_h)^{-1/p}].
$$
这证明 (1)。所有尺度关于数据的选择只用验证批，设计分割用到的 $\mu$ 可用已知上界替代，此时最后的指数权重也相应改变。

## 4. 去掉未知风险以后的效果

写 $R=\mathcal M_A/\mathcal M_B$，由 $\mu\le18g/R$ 可得一个只用重数表的版本。定义 $z$ 为唯一正根
$$
 z=1+\frac1n\sum_h w_h\exp[-(z/(g\tau_h))^\gamma].               \tag{6}
$$
左边递增、右边递减，在 $[1,1+d/n]$ 上二分即可。将 $R$ 代回 (1)，若 $R>C'z$，取 $C'$ 大到使 $c(C'/18)^\gamma\ge1$ 且 $C'>C$，便得到 $R\le Cz$，矛盾。所以 $R\lesssim z$。

**这个简化本身不能算一般对数缺口的突破。** 事实上 (6) 的量级不会优于一个已有的简易分割策略。$\tau_h>z/g$ 的滞后总费用 $\sum w_h/n\le ez$。对 $\tau_h\le z/g$ 且 $m_h>2z$ 的其余滞后，记集合为 $D$。这里 $(d-h)/d=m_h/\tau_h>2g$。若 $D$ 的总预算上限 $\sum_D 1/(nm_h)\ge1$，只在此处用满一即与 $G/d=g$ 矛盾。于是可同时用满 $D$ 中所有单点上限，给
$$
 g\ge\sum_D\omega_h/(dnm_h)\ge |D|g/(nz).
$$
从而 $|D|\le nz$。剩余坐标的 $m_h\le2z$，可直接按第一列平方和不超过一控制。三组在 v10 的逐滞后加权方法中足以推出 $O(z)$ 的比较。在该方法中，$P$ 的算子误差用本文 (5) 的 Frobenius 集中界，平方代价只要 $O(1+A_P)$。也可以直接用本文单步 (3) 的证明，以零为剩余坐标的初估，(4) 中相应一项直接用 $4z$，其余按 $w_h$ 分入 $P,H$。所以递推有意义的用法是代入比 $G/d$ 更尖锐的单尺信息。

## 5. 可允许整条频带里任意缺口的结论

在指定检验点取 $q,K,L$ 和 [构造稿](sparse-lift.md) 相同，改取 $U=\lfloor n q^{1/4}/K\rfloor$。只假定有一组宽频带 $E_i=[C+H'b_i,C+H'b_i+4U]$ 落在 $[7d/12,3d/4]$ 内，$H'>12U$，$b_i$ 满足 v11 频率引理。在这些带的并集 $E$ 内任取子集 $J$，允许有洞、空带或截断。若
$$
 \sum_{h\notin J}1/m_h\le C_0 n/q^2,\qquad
 \max_{h\in J}m_h\le C_0 q^{1-\varepsilon}
 \quad (0<\varepsilon<1),                                      \tag{7}
$$
则同差类中所有实现的风险两两常数可比，无须规定有多少个带能给出低重数下界。

确实，不管带内重数如何分布，[构造稿 §3.1](sparse-lift.md) 的上界只使用带内完整性。在带外 $S_0\log d/n=O(1/q)$，故 $\mu\lesssim \sqrt{UL/n}+1/q+S_0/n\lesssim 1/q$。于是 $J$ 上 $\mu\tau_h\lesssim q^{-\varepsilon}$，而 $|J|/n\lesssim q^{1/4}$。代入 (1) 后这一组总费用为 $O(q^{1/4}\exp[-c' q^{\varepsilon\gamma}])$，其余至多 $O(\log(4d)/q^2)$。这就证明了比较。带内没有要求任何预设比例的坐标达到特定重数，也无须证明 $d/q$ 是这张表的正确风险下界。

这一条件非空。取 [变重数构造](review-variable.md) 的 $\rho=\lfloor q^{1/4}\rfloor$，$M=\lfloor q^{1/2}\rfloor$，宽度用本节的 $U$（只改变相对 $o(1)$ 的量）。允许 $\rho_i$ 在 $[\rho,M]$ 中任意选择。即使没有一条带取最小值，组合计数仍给 $J=E$ 满足 (7)，因为 $K^2j^4\log^2d=o(n/q^2)$。这里特意不调用变重数稿中要求正比例低重数频带的四段下界。

## 6. 另一种分层长度

如 [复核意见](review-recursion.md) 所述，取 $f(k)=k\log^2(ek)$，令 $N_t=\lfloor\delta n/f(t+1)\rfloor$，$\delta$ 足够小，其余不动。因 $\sum 1/f(k)<\infty$，$f(L)=o(\log^2d)$，各批满足单步要求。$y=(\mu\tau_h)^{-1}$ 时，进入求和要求 $f(t+1)>c y$，因而 $t+1\gtrsim y/\log^2(e+y)$。用 $f(k)^2\le C4^k$ 求尾，可将 (1) 的指数权重改为 $\exp[-c y/\log^2(e+y)]$。这仍没有给出纯 $\exp(-cy)$ 界。

## 7. 直接上界仍可损失整个对数的真实尺表

在 [变重数构造](review-variable.md) 中取 $\rho=M=\lfloor j/20\rfloor$，所有 $\rho_i=\rho$，$U=\lfloor n\rho/K\rfloor$。该稿给 $|S|\le j^6$，$\mu\asymp1/q$，所有实现风险比有界。可是在每条频带的中央 $2U-1$ 个坐标上，有 $m_h\asymp\rho$，$\tau_h\asymp\rho$，因此 $w_h\asymp(\log d)/\rho$，$\mu\tau_h\to\infty$。这部分在式 (1) 方括号里的贡献至少为
$$
 c\,K U\,(\log d)/(n\rho)\gtrsim \log d .
$$
反向不等式由全带倒数和 $O(KU/\rho)$ 及带外估计给出。因此即使把真实的 $\mu$ 告知该式，它的右边仍是 $\Theta(\log d)$。第 6 节的加强也有同一问题。换算重数表、优化指数或提高末层精度都不能单靠这个公式解决一般问题。该反例针对显式上界，真实风险比由频带证明确认为常数阶。
