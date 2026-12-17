# 分层风险转移的独立复核

**意见。** 在 $d=j^8,\ n=j^5,\ a=0,\ r=1$、两把尺完整同差的条件下，所提递推成立。可去掉对 $|J|$ 的直接限制。仍须有一个预先固定的分割满足 $A_P\lesssim1,\ |H|\lesssim n,\ \max_{h\in J}dc_h/\omega_h\le T$，以及 $\mu TL$ 充分小，其中 $\mu=\mathcal M_B(n)/d$。本论证没有推出每张表都有这种分割。隐常数允许依赖前两项的固定上限。以下给出容易出错的步骤。

**归一化与样本。** 令 $c_h=(2-\mathbf1_{h=0})m_h$，$\omega_h=(2-\mathbf1_{h=0})(d-h)$，$x_h=\sqrt{c_h}(t_h-t_h^0)$，$E(x)$ 为相应完整 Toeplitz 位移。于是 $\|E(y)_{BB}\|_F=\|y\|_2$。若已经使用 $x$ 坐标，误差 $D$ 必须是普通欧氏平方范数，不能再乘一次 $c_h$。取 $L=\lceil4\log\log(4d)\rceil$，每层三批，各有 $N=N_t=\lfloor n(2^{-t}+1/L)/16\rfloor$ 个独立样本。三批跨层合计至多 $9n/16$，另用 $\lfloor n/4\rfloor$ 个样本作末层估计。充分大时 $b_t=n/N_t\le32\min(2^t,L)$。令 $a_t$ 为第 $t$ 层具体构造的最坏平方风险除以 $d$。v7 式 (2)–(3) 与预算上限的缩放给出 $a_L\lesssim G(n)/d\lesssim(\log d)\mu$，因为 $G(\lfloor n/4\rfloor)\le5G(n)$。

**初估与验证。** 从深层向上计算。把下层完整估计投影回 Toeplitz 算子球，取其 $J$ 坐标，和本层首批乘积平均的 $P,H$ 坐标拼成 $p$。令 $I=J\cup H$，$x'=(p_P,x_I)$ 仅用于分析。单样本标准化乘积向量 $Z$ 满足 $\mathbb E Z=x,\ \operatorname{Cov}Z\preceq18I_d$。写 $b=b_t$，
$$
 D=\|p_I-x_I\|^2,\qquad
 \mathbb E D\le T a_{t+1}+18|H|/N\lesssim T a_{t+1}+b .
$$
验证批分为 61 对不交子批，每个子批 $\lfloor N/122\rfloor$ 个样本。固定真值并条件于首批和下层全部数据，每对用两份均值计算 $V=\langle\bar Z_I^{(1)}-p_I,\bar Z_I^{(2)}-p_I\rangle$。均值为 $D$，方差由两个一次项及协方差乘积迹给出，至多 $C(D/N+d/N^2)$。单对偏离 $(1+D)/2$ 的概率至多 $C(1/N+d/N^2)\lesssim L^2d^{-1/4}$。由条件独立，取中位数 $\widehat D$ 后失败率至多 $2^{61}(CL^2d^{-1/4})^{31}=o(d^{-3})$。成功时 $1+(\widehat D)_+$ 在 $(1+D)/2$ 和 $3(1+D)/2$ 之间。此处只用二阶矩，没有将同一子批平均向量的平方误当作无偏风险。

**可行性与数据依赖。** $S_P=\sum_{h\in P}1/m_h\lesssim n/\log d$。对 $P$ 初估的循环嵌入，按 v10 增补稿的高斯二次型界和并集界，除 $O(d^{-3})$ 概率外，
$$
 \|E(x')\|_{\rm op}\le 1+C(\sqrt{S_P\log d/N}+S_P\log d/N)\lesssim 1+b.
$$
取 $\alpha^{-2}=C_0[(1+b)^2+b(1+(\widehat D)_+)]$。在两个好事件上，充分大的固定 $C_0$ 保证 $\alpha\|E(x')\|_{\rm op}\le1/4$ 且 $\alpha\max(1,\sqrt D)\le\epsilon/\sqrt b$。于是 $T_*+\alpha E(x')$ 合法，$T_*=7I_d/4$。令 $C_y=(T_*+\alpha E(y))_{BB}$，则 $C_p,C_{x'}\succeq(7/8)I$，由 $\|E(p-x')_{BB}\|_{\rm op}\le\sqrt D$ 得到。实际只查 $C_p\succeq(7/8)I$，不满足即输出中心。两个好事件都不用观测。

固定一条 B 上使用 $n$ 个样本、已投影且风险至多 $2\mathcal M_B(n)$ 的有界规则 $g$。条件于下层、首批、验证批后，$p,\alpha$ 均为常数，末批仍独立。须对固定 $\alpha$ 的 $F(y)=\mathbb E_{C_y}g$ 求导，不对数据选出的 $\alpha$ 求导。高斯积分在正定锥内可逐阶微分，其各阶系数联合连续依赖基点及缩放，故规则可测。末批用 $(p_P,Z_I)$ 的不同样本乘积估计泰勒多项式，条件均值为该多项式在 $x'$ 的值。这里没有需要实际生成的 B 样本。

**次数检查。** 令 $m=\lfloor N/4\rfloor$，$Q$ 为 $F$ 在 $p$ 展开到 $m$ 次的多项式。对 $1\le k\le m$，
$$
 \frac{(n/2)_k}{k!\binom Nk}
 =\prod_{i=0}^{k-1}\frac{n/2+i}{N-i}\le b^k.
$$
因此 v10 式 (4)–(5) 中以 $F_k(x')$ 作系数的方差和至多 $2\mathcal M_B(n)\sum_{k\ge1}(C b\alpha^2)^k$。余项必须另算。对 $\ell>m$ 有 $(n/2)_\ell/\ell!\le[e(1+n/(2\ell))]^\ell\le(3eb)^\ell$。在 $p$ 白化后，固定增量和每个自由槽的线性算子范数均至多 $C\epsilon/\sqrt b$。用 $\binom{\ell}{k}\le2^\ell$，
$$
 \|(F_k-Q_k)(x')|_I\|_{\rm HS}
 \le\sqrt d\sum_{\ell>m}(2\sqrt{3e}\,C\epsilon)^\ell,\qquad 0\le k\le m.
$$
零阶取输出范数。取公比 $v<1/10$，在稍大邻域仍收敛，可逐项求导。平方加权总和至多 $C d(m+1)18^m v^{2m+2}=o(d/n)$，由 $N\gtrsim n/L$ 得到。这里 $n<4\ell$ 一般不成立，保留 $b$ 后才正确。

**合并。** 减 $T_*$、除以 $\alpha$ 后保留 $I$，拼入 $P$ 初估，加回中心并投影到闭算子球。好事件中 $I$ 风险至多 $C\alpha^{-2}\mathcal M_B(n)$。$P$ 初估计入无条件风险上界 $C W_P/N\lesssim b\mathcal M_B(n)$，最后一步用 v10 增补稿的符号翻转检验，$A_P=O(1)$，检验样本数取 $n$。失败事件归一化代价 $O(d^{-3})$ 被 $\mu\gtrsim1/n$ 吸收。只在成功事件上用 $\alpha^{-2}\lesssim(1+b)^2+bD$，再用非负性放宽到无条件的 $\mathbb E D$，故
$$
 a_t\le C\mu[(1+b_t)^2+b_t T a_{t+1}].
$$
若 $\mu TL$ 足够小，每个乘子至多 $1/16$。展开得 $a_0\lesssim\mu\sum_{t\ge0}4^t16^{-t}+16^{-L}a_L\lesssim\mu$。这给出所述有条件的常数比较。递推估计量本身无需知道 $\mu$ 的数值。

## 逐层变动分割的续审

复核 recursive-transfer.md，SHA-256 前缀 87F750B8CCAD8ECA。**式 (1) 至 (5) 及两条直接推论均可保留。** 上半篇固定分割的 $A_P,|H|/n$ 上限及 $\mu TL$ 条件不需要带入新版的指数加权上界。由这个上界取得常数比较，仍需控制右侧的加权和。以下给出独立核算。

1. 写 $S=\sum_P1/m_h$。循环嵌入每个频率对应的单样本中心高斯二次型，未白化系数矩阵由不同滞后的正交矩阵组成，Frobenius 范数平方至多 $4S$。真协方差至多 $2I$，白化后两种范数都至多 $4\sqrt S$。因 $N\ge n/\log^2d\gg\log d$，以 $C\sqrt{S\log(4d)/N}$ 代入二次型尾界，平方项和线性项的指数都能超过 $5\log(4d)$。故式 (5) 对所有 $S$ 一致，$S=0$ 时直接成立。验证的单对失败概率则为 $O(d^{-1/4}\log^4d)$，提升至 31 次仍为 $o(d^{-3})$，不依赖 $D$ 和 $|H|$。
2. 成功时 $\alpha^{-2}\asymp C_2 b(1+A_P+D)$。故 $\alpha^2\|E(x')\|_{\rm op}^2\lesssim(1+bA_P)/(C_2 b(1+A_P+D))\lesssim C_2^{-1}$，同时 $\alpha^2(1+D)\lesssim1/(C_2 b)$。前者保证参数合法，后者控制全部泰勒槽。末批估计的余项在缩放前为 $O(d e^{-cN})=o(d/(n\log d))$，与主项一起乘 $\alpha^{-2}$ 即可。这里显式写出较小的余项，可以直接使用稿中的 v7 下界。只在成功事件上取期望，再代入 (4)，所得归一化代价至多
   $$
   C\mu\big[b(1+A_P)+b^2|H|/n+bTa'\big].
   $$
   $P$ 的符号检验中幅度平方和至多 $\epsilon^2 A_P/((1+A_P)\log(4d))$，故逐坐标的检验常数同样统一。加上 $P$ 代价也不改变上式的阶。由 $b\ge1$ 即得 (3)，反馈项没有乘上 $A_P$ 或 $|H|/n$。这里的 $I$ 条件风险是最终投影以前的分块风险，投影后只使用总损失不增，不能另行假定投影会逐块改善。
3. 对固定 $\gamma$，$L^p=o(\log^2d)$，所以充分大时向下取整后各批仍在允许区间。三批总和加末层不超过 $3n/4$。上一层只读独立的下层完整输出，每层最终的投影保证它都可提供任意子集的滞后初值。具体地，$\sum_{J_t} c_h|\widehat z_h-z_h|^2\le(T_t/d)\sum_h\omega_h|\widehat z_h-z_h|^2$，不需要不同层的分割一致。分割由设计及固定风险值决定，与真参数及样本无关。若以已知 $\bar\mu\ge\mu$ 设置阈值，反馈至多 $\mu/(16\bar\mu)\le1/16$。各层可用同一个 B 规则，条件化和可测性与上半篇相同。
4. 对 $\tau_h>T_t$ 的坐标，按两种费用的较小者放置，恰有 $A_{P_t}+|H_t|/n=\sum_{\tau_h>T_t}w_h/n$，相等时任选一侧。设 $y=(\mu\tau_h)^{-1}$，进入该和必须 $b_t>y/(16C_*)$，故 $t+1>c_3y^{1/p}$。由于 $(t+1)^{2p}\le C_p4^t$，几何尾至多 $C_p e^{-c_4y^{1/p}}$。末层 $\log(4d)16^{-L}=O(1)$。由此得到式 (1)，条件方向无误。第一条推论用 $\min(1,z^s)=s\int_0^1 u^{s-1}\mathbf1_{\{z>u\}}\,du$。第二条由 $\mathcal M_A/d\le18g$ 及假定的比值下界得到 $\mu\lesssim g/\log d$，用指数权重对 $\mu$ 的单调递增性即得 (2)。

**可选加强。** 同一证明还允许取 $f(k)=k\log^2(ek)$，$N_t=\lfloor\delta n/f(t+1)\rfloor$。因 $\sum_{k\ge1}1/f(k)<\infty$，$f(L)=o(\log^2d)$，上述样本条件仍成立。进入求和要求 $f(t+1)>c y$，于是 $t+1\gtrsim y/\log^2(e+y)$。当 $t+1\le y$ 时直接比较对数，另一情形显然。用 $f(t+1)^2\le C4^t$ 求尾，可将式 (1) 的指数因子换为
$$
 \exp\!\left[-c\,\frac{y}{\log^2(e+y)}\right],\qquad y=(\mu\tau_h)^{-1}.
$$
该形式对每个固定 $\gamma<1$ 在 $y\to\infty$ 时都衰减得更快。直接设 $\gamma=1$ 所需的调和样本分配不可求和，以上核算未给出纯 $e^{-cy}$ 界。
