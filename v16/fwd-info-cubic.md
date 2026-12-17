# 正向比较只对中间重数支付额外信息

2026 年 12 月 17 日，v15 后研究草案。将[局部重数判据](core.md)的正向中心、[高块掩码](rev-info-forward-mask.md)及[后验复制](rev-info.md)合并。低重数部分的平方 Frobenius 范数至多 $O(n)$，大重数部分用低负载设计。其余部分按点对向辅助试验支付信息代价。为避免单独的中间重数矩阵可能有很大算子范数，对它和先导的和投影。这里**不要求投影在好事件上等于原矩阵**。投影造成的差只需在 Frobenius 范数下与低重数部分同阶。

## 1. 结论

沿用[截权稿](rev-info-weight.md)的坐标、预算 $\mathcal B$、$\lambda>0$、$w'_h=\min(w_h,\lambda)$。固定 $K,L,\Gamma,\tau\ge1$，$d\le K n^L$。$A$ 为分子尺，$D_A(x)=\sum_h V_h x_h$ 是标准化的观测位移。取 $R\subseteq A$，$P_L$ 为 $A\setminus R$ 上的行投影，$D(x)=(D_A(x))_{RR}$。在 $R\times R$ 内按有向条目作保持对称的分割
$$
              D(x)=F(x)+J(x)+N(x),
$$
三个矩阵各自只保留分给它的点对，允许同一距离分给多个部分。写 $F_h,J_h,N_h$ 为每个距离在三个部分的基矩阵，仍按整尺有向重数 $c_h=(2-\mathbf 1_{h=0})m_h$ 归一。对 $F_h\ne0$ 另置 $B_h=F_h/\|F_h\|_F$，令 $\mathcal V=\operatorname{span}\{B_h\}$。要求
$$
 \left\|\sum_h P_LV_h^2P_L\right\|\le c_0n,\quad
 \left\|\sum_{F_h\ne0} B_h^2\right\|\le c_0n,\quad
                  \sup_x\|N(x)\|_F^2\le\tau n .                   \tag{1}
$$
无下标的矩阵范数指算子范数。$c_0=c_0(K,L,\tau)>0$ 可取充分小的固定数。最后一项例如可由每个距离在 $N$ 中至多 $\tau n/r^2$ 个有向条目保证，因为 $\sum_h x_h^2/c_h\le r^2$。记
$$
 \rho_h=\|J_h\|_F^2,\qquad
 e_h=(\rho_h-\Gamma w'_h/\lambda)_+.
$$
则对某个固定的 $\sigma$，
$$
 \boxed{\qquad
      \mathcal M'_A
           \lesssim_{K,L,\tau,\Gamma}\mathcal G'_\sigma
                                +\lambda\mathcal B(e) .\qquad}     \tag{2}
$$
这条式子可替代截权稿的式 (12)。例如，令 $F$ 收下所有 $m_h(R)\ge |R|/(c_0 n)$ 的距离，$N$ 收下其余 $m_h(R)\le\tau n/(2r^2)$ 的距离。非负矩阵行和及第一列界给 (1) 后两条。只有两条门槛之间的距离进入 $J$。比[高块掩码](rev-info-forward-mask.md)的式 (1) 多用了一次局部归一，故两条判据可以分别尝试。

## 2. 高块转移所需的形式

把实对称矩阵空间按 Frobenius 内积作为欧氏空间。取 $k\asymp n$ 份独立高斯观测，协方差 $C_1+Z_1$ 正定且算子范数至多三。$C_1$ 为已知项，$\|Z_1\|\le1$。若
$$
            \operatorname{dist}_F^2(Z_1,\mathcal V)\le K_1 n,      \tag{3}
$$
且 (1) 的第二条成立，则可把观察 $Z_1+\sigma_1 g/\sqrt n$ 的任一有界规则替换为仅用这 $k$ 个样本的规则。这里 $g$ 是整个实对称矩阵空间的标准高斯，$\sigma_1$ 为足够大的固定常数。若目标和输出在同一半径 $R_0$ 球内，替换后的任一点平方风险至多该点原风险的固定常数倍加 $C R_0^2(4dn)^{-4}$。

这是[一步随机中心](fwd-cubic.md)第 1–7 节高块部分的直接推论。为明确使用范围，逐项列出代换。

* 只用高块，$B_h$ 为上述任意实对称 Frobenius 正交归一族。设 $\Pi_{\mathcal V}$ 是正交投影，该稿式 (2) 的第一条换为 $\|(I-\Pi_{\mathcal V})Z_1\|_F^2\le K_1 n$，第二条换为 (1) 的第二条。真实投影分量 $\Pi_{\mathcal V}Z_1$ 无单独算子界要求。该稿式 (5) 至 (7) 的证明只需正交归一、实对称及平方和界。其式 (9)、(13) 的证明把 $\Pi_{\mathcal V} Z_1$ 精确消去或只留下 $(4dn)^{-100}\|Z_1\|_F$ 的误差，故 (3) 足够。$|R|$ 及 $\dim\mathcal V$ 至多 $d$，$\|Z_1\|_F\le\sqrt d$，该稿第 7 节坏集导数的多项式上界原样适用。
* 样本按该稿的固定比例分配至预备、中心及末组。$k/n$ 的固定下界计入常数，$c_0$ 先取足够小。取该稿 $q=\lceil 10^4\log(4dn)\rceil$，其式 (8) 前的 $2q$ 阶矩范数上界可取至多 $1/2$，故坏事件概率可加强为 $(4dn)^{-4}$。
* 第 6 节把 $U_J$ 换成到实对称矩阵空间的恒等读取，仍先对称化。它也是 Frobenius 收缩。目标可以依赖其他参数，平方损失估计只在每个真值用到该点的平移风险。对球外输出裁剪，坏事件至多支付 $4R_0^2$。截断误差可任意小。若 $\mathcal V=\{0\}$，直接用 [v15 矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 即可。

## 3. 后验复制和投影

固定有限先验。令 $k=\lfloor n/4\rfloor$，$C=(T_0)_{AA}$。先用 $k$ 个独立高块样本，以其二阶矩均值减去 $C_{RR}$ 后投影到 $\mathcal V$，得到先导 $U$。由 (1) 及[先导矩界](fwd-info.md)第 2 节，有固定 $K_0$ 使
$$
       \Pr_x(\|U-F(x)\|>K_0)\le(4dn)^{-4}.                         \tag{4}
$$
因为每个 $B_h$ 只读 $F$ 中的条目，$\Pi_{\mathcal V}D(x)=F(x)$，其余两块均不引入该读数的偏差。

侧信息 $S$ 由 $U$、另 $k$ 个原始全尺样本及再 $k$ 个高块样本 $Y_j$ 构成，其余 $m=n-3k\ge n/4$ 个原始全尺样本为 $P$。各批给定真值相互独立。这里的全尺指在 $A$ 的全部点上观测。置
$$
   W(x,U)=\Pi_{1+K_0}(J(x)+U),
$$
其中 $\Pi_t$ 为实对称矩阵按 Frobenius 距离向算子范数至多 $t$ 的球投影。给定 $x,S$，辅助试验 $Q$ 提供相互独立的两项，且与 $P$ 条件独立。
$$
  W(x,U)+\sigma_2 g/\sqrt n,\qquad
  Z_j^0\sim N(0,I_R-\varepsilon W(x,U))\quad(1\le j\le k).
$$
取 $\varepsilon(2+K_0)\le1/4$，对每个固定 $S$ 值，投影不扩张和高斯 KL 给
$$
 D_{\rm KL}(Q_{x,S}\|Q_{x',S})
 \le n\{(2\sigma_2^2)^{-1}+C\varepsilon^2\}
             \sum_h\rho_h(x_h-x'_h)^2 .                           \tag{5}
$$
取 $\varepsilon$ 充分小、$\sigma_2$ 充分大，[截权稿](rev-info-weight.md)第 2 节给出实际 $(S,P)$ 的 Bayes 风险至多两倍任一 $(S,Q)$ 规则的风险加 $C\lambda\mathcal B(e)$。

给定 $x,U$，将 $Z_j^0+\sqrt\varepsilon\,Y_j$ 作为第 2 节的高块样本，$C_1=I_R+\varepsilon C_{RR}$，
$$
                 Z_1=\varepsilon(D(x)-W(x,U)).
$$
它们相互独立，也与全尺的 $k$ 个侧信息样本和 $Q$ 中的平移独立。始终有 $\|Z_1\|\le1/4$，真实协方差正定且算子范数至多三。在 (4) 的好事件上，
$$
  \|J(x)+U+N(x)\|=\|D(x)+U-F(x)\|\le1+K_0 .
$$
因而同一凸投影固定 $J(x)+U+N(x)$，由投影不增距有
$$
 \begin{aligned}
   \|W-(J(x)+U+N(x))\|_F &\le \|N(x)\|_F,\\
   \|Z_1-\varepsilon(F(x)-U)\|_F
             &\le \varepsilon\|N(x)\|_F .
 \end{aligned}                                                    \tag{6}
$$
由 $F(x)-U\in\mathcal V$，(6) 正是 (3) 所需的条件，取 $K_1=\tau$ 即足够。若错误地要求 $\Pi_{1+K_0}$ 在好事件上等于恒等，低重数的 $N(x)$ 会留下无法保证为常数的算子范数。

## 4. 将各独立部分合并

先在理想的第 2 节平移下工作。将该平移除以 $\varepsilon$，与 $Q$ 中的矩阵平移相加，恰为
$$
                   D(x)+\sigma_3 g/\sqrt n,\qquad
          \sigma_3^2=\sigma_1^2/\varepsilon^2+\sigma_2^2 .          \tag{7}
$$
只需把它和 $S$ 的全尺样本合并。写 $l=\lfloor k/2\rfloor$，给实矩阵平移补独立噪声到 $\sigma_3/\sqrt l$，用[联合反演](rev-info-forward-mask.md)第 4 节，在单位协方差和零平移的基点，设计为
$$
 \mathcal B_G(X,t)=(P_L X G,\sqrt l\, t/\sigma_3),
 \qquad
 \mathcal L_G z=(P_L D_A(z) G,\sqrt l\,D(z)).
$$
$G$ 为 $|A|\times l$ 标准圆对称复高斯。忽略向零信号坐标补的噪声也等价。每个非对角点对至少保留一个方向，故 $\mathbb E\mathcal L_G^*\mathcal L_G\succeq l I/2$。由 (1) 的第一条和[矩形矩界](fwd-rectangular.md)，取固定幂阶大于 $\max(1,L)$，则在 $c_0$ 足够小、$n$ 足够大时得到 $\mathcal L_G^*\mathcal L_G\succeq l I/4$ 的概率至少一半。实平移部分是确定设计，不计入偏差。好设计上 $\mathcal L_G^\dagger\operatorname{diag}(1,\sigma_3)$ 范数为 $O(n^{-1/2})$，作用于真实仿射增量的设计后恰得 $x$。于是联合反演给出在全尺样本和 (7) 上估计目标的规则，逐点风险至多足够大固定噪声 $\sigma$ 的原平移规则风险的常数倍加任意小误差。

将这个有界规则视为第 2 节理想平移的函数，固定 $Q$ 给的独立矩阵平移及全尺样本，再作第 2 节的高块替换。条件于 $x,U$，各批所需的独立性已在第 3 节说明。第 2 节的截断和估计量可统一选取，因其平滑前规则有固定界、真实输入 $Z_1$ 有统一 Frobenius 界。对其他数据的可测性也可先用有限简单函数逼近。没有把 $Q$ 中矩阵平移的噪声与替换后高块的估计误差当作两个实际高斯相加。

所有输出投影到加权半径 $R_0=r\sqrt{\max_h w'_h c_h}$ 的球。在 (4) 失败时付 $4R_0^2$。由 (5) 及上述比较，对每个有限先验均得到
$$
     \operatorname{mmse}(x\mid S,P;w')
       \lesssim \mathcal G'_\sigma +\lambda\mathcal B(e)
                            +R_0^2(4dn)^{-4}.
$$
最后一项由[先导矩界稿](fwd-info.md)末段单滞后平移两点下界吸收，再对有限先验取上确界即得 (2)。有界 $n$ 时 $d$ 有界，用同一个两点检验与中心估计即可。空块直接省去。

**常数次序。** 样本分配取固定比例。先使 $c_0$ 允许第 2 节取 $K_1=\tau$ 及第 4 节低行设计。由此固定第 2 节的 $\sigma_1$ 和 (4) 的 $K_0$。再使 $\varepsilon,\sigma_2$ 满足 (5) 的复制要求，最后依 $\sigma_3$ 选整表平移噪声 $\sigma$。$Z_1$ 已含缩放 $\varepsilon$，第 2 节无需按它的倒数重选设计。
