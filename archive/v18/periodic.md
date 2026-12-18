# 周期交错的重数表及按步长压缩

2026 年 12 月 18 日。本轮新推导。本页给出一种能使连续分块局部乘积判据失灵的真实同差尺族。每把尺都能以同样的阶改善逐距离估计。本文不以该例声称最坏两尺的风险比能够发散。

## 1. 按步长抽取距离

取正整数 $g<d$，$D=\lceil d/g\rceil$，令 $\mu_t=m_{gt}$，$0\le t<D$。取原矩阵的第 $0,g,2g,\ldots$ 行和列，则任一真实位移压成算子范数至多 $r$ 的 $D$ 阶实对称 Toeplitz 矩阵。这里使用的是主子矩阵这一确定性约束。实际样本中可继续利用**全尺**所有距离 $gt$ 的代表。并不要求某一个余数类的传感器构成完整尺，也不把不同余数类上的随机变量当成独立样本。

反方向，把任一 $D$ 阶位移 $V$ 的系数放在 $gt$ 上，其余滞后置零，记为 $J_g V$。按模 $g$ 排列后为主子矩阵的直和，各块为 $V$ 或其少一行一列的首主子阵，至少有一个完整块。因此
$$
 \|J_g V\|_{\rm op}=\|V\|_{\rm op},\qquad
 \|(J_g V)_{SS}\|_F^2=\sum_{t<D}(2-\mathbf1_{t=0})\mu_t V_t^2 .
$$
完整损失的实际权重为 $(2-\mathbf1_{t=0})(d-gt)$。对 $t\le D-2$，$g(D-t)/2\le d-gt\le g(D-t)$，最后一条只用上界，不能一概写成等于 $g(D-t)$。

在 $1-2|a|+r\ge c_0>0$ 时，以 $T_0+rI/2$ 为基点，取 $\|V\|\le r$ 和 $0<\alpha\le1/4$，则 $T_0+rI/2+\alpha J_g V$ 全都合法，谱下界至少 $c_0/4$。故任一两点比较的 $n$ 样本 KL 上界为
$$
 C_{c_0}\alpha^2n\sum_{t<D}(2-\mathbf1_{t=0})\mu_t |V_t-V'_t|^2 .
$$
上界端的任何逐角线性读数仍可从样本二阶矩提取，系数矩阵的平方 Frobenius 范数用 $\mu_t$ 计算。只要一条风险证明仅用这些约束、完整位移的算子范数和中央区间损失权重，就可以在缩短后的距离轴上重做，不需要 $\mu$ 恰是某把 $D$ 阶尺的重数表。

## 2. 构造

取充分大的整数 $j$，
$$
 d=j^8,\quad n=\lceil j^{5/2}\rceil,\quad r=1,\quad |a|\le 1/2,
 \qquad g=4j,\quad V=j^6,\quad L=V/j=j^5,\quad M=\lfloor L/4\rfloor .
$$
令 $q=\lfloor\log(j)/20\rfloor,\ N=\lceil q^{5/2}\rceil$，按 [v11 引理](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v11/all-coefficients.md) 选不同 $b_i\in[1,\lceil e^{12q}\rceil]$。沿用 [v17 异质构造](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/heterogeneous-example.md) 的
$$
 \rho_i=\begin{cases}
 \lceil j^{5/2}q\sqrt i\rceil&i\le\lfloor N/2\rfloor,\\
 \lceil j^{11/4}\rceil&i>\lfloor N/2\rfloor .
 \end{cases}
$$
**粗位置和普通块。** 取 $H_0=\lfloor d/(4V)\rfloor-1,\ x=\lfloor H_0/4\rfloor,\ e_i=\lfloor 2H_0/3\rfloor+16N^2 b_i$。$H_0\sim j^2/4$，仍有 $N^2e^{12q}+N^{21}=o(H_0),\ \log H_0=o(N^{13})$，故可直接应用 [v13 粗点存在性论证](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v13/sparse-lift.md) 第 2.1 节。禁差 $e_i,e_i+1$ 只从 $x$ 出发，尾块可能造成额外代表的起点已排除，其他每个粗差 $v<H_0$ 至少有 $c(H_0-v)/N^2$ 个普通代表。中部保留 $\gtrsim H_0$ 个普通点。

粗点 $v$ 的低位 $s$ 对应基点 $4(Vv+s)$。普通块沿用 [v15 第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v15/bands.md) 的低位完整尺，点数在 $c V/j$ 与 $V/(10j)$ 之间，低位倒数和 $\lesssim j^2\log d$。首块满格，尾块从 $4V(H_0-1)$ 每四放一点至不超过 $d-4$，最后一点调整至 $d-4$。

**特殊块。** 在 $x$ 放低位 $j\{0,\ldots,M-1\}$。把 $x+e_i,x+e_i+1$ 合并为一块，在 $[0,2V-1]$ 内放全部非 $j$ 倍数，以及 $jt_i$ 的所有倍数，$t_i=\lfloor M/\rho_i\rfloor\ge1$。这个等差序列从合并块的零点开始。记基点集合为 $P$，取
$$
 S_1=P+\{0,1,3\},\qquad S_2=P+\{0,2,3\}.
$$
两掩码有同一有向差多重集，基点最小间隔四，表示唯一。点数满足
$$
   cj^7\le p\le 3\{H_0V/(10j)+(2N+4)V+M\}<j^7 .
$$
两尺标记 1 不同。距离 $4Ve_i$ 的代表左端均在 $d(1/4+o(1))$ 附近，反射后的左端应在 $d(1/12+o(1))$，故两尺非镜像。

在每个物理带 $[4Ve_i,4V(e_i+1)]$ 上，基点差 $4(Ve_i+s)$ 的重数为
$$
 a_i(s)=\begin{cases}
 M,&j\nmid s,\\
 \#(t_i\mathbb Z\cap[s/j,s/j+M-1]),&j\mid s ,
 \end{cases}\qquad 0\le s\le V .
$$
右端低位 $s+jl$ 始终在合并块内。第二行在 $\rho_i$ 与 $2\rho_i$ 之间。禁差与尾块排除规则保证没有其他来源。加掩码后四的倍数上为 $3a_i(s)$，相邻两个倍数之间为 $a_i(s)+a_i(s+1)$。因此只有以下等距子集上重数与 $\rho_i$ 同阶，
$$
             \mathcal D_i=g\big(Le_i+\{0,\ldots,L\}\big).
$$
物理带内其余重数都与 $M$ 同阶。物理带以外仍用普通块及首尾覆盖。按 [v17 复核第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/review-example.md)的进位计数，两个特殊右块的内容不参与该界，故全尺完整，且 $\mathcal D=\bigcup_i\mathcal D_i$ 满足
$$
 \sum_{h\notin\mathcal D}1/m_h\lesssim
 N^2 j^2(\log d)^2+\log V+NV/M\lesssim j^2(\log j)^7.                \tag{1}
$$
$NV/M=O(Nj)$ 是物理带内部高重数距离的总费用。

## 3. 每个实现的精确风险

压到步长 $g$ 后，困难带是 $Le_i+[0,L]$。为避免 $L$ 不是四的倍数，取 $U_0=\lfloor L/4\rfloor$，主带只用 $[0,4U_0]$，其余至多三个端点纳入带外。每条带起点仍为 $L\lfloor 2H_0/3\rfloor+16LN^2 b_i$，间隔单位 $16LN^2>12U_0$，带落在 $[7D/12,3D/4]$。压缩后带外倒数和乘 $\log D$ 为 $o(U_0/\rho_1)$。由 (1)，直接估计所有未入主带的物理距离只付 $O(dj^{-1/2}(\log j)^7)$。

为说明 [v17 多重数公式](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/multiscale-sidon.md) 的上界为何仍可用，固定任一有限先验。给定原始数据取两个独立后验复制，将其位移半差记为 $Z$。压到 $g$ 倍数后仍有 $\|T_D(Z_{gt})\|\le1$。对实向量 $v$，只在 $gt$ 上放入线性测试的系数并应用该文第 2 节式 (3)，给
$$
 \Pr\left(\left|\sum_t v_t Z_{gt}\right|>x\right)
 \le 2\exp\left\{-c n x^2/\sum_t(v_t^2/\mu_t)\right\}.
$$
因此同节对两支的精确提取、超额积分及 Parseval 可直接使用，转回完整平方损失每个滞后最多乘 $2d$。用 $U_0$ 后 $\sigma_i^2=U_0/(n\rho_i)$ 在前半段仍为 $\asymp1/(q\sqrt i)$，后半段 $\asymp j^{-1/4}$。前缀长度 $\asymp q^{2/3}$，前缀能量 $\asymp q^{-2/3}$，尾项 $O(q^{-2/3})$。后验半差期望及有限先验对偶给所需上界。

下界只需前缀。用上述多重数稿第 3 节的实偶窗口，在 $D$ 阶矩阵中每行前 $\lfloor q^{2/3}\rfloor$ 列放独立等概率符号乘 $c\sigma_i$，其余置零。行绝对值和 $\lesssim c$，取 $c$ 充分小后算子范数至多一。用第 1 节方式按 $J_g$ 提回原矩阵。单格翻转 KL 至多 $C n\rho_i c^2\sigma_i^2/U_0=O(c^2)$，全矩阵损失由连续 $U_0$ 个余数的余弦正交性下界为 $c'd/U_0$ 乘各格平方误差和。这里 $d-gt\gtrsim d$。给出其他格再二点检验即可，行数 $\asymp U_0$。综上，对共同表的全部实现
$$
 \boxed{\mathcal M_S\asymp d/(\log j)^{2/3},\qquad
                      G_{\rm coord}\asymp d .}
$$
后一式由主带逐距离方差和 $\asymp q^{1/4}$ 且损失权重 $\asymp d$ 得出。这一族保留 v17 的风险阶，但困难距离之间现在相隔 $4j$，且每条困难带的物理长度增加约 $j$ 倍。

## 4. 直接按物理距离分块的局限

考虑[活动坐标判据](active-grid.md)的局部乘积部分，允许任意 $128\le U\lesssim L_0\asymp j^{15/2}$、任意上界舍弃集 $E$ 满足 $F_E\lesssim nL_0$，下界另删任意 $|J|\le c U/\log(4d)$ 个滞后。记 $Q'_k$ 为去掉 $J$ 后的重数和除以 $U$。则不论上界还是否要求 $\log(2Kn)$ 条件，均有
$$
             \max_{k\in I} B_k Q'_k/U\longrightarrow\infty .
$$
事实上第一物理带的中段 $[4Ve_1+V,4Ve_1+3V]$ 内有 $\asymp V/g$ 个困难距离，倒数和 $\asymp j^{5/2}/q$，预算在该段只能舍弃 $O(j^2)$。将剩余这些点指派给距其最近的粗中心 $kU$，均有 $t_s\ge1/5$，且中心不出界。若 $U\le V$，至多 $O(V/U)$ 个中心被用到，故有一行 $B_k\gtrsim U/(g\rho_1)$。它的小窗口仍在带内，除掉 $J$ 和 $g$ 的倍数后有 $\gtrsim U$ 个重数至少 $M$ 的位置。于是乘积比至少为 $c'M/(g\rho_1)\asymp j^{3/2}/q$。若 $U>V$，有一行 $B_k\gtrsim j^{5/2}/q$。小窗内剔除 $J$ 和所有 $g$ 倍数，仍有 $\gtrsim U$ 项，由 (1) 和 Cauchy 得 $Q'_k\gtrsim U/(j^2(\log j)^7)$，故乘积比至少为 $c'\sqrt j/(\log j)^8$。

上述论证先固定了例外预算。[独立复核第 2 节](review-comb.md)又处理了自适应上限。所有小窗去掉困难位置和 $J$ 后仍有固定比例的普通位置。逐窗 Cauchy 加上小窗不交给 $G_I(Q')\lesssim (d/n)j^2(\log j)^7$，因此即使放宽到 $U+F_E/n\lesssim L_0+G_I(Q')$，仍有 $U=o(d)$，且第一带舍弃的倒数和只有 $O(j^2(\log j)^7)$，原两段证明继续成立。该例也没有排除 v16 由其他判据比较两把尺的可能性。它显示在寻找同一张表的精确风险时，只调连续分块的长度可能遗漏关键信息。
