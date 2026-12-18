# 梳形困难距离实例的独立复核

2026 年 12 月 18 日。沿用 v17 异质实例的粗点、掩码和噪声谱，按新参数复算。以下把频带数记为 $N$，物理分块数记为 $K$，困难距离全集记为 $\mathcal D$，避免和 active-grid 中可任选的分区混同。

**结论。** 整数构造成立。沿原距离轴的 active-grid 判据对全部步长均不能给出常数比较，允许 trim-high 的删除也一样。在间隔 $g=4j$ 的子格上则恢复异质频带问题。需要留意两处细节。若只用 $Z_E\log(2Kn)\lesssim n$，不能断言第一带只删去 $o(1)$ 比例。若加入比较所需的费用吸收条件，该断言成立。奇数 $j$ 时压缩后的带宽需取整。

## 1. 整数表

取 $d=j^8$，$n=\lceil j^{5/2}\rceil$，$r=1$，$q=\lfloor\log(j)/20\rfloor$，$N=\lceil q^{5/2}\rceil$，$V=j^6$，$M=\lfloor j^5/4\rfloor$，$g=4j$。令
$$
 H_0=\lfloor d/(4V)\rfloor-1,\quad D_0=\lfloor2H_0/3\rfloor,\quad
 e_i=D_0+16N^2 b_i,\quad x=\lfloor H_0/4\rfloor .
$$
仍有 $N^2e^{12q}+N^{21}=o(H_0)$、$\log H_0=o(N^{13})$，因 $H_0\asymp j^2$。v13 粗点引理适用。普通低位尺 $R$ 满足 $|R|\asymp V/j$、$|R|\le V/(10j)$、$\sum_w1/m_w(R)\lesssim j^2\log d$，因 $\sqrt V=o(V/j)$ 且 $j^2\log d=o(V)$。沿用首尾设置，尾块最后一点位置仍为 $d-4$。

所有低位再乘四。特殊左块用 $j[0,M-1]$，右侧第 $i$ 对合并块用
$$
 A_i=([0,2V-1]\setminus j\mathbb Z)\ \cup\
       ([0,2V-1]\cap jt_i\mathbb Z),\qquad t_i=\lfloor M/\rho_i\rfloor .
$$
其中 $\rho_i$ 取 v17 的前半 $\lceil j^{5/2}q\sqrt i\rceil$、后半 $\lceil j^{11/4}\rceil$，均远小于 $M$。基点相距至少四，首尾完整。两种三点掩码的有向差相同，且直和唯一。点数由中间普通块给下界，由 $3(H_0V/(10j)+(2N+4)V+M)<j^7$ 给上界，故 $p\asymp j^7$。两尺在标记 1 处不同，差 $4Ve_i$ 的所有代表左端除以 $d$ 趋于 $1/4$，反射后趋于 $1/12$，故非镜像。

记 $L_i=4Ve_i$，$E_i=L_i+[0,4V]$。在 $0\le b\le V$ 上，差 $L_i+4b$ 的基点代表数精确为
$$
 N_{i,b}=
 \begin{cases}
 M,&j\nmid b,\\
 \#\big(t_i\mathbb Z\cap[b/j,b/j+M-1]\big),&j\mid b .
 \end{cases}
$$
因为右端低位 $b+js$ 总落在 $[0,2V-1]$，且 $V$ 为 $j$ 的倍数，跨过合并块边界不改变同余。第二行介于 $\rho_i$ 与 $2\rho_i$ 之间，因为 $M/(2\rho_i)\le t_i\le M/\rho_i$，区间计数位于 $\lfloor M/t_i\rfloor$ 和 $\lceil M/t_i\rceil$ 之间。其他普通长度的粗块只可能用粗差 $e_i,e_i+1$，二者只能从 $x$ 起步。尾块末点可能非整格，但尾块左端对应粗差落在 $[e_i-3,e_i+2]$ 的起点已被禁用，含三格缓冲在内均不能贡献。

掩码卷积给 $m_{L_i+4b}=3N_{i,b}$，对 $b<V,\ 1\le s\le3$ 给 $m_{L_i+4b+s}=N_{i,b}+N_{i,b+1}$。相邻两个 $b$ 不会都被 $j$ 整除，故
$$
 \mathcal D=\bigcup_i(E_i\cap g\mathbb Z),\qquad
 |\mathcal D|=N(j^5+1),\qquad
 m_h\asymp
 \begin{cases}
 \rho_i,&h\in E_i\cap\mathcal D,\\
 M,&h\in E_i\setminus\mathcal D .
 \end{cases}
$$
这里用到 $g\mid L_i$。带外按 $h=4(Vv+b)+s$ 使用普通粗差 $v$ 和低位差 $b$。若 $v=e_i+1$ 且 $b>0$，改用 $v+1,b-V$。若 $b=0,s>0$，改用 $v+1,1-V,s-4$。改用的粗差均非禁差，重数求和最多固定次重复。首尾按原有四格覆盖 $h\ge4VH_0$，计入倒数和 $O(\log V)$。由此完整，且
$$
 S_*:=\sum_{h\notin\mathcal D}1/m_h
 \lesssim N^2j^2(\log d)^2+\log V+NV/M
 \lesssim j^2(\log j)^7 .
$$

## 2. 所有物理分块同时失效

沿用 active-grid 的 $U\ge128$、$K=\lfloor d/U\rfloor$、$b=\lceil5U/8\rceil$、$u=\lfloor U/8\rfloor$，任取分区 $D,E$。将下界 $Q$ 中任何 $|J|\lesssim U/\log d$ 个非负距离删除，记为 $Q'$。下列论证只涉及数值判据，即使允许此放宽也不能救回比较。

**统一控制分母。** 每个小窗内 $\mathcal D$ 的有向项数至多 $1+2u/g$，因为全部困难点都在 $g\mathbb Z$，即使零窗折叠亦然。再删 $J$ 最多损失 $2|J|$ 项。对所有 $U$，同时剩余 $\gtrsim U$ 个普通项，记其余数集为 $A_k$。Cauchy 和小窗不交给
$$
 \frac U{Q'_k}\lesssim\sum_{s\in A_k}m_{|kU+s|}^{-1},\qquad
 G_I(Q')\lesssim \frac d n \sum_k \frac U{Q'_k}
 \lesssim \frac d n S_*\lesssim d j^{-1/2}(\log j)^7 .
$$
第二步两支都直接输出读数，零窗折叠最多二重。这一步对任意支撑 $I$ 成立，连 $U\ge V$ 的限制都不需要。

若要使用 active-grid 的常数比较，必须有 $U+F_E/n\lesssim L_0+G_I(Q')$。由于 $L_0\asymp d j^{-1/2}$，必有
$$
 U\lesssim j^{15/2}(\log j)^7=o(d),\qquad
 \sum_{h\in E\cap\mathcal D}1/m_h\lesssim F_E/d
 \lesssim j^2(\log j)^7 .
$$
因而第一带中央长 $V$ 的整数段中，$g$ 倍数共有 $\asymp V/g$ 个，删去的比例至多 $O(j^{-1/2}(\log j)^8)=o(1)$。以下按每个剩余点最近的完整粗中心分配，距离至多 $U/2$，$t_s\ge1/5$，中心必在范围内，因为这些点在约 $2d/3$ 处且 $U=o(d)$。

* 当 $128\le U\le V$，该段只涉及 $O(V/U)$ 个中心，有一行 $B_k\gtrsim U/(g\rho_1)$。即使 $U<g$ 也成立，抽屉下界允许小于一。对应小窗仍在第一带内，因从带中点算起总偏离至多 $V/2+U/2+U/8<2V$。留下的普通点重数均 $\gtrsim M$，所以 $B_kQ'_k/U\gtrsim M/(g\rho_1)\asymp j^{3/2}/q$。
* 当 $V\le U=o(d)$，只涉及常数个中心，有一行 $B_k\gtrsim V/(g\rho_1)\asymp j^{5/2}/q$。由统一估计 $Q'_k\gtrsim U/S_*$，故 $B_kQ'_k/U\gtrsim j^{1/2}/(\log j)^8$。

两式都发散。更大步长已排除于费用吸收条件之外。这证明所有物理步长均无法同时满足局部乘积和比较费用条件，甚至不必检查高精度坐标数。

**若只核对式 (1) 而不要求费用吸收。** 在 $U\le Cj^{15/2}$ 或任意 $U=o(d)$ 内，第一行仅给 $Z_E\lesssim n/\log j$，与第一带的全部困难点倒数和同阶，不能断定第一带保留。改用前 $L$ 带各自中央长 $V$ 的段，困难点倒数和合计 $\gtrsim(n/q)\sqrt L$。取充分大的固定 $L=L(C)$，至少一带保留一半以上倒数和，且 $\rho_i\asymp_C\rho_1$。上述两个抽屉估计原样成立。也可用 $L=\lfloor q^{2/3}\rfloor$ 换得某带删去比例 $o(1)$，代价是下界多一个 $q^{1/3}$ 因子。对于 $U$ 接近 $d$，不得声称困难带必在可读范围内，排除它们要用费用条件。

## 3. 间隔 $g$ 的子格恢复频带实验

压缩的是完整参数。实际样本始终在原尺上读取，所有同一差的点对都可用，不能把真实观测误写为某一个剩余类上的完整尺实验。

令 $d'=\lceil d/g\rceil$，压缩滞后为 $z_t=\delta_{gt}$，$0\le t<d'$。完整矩阵的第零剩余类主子矩阵以单位阵为中心，$\|T_{d'}(z)\|\le1$。记 $L=V/j=j^5$、$W=\lfloor L/4\rfloor$。在压缩坐标取
$$
 p_i'=Le_i=LD_0+16LN^2 b_i,\qquad E_i'=p_i'+[0,4W].
$$
奇数 $j$ 时截去尾端 $L-4W\le3$ 项，倒数和增加至多 $O(N/\rho_1)$。带中心 $p_i'+2W$ 为整数，载波间距 $16LN^2>12W$，各带在 $[7d'/12,3d'/4]$ 内。以原始重数 $m_{gt}$ 计，带上有 $m_{gt}\asymp\rho_i$，且
$$
 \rho_N\ll W,\qquad
 (S_*+O(N/\rho_1))\log(4d')=o(W/\rho_1).
$$
设 $G_b'$ 为 v17 band-comparison 的共同平移实验，使用 $W$、相同 $\rho_i,b_i,n$ 及半径一。则每个原表实现满足 $\mathcal M_S\asymp dG_b'$。

**上界。** 使用原尺二阶矩按差平均，压缩坐标只读取距离 $gt$。样本协方差范数至多三，归一化滞后指示阵仍在原样本空间 Frobenius 正交。因而 v17 的带外符号误差、压缩读数协方差和小投影替换逐字适用，所用重数为 $m_{gt}$。带外移心的候选网取在 $d'$ 阶位移球内，无需每个候选都能延回原参数。得到压缩矩阵期望误差 $\lesssim d'G_b'$。还原时 $d-gt\le g(d'-t)$，故全部倍数距离损失至多 $O(gd'G_b')=O(dG_b')$。非倍数距离直接估计费用 $\lesssim dS_*/n$，由单轴两点 $G_b'\gtrsim\min(1,W/(n\rho_1))\asymp1/q$ 吸收。

**下界。** 按 v17 频带实验的第 4 节在 $d'$ 维合成独立窗口行，只在原有向差 $gt$ 放这些位移，其他差放零。按模 $g$ 排列，完整位移是一个 $d'$ 阶块及若干同阶或少一阶主子块的直和，所以任意行子集的算子范数界保留。真实中心 $T_0$ 没有随之分解，也无需分解。只取固定基准 $H=(T_0)_{SS}+I/4\succeq I/4$。每行 $v$ 的原观测平方 Frobenius 范数 $\lesssim\sum_i(\rho_i/W)v_i^2$，由原样本重数和 $O(|v_i|/W)$ 的带内系数直接得到。按 $H$ 白化至多乘固定常数。取充分小的统一系数 $\alpha$，其余行加 $I/4$ 为可添加的独立噪声，合计中心 $T_0+I/2$。归一化半径 $\lesssim1$，可用原逆向引理逐行比较。所有合成差都在物理内区，损失权重 $\gtrsim d$，余弦正交使完整损失支配 $c d\alpha^2/W$ 倍的总行误差，故得到 $\gtrsim dG_b'$。该证明不需要原尺在各余数上的点数均衡。

对 v11 选择的载波，$W/j^5\asymp1$，共同实验和原异质例的共同实验只有固定倍噪声之差，故 $G_b'\asymp q^{-2/3}$。这一显式阶依赖选频性质，所有同差实现的常数比较不需要它。

## 4. 有限计数复查

另用小参数 $4\le j\le13$，$V=j^3$、$M=\lfloor j^2/4\rfloor$，取 $\rho\in\{1,2,\lfloor M/2\rfloor,M-1,M\}$ 去重，明确枚举特殊左右端对，再对两种掩码枚举九种有向差。共核验 329,386 个带内距离，全部满足 $g$ 倍数上 $3\rho\le m_h\le9\rho$、其他位置 $M\le m_h\le3M$。这是局部卷积核算，未枚举渐近构造的全部粗点。
