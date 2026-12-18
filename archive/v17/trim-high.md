# 分块下界可跳过一组高重数距离

2026 年 12 月 18 日，后续草案。本节把[分块比较](grid-comparison.md)的下界变得更不受异常值影响。它独立于上界中删除低重数距离的论证。

## 1. 陈述

使用该稿的记号和 $K\le Cn$。取任意非负距离集合 $J$，
$$
                 |J|\le c\,U/\log(4d)
$$
其中 $c>0$ 是充分小的绝对常数。可将分块比较中下界的 $Q_k$ 全部换成
$$
 Q'_k=\frac1U\sum_{\substack{|s|<u\\ |kU+s|\notin J}} m_{|kU+s|}.
$$
也即 $G(Q')\lesssim_C\mathcal M_S$。这个改动不要求先估计 $J$ 上的真值。它只用于构造一族难估的合法参数。上界方向仍用自己的 $P_k$，或按[上界复核](review-grid-upper.md)另外处理一组低重数距离。

## 2. 先挖去相邻三点，再作二阶差分

仍先作交替共轭使 $a\le0$，分别处理实、虚两支。记 $\Delta$ 为 $d$ 行 $d+1$ 列一阶差分矩阵。用[下界构造](review-grid-lower.md)第 2 节的 $B_\ell,A_\ell$，但输出维数改为 $d+1$，滤波长度用 $b=u-1$，故 $B_\ell$ 阶数仍为 $d+u-1$。取 $\ell\in[\lceil b/8\rceil,\lfloor b/4\rfloor]$，$\phi_\ell=2\pi\ell/b$。令
$$
 F_\ell=\Re(A_\ell B_\ell A_\ell^*),\qquad
 f_{\ell,k}(s)=b^{-1}(1-|s|/b)_+\Re(c_k e^{\mathrm i s\phi_\ell}).
$$
$F_\ell$ 在有向差 $kU+s$ 上等于 $f_{\ell,k}(s)$。全部或任意部分窗口之和的算子范数仍至多 $5r$。令
$$
 J^+=\{h\in\mathbb Z:\operatorname{dist}(h,J\cup(-J))\le1\},\qquad
 D_\ell=\Delta(F_\ell-F_{\ell,J^+})\Delta^\top ,
$$
其中第二项只保留 $J^+$ 的有向差。显然 $|J^+|\le6|J|$。$D_\ell$ 在 $J$ 上恰为零。更重要的是，在扩张尺 $S\cup(S+1)$ 上给未删去的系数计算重数时，相邻三个原距离都未被排除，且仍在 $|s|<u$ 内。由[下界复算第 3 节](review-grid-lower.md)相同的差分收缩，有
$$
 \|C_0^{-1/2}(D_\ell)_{SS} C_0^{-1/2}\|_F^2
 \lesssim \sum_k Q'_k v_{\ell k}^2/U,\qquad C_0=(T_0)_{SS}.           \tag{1}
$$
这里 $Q'_k>0$，因为一个带中删去的有向距离少于 $u$。

## 3. 逐行可逆已经足够

虚分支始终在去掉固定零坐标 $v_0=0$ 的空间中计算伴随与逆。写 $y_{\ell k}=\sqrt{w_k}v_{\ell k}$，记 $D_\ell=L_\ell y_\ell$。作为实欧氏空间到 Frobenius 空间的算子，满足
$$
 L_\ell^* L_\ell\succeq c_1 I/U,\qquad
 \big\|(y_\ell)_\ell\mapsto\sum_\ell L_\ell y_\ell\big\|^2\le C_1/U.   \tag{2}
$$
对第二式，先不作差分和删除。按带求和，矩阵每条对角上的条目数至多 $Cw_k$，不同 $k$ 带不交，长度 $2b-1$ 的余数至多重复两次。三角因子至多一，故正弦、余弦的离散正交给 $C/b$ 的平方范数界。共同删除是 Frobenius 收缩，随后差分至多放大四倍。

对第一式只看一个 $k$。未删去的原函数 $f=f_{\ell,k}$ 满足 $\|f\|_2^2\ge |v_{\ell k}|^2/(8b)$。设 $(Tf)(s)=2f(s)-f(s-1)-f(s+1)$。由三角因子每步变化至多 $1/b$，
$$
 \|Tf-(2-2\cos\phi_\ell)f\|_2\le 2\sqrt{2b+1}|v_{\ell k}|/b^2 .
$$
因 $\phi_\ell\in[\pi/4,\pi/2]$，当 $b\ge64$ 时 $\|Tf\|_2\gtrsim |v_{\ell k}|/\sqrt b$。删除引起的变化至多 $4\sqrt{6|J|}|v_{\ell k}|/b$，取 $c$ 足够小即能吸收。$15\le b<64$ 时缩小 $c$ 使 $J$ 必空，有限个非零有限支撑序列经 $T$ 后仍非零，常数取最小即可。最后取 $d-|kU+s|\gtrsim d-|k|U$，得 (2)。这里没有使用删去若干坐标后不同角度仍正交的错误断言。

## 4. 只要求其他行有固定概率合法

在所选粗分支中取近最坏的有限先验，利用中心对称性将它与反射先验等权混合。贝叶斯风险是先验的凹函数，所以风险不减。每行独立复制，可写成先取原先验再乘独立等概率符号。对固定的任意行集合 $\mathcal I$，
$$
 \Pr\left\{\left\|\sum_{\ell\in\mathcal I} F_{\ell,J^+}\right\|_{\rm op}
          \le C_2 r\right\}\ge 3/4 .                               \tag{3}
$$
事实上，固定符号前的所有向量。对每个角 $\theta$，令 $a_\ell(\theta)$ 为 $F_{\ell,J^+}$ 在乘符号前的有限 Fourier 符号。按 $k$ 和 $s$ 展开，写 $J_k=\{s:|s|<b,\ kU+s\in J^+\}$，$k$ 可带符号。在每一行中先用 $\sum_{k\in\mathbb Z}|c_{\ell k}|^2\le2r^2$ 作 Cauchy，再按 $\ell$ 作离散 Parseval，得到
$$
 \sum_{\ell\in\mathcal I}|a_\ell(\theta)|^2
 \lesssim \frac{r^2}{b^2}\sum_{k,\pm}\sum_{\ell=0}^{b-1}
 \left|\sum_{s\in J_k}(1-|s|/b)e^{\mathrm i s(\theta\pm 2\pi\ell/b)}\right|^2
 \lesssim r^2 |J|/b .
$$
最后一步只用每个余数至多出现两次。独立符号和的尾界及 $O(d^2)$ 个等距点并集即得 (3)。由逐 Fourier 系数不超过上确界，导数至多为上确界的 $O(d^2)$ 倍，故可从网格控制连续上确界。有限 Toeplitz 范数由其符号上确界控制。当 $J$ 空时无需尾界。

对每一行 $\ell$，令 $E_{-\ell}$ 是其他行满足 (3) 内的不等式。它不使用本行，概率至少 $3/4$。每个单行被删项的符号上确界至多 $6|J|r/b$，所以有固定 $C_3$ 使 $E_{-\ell}$ 发生时，无论该行取何合法值，都有
$$
 \Big\|\sum_{j\ne\ell}D_j\Big\|\le C_3 r,\qquad
 \|D_\ell\|\le C_3r .
$$
后一个单行界无条件成立。令 $E=\bigcup_\ell E_{-\ell}$。取充分小固定 $\alpha>0$，在 $E$ 上取 $T=T_0+(r/2)I+\alpha\sum_\ell D_\ell$，其余情形取 $T=T_0$。全先验合法。全部积分在原始潜在行变量的乘积空间上进行。固定属于 $E_{-\ell}$ 的其他行时，本行仍服从未截断的先验。

## 5. 给出其他行后的解码

对原估计 $\widehat T$，给出其他行后构造
$$
 \widehat y_\ell=(L_\ell^*L_\ell)^{-1}L_\ell^*
 \left(\alpha^{-1}(\widehat T-T_0-rI/2)-\sum_{j\ne\ell}D_j\right),
$$
再投影回该行加权后的参数球。由 (2)，在 $E$ 上逐点有
$$
 \sum_\ell \|\widehat y_\ell-y_\ell\|_2^2
 \le C U^2\alpha^{-2}\sum_\ell\|L_\ell^*(\widehat T-T)\|_2^2
 \le C U\alpha^{-2}\|\widehat T-T\|_F^2 .                            \tag{4}
$$
第一步用的是各行单独的最小奇异值，第二步只用联合算子的最大奇异值。没有要求联合算子可逆。

固定 $\ell$，只在 $E_{-\ell}$ 上积分本行损失。此时用 (1) 与[先导移心证明](review-grid-lower.md)第 4 节，取 $Q'_k$ 归一化。因 $Q'_k\le d$，粗分支自身的两点下界仍适用。取 $\alpha C_3\le1/4$，移心和已知噪声均合法，再按小信号引理继续缩小 $\alpha$ 即可。每个这样的其他行取值下，本行平均风险至少为粗分支风险的固定倍。对 (4) 乘 $\mathbf1_E$ 取期望，左侧逐项仅保留 $E_{-\ell}$，各保留至少 $3/4$ 的概率。行数 $\asymp U$，即证结论。无需证明所有 $E_{-\ell}$ 同时有高概率。

## 6. 对检验点的含义

当 $U=\lfloor d/n\rfloor,\ d=j^8,\ n=\lceil j^{5/2}\rceil$，下界允许跳过至多 $c'j^{11/2}/\log j$ 个任意高重数位置。若同时 $p\le j^7,\ r=1$，上界允许另外跳过总倒数和 $O(j^2)$ 的低重数位置。若这样处理后每个局部乘积仍不能控制，这一结果不作常数比较的保证。两组例外使用不同预算，不是对同一把尺作实际删点。
