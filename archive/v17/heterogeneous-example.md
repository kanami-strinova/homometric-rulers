# 在未决参数点，一族重数相差多项式倍的同差尺

2026 年 12 月 18 日，研究草案。下面是可实现的表，结论对该表的**全部实现**成立，不是对所有表取极值。

## 1. 参数和结论

令 $j$ 为充分大的整数，
$$
 d=j^8,\quad Q=j^6,\quad n=\lceil j^{5/2}\rceil,\quad r=1,\quad |a|\le1/2,
 \quad q=\lfloor\log(j)/20\rfloor,\quad K=\lceil q^{5/2}\rceil .
$$
存在非镜像的完整同差尺对，$p\asymp j^7,\ p\le j^7$，且对其共同重数表的每个实现 $S$，
$$
 \boxed{\quad \mathcal M_S\asymp d/(\log j)^{2/3},\qquad
 G_{\rm coord}\asymp d.\quad}
$$
$G_{\rm coord}$ 是 [v7 的逐距离预算](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v7/upper.md)，与[共同实验](band-comparison.md)的 $G_b$ 区分。故逐距离预算高估约 $(\log j)^{2/3}$ 倍，但两尺真实风险比保持有界。构造不要求最小重数附近有固定比例的频带。

## 2. 低位双块构造

用 [v11 选频引理](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v11/all-coefficients.md) 取 $b_i\in[1,\lceil e^{12q}\rceil]$。取
$$
 U=j^5,\quad M=j^3,\quad
 H_0=\lfloor d/(4U)\rfloor-1,\quad D_0=\lfloor2H_0/3\rfloor,\quad
 e_i=D_0+16K^2b_i,\quad x=\lfloor H_0/4\rfloor .
$$
按 [v13 第 2.1 节](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v13/sparse-lift.md)选择粗点。这只用到 $K^2 e^{12q}+K^{21}=o(H_0)$ 和 $\log H_0=o(K^{13})$。每个禁差 $e_i,e_i+1$ 只有指定起点 $x$，尾块可能造成额外代表的起点已经排除。每个其他粗差 $0\le v<H_0$ 至少有 $c(H_0-v)/K^2$ 个普通代表。中间连续保留 $\gtrsim H_0$ 个普通点。

粗点 $v$ 放在 $4Uv$，附加的低位整数都要乘四。普通低位用 [v15 第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v15/bands.md) 的完整尺 $R\subset[0,U-1]$，含两端，$cU/j\le |R|\le U/(10j)$，$\sum_b1/m_b(R)\lesssim j^2\log d$。只需 $\sqrt U=o(U/j)$ 和 $j^2\log d=o(U)$，这里仍成立。首块用满格，尾块自 $4U(H_0-1)$ 起每四放一点至不超过 $d-4$，末点调整至 $d-4$。

任取 $1\le\rho_i\le M$ 的整数，特殊点 $x$ 附加 $[0,M-1]$。把 $x+e_i,x+e_i+1$ 合并为连续两块，相对第一块起点附加
$$
 \{0,t_i,2t_i,\ldots\}\cap[0,2U-1],\qquad t_i=\lfloor M/\rho_i\rfloor .
$$
记所得基点集为 $P$。取 $S_1=P+\{0,1,3\},\ S_2=P+\{0,2,3\}$。基点最小间距四，表示唯一，差计数由卷积相同，端点均为 $0,d-1$。中间普通点给下界，上界为 $3(H_0 U/(10j)+(2K+4)U+M)<j^7$。两尺在标记 1 处不同。距离 $4Ue_i$ 的代表左端均在 $d(1/4+o(1))$，反射则在 $d(1/12+o(1))$，故非镜像。

在 $E_i=4Ue_i+[0,4U]$ 上，基点差 $4(Ue_i+b)$ 对 $0\le b\le U$ 有
$$
 N_{i,b}=\#(t_i\mathbb Z\cap[b,b+M-1]),\qquad
 \rho_i\le N_{i,b}\le 3\rho_i.
$$
这是因为 $M\le U$，枚举左端低位 $s$ 时右端必为合并块中 $b+s$，且 $M/(2\rho_i)\le t_i\le M/\rho_i$。实际重数在四的倍数上为 $3N_{i,b}$，其后至下一倍数前为 $N_{i,b}+N_{i,b+1}$，端点只用第一式。没有其他基点来源，特别是尾块的非整格末点因粗禁用起点不可能进入这些带或其三格缓冲区。

带外覆盖只用普通块与首尾块。对 $4(Uv+b)+s,\ 0\le b<U,\ 0\le s<4$，若 $v$ 非禁且 $v<H_0$，用粗差 $v$ 和低位差 $b$ 以及掩码差 $s$。若 $v=e_i+1$ 越过带尾，$b>0$ 时改用粗差 $v+1$ 和低位差 $b-U$。$b=0,s>0$ 时改用粗差 $v+1$、低位差 $1-U$ 和掩码差 $s-4$。这些改用的指标至多有固定倍重复。最后 $h\ge4UH_0$ 用首尾，见 [v13 进位计数](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v13/review-variable.md)。由此完整，且
$$
 S_0\lesssim K^2 j^2(\log d)^2+\log U .
$$

## 3. 代入噪声谱

取
$$
 \rho_i=
 \begin{cases}
 \lceil j^{5/2}q\sqrt i\rceil,&i\le\lfloor K/2\rfloor,\\
 \lceil j^{11/4}\rceil,&i>\lfloor K/2\rfloor.
 \end{cases}
$$
这是非降序列，$\rho_K/\rho_1\asymp j^{1/4}/q\to\infty$。有 $S_0\log(4d)=o(U/\rho_1)$，且 $\rho_K\le U$。公共网格 $C=4UD_0,\ H=64UK^2$。故[共同实验定理](band-comparison.md)已经给出所有样本量、半径和中心下的两尺常数比较。如果改用任意互异 $b_i$ 而只保留上述取值范围，这个比较依然成立，下面的显式阶则使用选频性质。

取 [多重数公式](multiscale-sidon.md) 的 $\sigma_i^2=U/(n\rho_i)$。前半段 $\sigma_i^2\asymp 1/(q\sqrt i)$，后半段 $\asymp j^{-1/4}$。有 $V=\sum_i\sigma_i^2\asymp q^{1/4}$，故逐距离可用方差之和大于一，且带上损失权重 $\asymp d$，逐距离预算 $\asymp d$。又
$$
 \sum_{i\le m}\sigma_i\asymp m^{3/4}q^{-1/2}\quad (m\le K/2),
 \qquad s\asymp q^{2/3},\qquad A=\sum_{i\le s}\sigma_i^2\asymp q^{-2/3}.
$$
对 $s<i\le K/2$ 写 $z=i/q^{2/3}\gtrsim1$，则
$$
 \sigma_i\sqrt{\log(e+i\sigma_i)}
 \lesssim q^{-2/3} z^{-1/4}\sqrt{\log(e+Cz^{3/4})}
 \lesssim q^{-2/3}.
$$
后半段至多 $O(j^{-1/8})$，所以 $A+B+1/q\asymp q^{-2/3}$。多重数公式给 $a=0$ 时的结论。共同实验与 $a$ 无关，故同一量级对 $|a|\le1/2$ 一致成立，包含两个谱边界。这一路径不需要在多重数公式的证明中假设近奇异中心仍有固定谱下界。
