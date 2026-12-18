# 局部乘积不是必要条件

用[重数异质实例](heterogeneous-example.md)的同一张表检验[分块判据](grid-comparison.md)。以下只讨论逐窗口的乘积检验，不排除粗平移风险本身的比较可能更强。

实例中 $d=j^8,\ n=\lceil j^{5/2}\rceil,\ p\asymp j^7,\ r=1$。记实例的细尺度为 $V_0=j^5$，全部困难带之并为 $D$。直接由构造，
$$
 |D|\lesssim j^5(\log j)^{5/2},\qquad
 \sum_{h\notin D}1/m_h\lesssim j^2(\log j)^7,\qquad
 \sum_{h\in E_1}1/m_h\gtrsim j^{5/2}/\log j.
$$
第一带 $E_1$ 在 $[7d/12,3d/4]$ 中，长度 $4V_0+1$。

分块稿中的 $L_0\asymp j^{15/2}$。对一切满足 $K=\lfloor d/U\rfloor\le Cn$ 及 $U\le C L_0$ 的分块长度，有
$$
              j^{11/2}\lesssim_C U\lesssim_C j^{15/2}.
$$
故 $|D|=o(U)$ 且 $U=o(d)$。取距 $E_1$ 中点最近的完整粗中心 $kU$。该带上有 $|h-kU|\le U/2+2V_0$，故上界窗口 $b\ge3U/4$ 的三角乘子有正常数下界。对满足[低重数删除预算](review-grid-upper.md)的任何集合 $E$，因 $d-h\gtrsim d$，
$$
 \sum_{h\in E\cap E_1}1/m_h\lesssim n L_0/d\lesssim j^2.
$$
于是删除后该行 $1/P_k\gtrsim j^{5/2}/(U\log j)$。另一方面，在下界的小窗口 $|s|<\lfloor U/4\rfloor$ 内，去掉 $D$ 和[高重数删除](trim-high.md)所允许的任意 $J$ 后，至少还有 $cU$ 个距离。用剩下距离的倒数和上界及 Cauchy 得
$$
 Q'_k\gtrsim \frac{U}{j^2(\log j)^7},\qquad
 \frac{Q'_k}{P_k}\gtrsim\frac{j^{1/2}}{(\log j)^8}\longrightarrow\infty .
$$
即使对每个 $U$ 重新选择例外集合，这个障碍仍存在。对这张表，[频带实验](band-comparison.md)和[多重数计算](heterogeneous-example.md)却能证明每个实现的风险都是 $\asymp d/(\log j)^{2/3}$。因此不能靠证明所有合法表自动通过这项局部乘积检验来消除一般对数项。

这里否定的只有该充分条件的普适性。没有证明 $G(P)/G(Q')$ 发散，亦没有给出两尺风险比发散的反例。
