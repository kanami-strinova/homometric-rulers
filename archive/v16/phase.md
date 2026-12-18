# 已闭合的相变区间与剩余问题

2026 年 12 月 17 日。v15 后的合并研究稿。使用 [v7 的复制下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/replicated.md)、[v7 的预算上界汇总](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)和 [v14 第 3 节的小样本界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)。以上三处的早期构造与预算估计在本文作为输入，未重新做端到端形式化。

## 1. 记号和主结果

中心的主对角为一、相邻对角为 $a$，其他为零。估计 $d$ 阶正定实对称 Toeplitz 矩阵，限制其与中心的算子范数距离至多 $r$，$0<r\le1,\ |a|\le1/2$。完整尺 $S$ 有 $p$ 个采样点，每个距离至少出现一次。$\mathcal M_S$ 是从 $n$ 个独立中心高斯向量在 $S$ 上的观测出发，对完整矩阵的平方 Frobenius 极小极大风险，允许任意有偏估计量。在 $p^2\le Qd$ 内记 $\mathcal R$ 为所有完整同差尺有序对的最大风险比，允许相同设计。记
$$
 \eta=\frac{1-2|a|+r}{1+r},\qquad H=\eta^{-1/2},\qquad
 \beta=H^3,\qquad L=\frac d{nr^2},\qquad
 \Phi=1+\min\{Q^{3/5},\,\beta,\,Q/L\}.
$$
下述 $\lesssim$ 在固定范围常数 $K$ 后统一于其他参数。涉及 $\mathcal R$ 的双边结论采用早期下界的条件 $Q_0\le Q\le d$。

**定理 A。** 若
$$
                  dr^2\le K n^3 ,                                  \tag{1}
$$
则对任意有序完整同差尺 $\mathcal M_A/\mathcal M_B\lesssim_K\beta$，且
$$
                        \mathcal R\asymp_K\Phi .                    \tag{2}
$$
**推论 B。** 若
$$
                 Q r^{8/3}\le K\beta d^{2/3},                       \tag{3}
$$
则 (2) 对全部正整数 $n$ 成立。特别是固定正半径时，$p=O(d^{5/6})$ 的全部同差尺对在所有样本量上的风险比均为常数量级。两个指数 $5/6$ 和 $2/3$ 只是当前充分范围，未证明最优。

## 2. 证明

若 $nr^2\le1$，由 $p\le d$ 与 v14 定理 2，比值至多绝对常数。若 $nr^2>1$，则 (1) 自动给出 $d\le K n^4$，因而不存在额外的维数多项式限制。取[正向端点稿](fwd-cubic.md)第 7 节和[余数分组逆向稿](rev-eta.md)定理 (1)，固定前者所需的平移噪声常数 $\sigma_K$，从而
$$
 \mathcal M_A
 \lesssim_K\mathcal G_{\sigma_K}+dr^2/n
 \lesssim_K\beta\mathcal M_B+dr^2/n
 \lesssim_K\beta\mathcal M_B .                                     \tag{4}
$$
中间平移坐标为位移乘有向重数的平方根，在两尺上完全相同。末步由 $\mathcal M_B\gtrsim d\min(r^2,d^2/(np^2))\ge dr^2/n$。正向使用多组独立辅助设计作全锥多项式反演，逆向使用[单侧引理](one-sided.md)、[矩形矩界](fwd-rectangular.md)和按距离余数分组的乘积先验。两端都不对任意噪声倍数断言风险相等。

早期的上下界为
$$
 \Phi\lesssim\mathcal R\lesssim
 1+\min\{Q^{3/5},\,\beta+\log(1+L),\,Q/L\}.                        \tag{5}
$$
用 (4) 代替中间上界，得到 (2)。若 (3) 成立，$n\ge(dr^2)^{1/3}$ 时用定理 A，其余样本量有
$$
         Q/L=nQr^2/d\le Qr^{8/3}d^{-2/3}\le K\beta .
$$
于是 (5) 直接给 (2)。对固定尺对取 $Q=p^2/d$ 即见固定半径推论，预算很小时不需调用复制下界，直接用小样本界或 (4) 即可。

三个例子如下。

* $d=j^8,n=j^3,a=0,r=1$ 时，$d/n^3=j^{-1}$。不论点数，任意有序完整同差尺的风险比一致有界。仅需此例时可把正向端点换为 v15 的[两步迭代](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global-A-iterated.md)，逆向用[三次区间逆向稿](reverse-cubic.md)第 2 节的旧设计界补充，避开新端点和谱退化论证。
* $r\le d^{-1/8}$ 时 $Qr^{8/3}\le d^{2/3}$，故所有预算、所有样本量均已被 (3) 覆盖。
* 当 $|a|=1/2$，$\beta\ge r^{-3/2}$，故 $r\le d^{-2/25}$ 已足以令 $Qr^{8/3}\le\beta d^{2/3}$，对所有预算和样本量亦可用 (2)。

## 3. 剩余范围

用 (4) 在 $n\ge(dr^2)^{1/3}$ 时替换旧上界，在其他区间用小样本界，得到
$$
 \mathcal R\lesssim1+\min\{Q^{3/5},\,Q/L,\,
            \beta+\min(\log(1+L), Qr^{8/3}d^{-2/3})\}.            \tag{6}
$$
若 (2) 全局失败，则沿风险比相对 $\Phi$ 发散的序列必有
$$
 \frac{dr^2}{n^3}\to\infty,\quad
 \frac{Q^{3/5}}\beta\to\infty,\quad
 \frac{Q}{L\beta}\to\infty,\quad
 \frac{\log(1+L)}\beta\to\infty .
$$
这四个条件并不充分。举例，$d=j^8,\ Q=j^6,\ n=\lceil j^{5/2}\rceil,\ a=0,\ r=1$ 满足它们。此处一般界仍在常数至 $O(\log j)$ 之间，固定 $p\le j^7$ 不能由 (3) 直接处理。

对 $d\le K n^{L_0}$ 的样本范围，[嵌套窗口](windows.md)另给出设计和计数上的充分条件。一个简单版本为以下陈述。若固定 $\delta>0$ 且
$$
    t=O\left(d\min\{1,d^2/(np^2r^2)\}\right),\qquad
    \sum_{h\le d-t} 1/m_h=O(n^{2-2\delta}),
$$
则该表的全部实现都满足 $\mathcal M_A/\mathcal M_B\lesssim\beta$。和式只取实际非负滞后。这个结论可检查单张表，不能直接代替对所有表取上确界的 (2)。
