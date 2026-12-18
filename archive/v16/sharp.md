# 一般相图的改进与等阶范围

2026 年 12 月 17 日。v15 之后主稿。这里使用[正向的两窗法](fwd-no-loglog.md)取代[多窗论证](logF.md)中的正向一步，去掉双对数余项。证明为数学研究草案。其依赖的早期预算构造及分拆筛选未在本页重新证明。

## 1. 模型与定理

给定 $d\ge2$，$0<r\le1$，$|a|\le1/2$，$n\ge1$。令 $T_0$ 为主对角一、第一副对角 $a$ 的三对角实对称 Toeplitz 矩阵。对每个完整尺 $S\subseteq\{0,\ldots,d-1\}$，从 $n$ 份独立的 $N(0,T_{SS})$ 估计完整矩阵 $T$。$\mathcal M_S$ 为在全部满足 $\|T-T_0\|_{\rm op}\le r$ 的正定实对称 Toeplitz 矩阵上、允许有偏和非线性规则的平方 Frobenius 极小极大风险。两尺同差要求各个非负距离 $h$ 的点对重数 $m_h$ 逐项相同。令
$$
  \eta=\frac{1-2|a|+r}{1+r},\quad H=\eta^{-1/2},\quad\beta=H^3,
  \quad F=\max(1,dr^2/n^3),\quad L=d/(nr^2).
$$
所有对数都是自然对数。

**定理 D。** 对每个有序完整同差尺对，有绝对常数使
$$
             \boxed{\displaystyle
      \frac{\mathcal M_A}{\mathcal M_B}\lesssim\beta+\log F.}     \tag{1}
$$
在旧构造的适用范围 $Q_0\le Q\le d$，$\mathcal R$ 表示 $|S|^2\le Qd$ 内完整同差有序对的最坏倍数，令
$$
       \Phi=1+\min\{Q^{3/5},\,\beta,\,Q/L\},\qquad
       \Xi=Q r^{8/3}d^{-2/3}.
$$
则
$$
 \boxed{\displaystyle
     \Phi\lesssim\mathcal R\lesssim
     1+\min\{Q^{3/5},\,Q/L,\,
             \beta+\min(\log F,3\log(1+\Xi/\beta))\}.}           \tag{2}
$$
特别是以下任一条件足够推出 $\mathcal R\asymp_C\Phi$。
* $\log F\le C\beta$。
* $\log(1+\Xi/\beta)\le C\beta$，这种情形覆盖**所有样本量**。
* $\min\{Q^{3/5},Q/L\}\le C\beta$。

常数 $C$ 预先固定。第二条将旧的全样本量范围 $\Xi=O(\beta)$ 放宽到 $\Xi\le\beta(\exp(C\beta)-1)$。这不是边界的必要性证明。

## 2. 取截尾长度

用 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 得
$$
       \mathcal M_B\gtrsim d\min(r^2,d^2/(np^2))\ge dr^2/n,
                  \qquad p=|B|\le d.
$$
若 $nr^2\le1$，该界与中心估计已给常数比值。下设 $nr^2>1$，因而 $L\le F n^4$。设
$$
 \ell=n/r^2,\quad W_*=\frac{n^2}{F^3H^2},\qquad
 J_t=\{0\le h<d:h\le d-t\},\quad
 W_t=\sum_{h\in J_t}\frac1{m_h\vee\ell}.
$$
若 $F>\sqrt n$，则 $L\le F^9$。若 $W_*<nr^2$，则 $n<F^3H^2 r^2\le2F^3$，故 $L\le 16F^{13}$。两种情形都由 [v7 式 (1)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md) 的 $\beta+\log(1+L)$ 得 (1)。其余情形 $d\le F n^3/r^2\le n^5$，可在所有比较引理中固定维数指数为五。

取使 $W_t\le W_*$ 的最小整数 $0\le t\le d+1$。因 $W_0=W_1$，若 $t>0$ 则 $t\ge2$。此时取
$$
    u_h=\frac{r^2\mathbf1_{\{h\in J_{t-1}\}}}
                  {W_{t-1}(m_h\vee\ell)} .
$$
有 $\sum_h u_h=r^2$，$n m_h u_h\le nr^2/W_{t-1}\le1$，且
$$
  \frac d{r^2}\max_h u_h\le\frac{dr^2}{nW_{t-1}}\le F^4H^2.
$$
支撑上的损失系数 $(2-\mathbf1_{\{h=0\}})(d-h)$ 至少为 $t-1\ge t/2$。将此可行分配和 $B_0=1+\log(1+F^4H^2)$ 代入 v7 式 (7)，并用 $\log H\le\beta$，得
$$
                  r^2t\lesssim (\beta+\log F)\mathcal M_B.       \tag{3}
$$
当 $t=0$ 时显然成立。若 $4t\ge d$，中心估计已经足够，包括定义中的 $t=d+1$。

## 3. 为什么粗估计的精度损失能抵消

下设 $4t<d$。令 $x_h=\sqrt{(2-\mathbf1_{\{h=0\}})m_h}(t_h-t^0_h)$，$t_h$ 为矩阵 $T$ 的滞后系数。以 $E(x)$ 表示完整位移。取[嵌套窗口](windows.md)第 2 节的平滑截尾 $\chi$，宽度参数为 $2t$，$t=0$ 时取恒等。它支持在 $J_{2t}$ 上，$\|E(\chi x)\|_{\rm op}\le7r$，$\|E(x)-E(\chi x)\|_F^2\le8tr^2$。记 $\mathcal H_\sigma$ 为观察 $\chi x+\sigma g/\sqrt n$、估计 $E(\chi x)$ 的极小极大风险。这里 $g$ 是标准高斯。

**从样本到规则。** 因 $W_t\le n^2/F^3$、$F\le\sqrt n$，应用[两窗正向稿](fwd-no-loglog.md)，取其所需的固定 $\sigma$，得到
$$
            \mathcal M_A\lesssim\mathcal H_\sigma+r^2t+dr^2/n.   \tag{4}
$$
核心等式是对每个好设计，用 $R_G$ 表示两窗在保护距离上的左逆，$H_G$ 表示未受保护部分向保护部分的干扰，有
$$
        \chi(R_G\mathcal L x-H_G x)=\chi x,\qquad
              \|R_G\|\le2,\quad\|H_G\|\le 1/(2\sqrt F).
$$
把协方差往单位阵方向缩小 $1/\sqrt F$，则 $d(r/\sqrt F)^2\le n^3$。因此可用三次方范围的一批样本替换噪声系数为 $\sigma_0\sqrt F$ 的整表平移规则。在联合全锥反演中，该平移的输入系数为 $\sigma_0\sqrt{F/n}\,H_G$，仍为 $O(1/\sqrt n)$。两项合并后才是真实均值。不能先把复数干扰解释为真实的统计观测，也没有获得产生整表平移样本的概率核。三层删点、六批低行样本、一次主块平移替换和一次整表替换的样本数不超过 $2\lfloor n/4\rfloor+12\lfloor n/32\rfloor\le n$。

**由平移估计分母规则。** $W_t\le n^2/(F H^2)$。按[逆向双层稿](rev-logF.md)第 2–4 节，对相同的 $\chi$ 和固定 $\sigma$，有
$$
                       \mathcal H_\sigma\lesssim H^3\mathcal M_B.  \tag{5}
$$
该步已经不含双对数。每组先验在截尾投影的像上选取。给定其余组后使用同一白化中心，最后对各组损失求和。截尾前后的位移未混用。

将 (3)、(5) 代入 (4) 并用第 2 节首式吸收余项，完成 (1)。

## 4. 预算和样本量

引用 [v7 复制下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/replicated.md)、[旧相图](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v11/phase.md)和 v14 的小样本界，先得下界 $\Phi$ 及上界 $1+\min\{Q^{3/5},Q/L,\beta+\log F\}$，均允许常数倍。为证 (2) 中另一个上界，只需看 $F>1$。此时
$$
                        Q/L=\Xi F^{-1/3}.
$$
如果 $Q/L\le\beta$，当然有结论。否则 $F<(\Xi/\beta)^3$，故 $\log F<3\log(\Xi/\beta)$。这给出 (2)。

例如，$r=1$ 时 $H$ 有绝对上界，第二条给 $Q=O(d^{2/3})$。允许 $r$ 随 $d$ 缩小时，新范围可以严格扩大。取 $|a|=1/2$，$r=(\log\log d)^{-2/3}$，$Q=d^{2/3}(\log d)^b$，其中 $b>0$ 固定且 $d$ 充分大。则 $\beta\asymp\log\log d$，$\Xi/\beta\to\infty$，但 $\log(1+\Xi/\beta)=O_b(\beta)$。此例所有样本量上均已闭合。对 $n=\lfloor(d r^2)^{1/3}/(\log d)^{b/2}\rfloor$，先前的 $Q/L$ 和 $\log(1+L)$ 都比 $\beta$ 大得多，原三次范围也不能直接覆盖。当 $Q\le d$ 且 $r\le d^{-1/8}$ 时，$\Xi\le1$，仍有此前的全预算结论。

如果统一相图不成立，则在某个子列上必须同时有
$$
 \frac{\log F}{\beta}\to\infty,\qquad
 \frac{\log(1+\Xi/\beta)}\beta\to\infty,\qquad
 \frac{Q}{L\beta}\to\infty,\qquad
 \frac{Q^{3/5}}{\beta}\to\infty .
$$
例 $d=j^8,\ Q=j^6,\ n=\lceil j^{5/2}\rceil,\ a=0,\ r=1$ 给 $F\asymp j^{1/2}$，$\Xi=j^{2/3}$。该点仍可能有常数至对数的缺口，未得到达到对数的下界。

**证明状态。** 依赖的比较、先验和旧的极值构造见上述链接。已有独立 AI 复核和有限算例，尚无整套的人类同行评审或端到端形式化。此页称作定理是指所列研究草稿中的推导结论。
