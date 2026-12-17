# 同时有界的三角多项式和匹配的低阶矩

2026 年 12 月 17 日。供[同差尺子模型分离](ruler-separation.md)使用。用差异理论中的量化计数法、低内积抽取和有限维凸包的 Radon 分割。

## 1. 引理

固定 $0<\delta<1/2$。存在只依赖 $\delta$ 的 $A_\delta<\infty$。对每个给定的有限整数 $N\ge1$，可以选定一个整数 $C\ge1$，使对所有足够大的整数 $k$，在 $m=Ck$ 维中存在 $N$ 个有限集合 $D_v$ 及分别支撑在它们上的概率律 $\mu_v$，满足

1. 每个 $z\in D_v$ 都是实单位向量，$\|z\|_\infty\le2/\sqrt m$，且
$$
             \sup_\theta \left|\sum_{i=1}^m z_i e^{\mathrm i i\theta}\right|
                            \le A_\delta .
$$
2. 不同集合不交。除同一集合中的相反向量外，任意两个不同向量的内积绝对值至多 $\delta$。
3. 所有 $\mu_v$ 对称，对总次数不超过 $k$ 的任一多项式，它们的积分都相同。总支持数至多 $\exp(C' k)$，其中 $C'$ 可依赖 $N,\delta$。

重要的一致性是第 1 项不随 $N,k$ 变化。以下先取任意大 $m$，最后才选 $m=C k$。

## 2. 取许多低内积的平坦向量

令 $\varepsilon_i$ 为独立公平符号，$p_\varepsilon(z)=m^{-1/2}\sum_{i=1}^m\varepsilon_i z^i$。在单位圆上取 $D=\lceil16\pi e m\rceil$ 个等距网点。任一次数至多 $m$ 的复多项式 $p$ 都满足
$$
        \|p\|_{L^\infty(\mathbb T)}\le 2\max_{\rm grid}|p|.
$$
若左端为 $M$，则最大模原理用于 $p(z)$ 和 $z^m p(1/z)$ 得 $|p(z)|\le M\max(1,|z|^m)$。在单位圆每一点用半径 $1/m$ 的 Cauchy 导数界得 $|p'|\le em M$。到最近网点的弧距至多 $\pi/D$，故有上述估计。

把各网点的实、虚部分别除以固定的 $B$ 并四舍五入成整数，合成离散标签 $J(\varepsilon)$。对任一个实分量 $T$，由 $\cosh u\le e^{u^2/2}$ 得 $\Pr(|T|\ge y)\le2e^{-y^2/2}$。于是量化整数 $Z$ 满足
$$
       E|Z|\le\sum_{\ell\ge1}2 e^{-B^2(\ell-1/2)^2/2}.
$$
用与 $e^{-B|z|}$ 成比例的整数参考律，熵不等式给
$$
       {\rm H}(Z)\le B E|Z|+\log\!\left(\frac{1+e^{-B}}{1-e^{-B}}\right)=o(1)
                  \quad(B\to\infty).
$$
标签熵至多各分量之和，故对任意预定的 $\eta>0$，可固定 $B=B_\eta$ 使 $\mathrm H(J)\le\eta m$。以下熵用自然对数。

对独立符号副本 $\varepsilon'$，Jensen 给
$$
 \Pr(J(\varepsilon)=J(\varepsilon'))=\sum_j \Pr(J=j)^2\ge e^{-\eta m}.
$$
令 $w=(\varepsilon-\varepsilon')/\sqrt m$。同标签时，三角多项式 $p_\varepsilon-p_{\varepsilon'}$ 的圆周上确界至多 $2\sqrt2 B$。另有 $\|w\|^2=2-2m^{-1}\sum_i\varepsilon_i\varepsilon'_i$，故 $\Pr(\|w\|<1)\le e^{-m/8}$。取 $\eta<1/16$ 并令 $m$ 足够大，则同时有同标签和 $\|w\|\ge1$ 的事件 $\mathcal E$ 概率至少 $e^{-\eta m}/2$。

从这个条件律独立抽两次并分别归一得到 $z,z'$。未条件化的 $w,w'$ 有内积为 $m$ 个独立中心变量的平均，每个变量在 $[-4,4]$ 内。Hoeffding 给出
$$
       \Pr_{\mathcal E\times\mathcal E}(|z^\top z'|>\delta)
                    \le8\exp(2\eta m-\delta^2 m/32).
$$
取 $\eta=\delta^2/256$，再由并集界可选出至少 $\lfloor e^{c_\delta m}\rfloor$ 个两两内积绝对值至多 $\delta$ 的向量，例如 $c_\delta=\delta^2/256$。其中无重复或相反向量。它们满足第 1 项，$A_\delta=2\sqrt2 B_\eta$ 即可。

## 3. 使各组低阶矩完全相同

令 $t=\lceil\log_2\max(2,N)\rceil$，$D_k=\binom{m+k}{k}$。给每个向量 $z$ 先配上 $\pm z$ 等概率的分布，取其所有次数不超过 $k$ 的单项式矩组成 $D_k$ 维向量，含常数项一。任取 $D_k+1$ 个这样的矩向量，存在非零线性关系。因常数项一，关系必有两种符号，分别归一即得同一向量在两组不交原对象上的凸表示。

由此递推，$(D_k+1)^j$ 个互异原对象可给出同一矩向量的 $2^j$ 个不交表示。把它们分成 $D_k+1$ 组，各组递归得到 $2^{j-1}$ 个表示，然后在组代表之间作上述正负分割。对每个符号侧，按各子组的第 $l$ 份表示作相同权重组合，$1\le l\le2^{j-1}$。不同组及同组不同份的支撑均不交，所以结论成立。

因 $D_k\le[e(C+1)]^k$，可以先取 $C=C(N,\delta)$ 使 $c_\delta C> t\log(e(C+1))+2$，再取 $k$ 充分大。第 2 节给出的向量就足够做 $t$ 步分割。保留 $N$ 个不交表示并删去零权位置，总支持数至多 $2(D_k+1)^t$，性质全部得证。
