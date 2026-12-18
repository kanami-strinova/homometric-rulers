# 允许各混合分量偏离对数凹分布

这是[混合先验定理](trial-mixture.md)的补充证明。沿用那篇的参数与两种观测。可以把条件放宽为存在标准 Borel 标签 $W$ 和可测的对数凹参考概率核 $Q_w$，满足
$$
 I(X;W)+\mathbb E\,D_{\rm KL}(P_{X\mid W}\Vert Q_W)\le h.               \tag{1}
$$
参考律取在归一化坐标的闭算子球内。真实先验仍要求真值正定。此时最坏贝叶斯风险仍然是
$$
        \asymp d\min\{1,L^{-1/2}+h/(n\rho)\}.
$$
下界直接沿用原定理，只需证明上界。下面论证还解释了为何偏差用前向相对熵。所有复杂度都按联合分布计算，估计时看不到标签。

## 1. 条件后验之间的二次运输

若 $\nu$ 是模量 $t$ 的强对数凹概率测度，支撑在紧凸域内，$\mu\ll\nu$，则
$$
 W_2^2(\mu,\nu)\le4 D_{\rm KL}(\mu\Vert\nu)/t.                         \tag{2}
$$
这里给一个不追求常数的推导。在 $\nu$ 的仿射支撑上以 $p$ 表示其密度。对连续有界的 $f,g$ 满足 $f(x)-g(y)\le t\|x-y\|^2/4$，由强对数凹性
$$
 \sqrt{e^{f(x)}p(x)e^{-g(y)}p(y)}\le p((x+y)/2).
$$
Prékopa–Leindler 不等式给 $(\int e^f d\nu)(\int e^{-g}d\nu)\le1$，故 $\log\int e^f d\nu\le\int g d\nu$。熵变分界给 $\int f d\mu-\int g d\nu\le D_{\rm KL}(\mu\Vert\nu)$，紧集上用运输对偶即得 (2)。该对偶在这里也可通过将紧集用有限网逼近、对网用有限运输线性规划对偶得到，二次代价在紧集上一致连续，双边势可用代价的下确界及上确界延拓。点质量的情形显然。

给定 $w$ 和平移观测 $Y_t=y$。实际后验 $\mu$ 来自 $P_{X\mid w}$，参考后验 $\nu$ 来自 $Q_w$。参考后验强对数凹模量为 $t$。两先验使用相同观测核，相对熵链式法则给
$$
 \mathbb E_{W,Y_t}D_{\rm KL}(\mu\Vert\nu)
 \le h_1:=\mathbb E D_{\rm KL}(P_{X\mid W}\Vert Q_W).
$$
在每一个给定的 $(w,y)$ 下取最优运输耦合，做两份独立复制。两组归一化半差记作 $V,V'$，则 $\mathbb E_{w,y}\|V-V'\|_2^2\le4 D_{\rm KL}(\mu\Vert\nu)/t$，其中下标表示固定 $w,y$ 的条件期望。下文先在每个 $(w,y)$ 下积分角度后用这个界，最终只对后验本身的量取平均，不要求跨 $(w,y)$ 选择可测的最优耦合。

## 2. 一次矩排序对扰动稳定

按主稿第 3 节的规则从 $V,V'$ 还原滞后并作频带变换。固定角度，先对实部处理，记实际与参考向量为 $v,v'$。写
$$
 a_i=\mathbb E_{w,y}|v_i|,\qquad
 b_i=\mathbb E_{w,y}|v'_i|,\qquad
 e_i=(\mathbb E_{w,y}|v_i-v'_i|^2)^{1/2}.
$$
由参考后验对数凹及其方差界，$(\mathbb E_{w,y}|v_i'|^2)^{1/2}\lesssim b_i\lesssim_\sigma1/\sqrt L$。故
$$
 |a_i-b_i|\le e_i,\qquad
 \mathbb E_{w,y}|v_i|^2\lesssim a_i^2+e_i^2.
$$
若 $e_i\ge a_i/2$，第二式直接用 $Ce_i^2$ 控制。其余指标 $a_i\le2b_i\lesssim_\sigma1/\sqrt L$。对这些指标用主稿的前 $q$ 项与余项不等式，因删除指标只会使 $A_q$ 减小，得到
$$
 \sum_i\mathbb E_{w,y}|v_i|^2
 \lesssim_\sigma L^{-1/2}\mathbb E_{w,y}M+
       q^{-1}\mathbb E_{w,y}M^2+\sum_i e_i^2 .
$$
这里 $M$ 自始至终用**实际后验半差**，它的平均平方控制只用实际真值的算子范数和无条件高斯噪声。虚部同理。Parseval 给出实虚部最后一项加起来的归一化圆周积分至多
$$
 \sum_{s\in D}\frac{\mathbb E_{w,y}|V_s-V_s'|^2}{2m_s}
 \le C D_{\rm KL}(\mu\Vert\nu)/(t\rho).
$$
对真实 $(W,Y_t)$ 积分。带外逐坐标估计不变，故已知标签时风险至多 $C_\sigma d(L^{-1/2}+h_1/(n\rho)+S_0/n)$。隐去标签仍按主稿积分 I-MMSE，代价至多 $C_\sigma d I(X;W)/(n\rho)$。两项由 (1) 合并。真实协方差实验再用主稿第 5 节式 (4)。
