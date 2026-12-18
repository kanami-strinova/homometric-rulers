# 混合先验定理的全维加强与最小标签成本

2026 年 12 月 18 日。对 [v16 混合先验定理](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture.md)及其 [KL 版本](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)的补充推导，已附[独立 AI 复核](review-entropy.md)，尚未专项查新。以下下界只用 v16 第 2 节构造和第 6 节模板，独立于真实协方差实验的反演上界。

**结论。** 原下界可以要求每个分量都有全维光滑密度。在熵预算 $0\le h\le J\log K$ 内，可以用同一个先验同时达到基准项和混合项的下界，并证明这个先验即使允许连续隐变量和 KL 近似，最低标签成本也恰好为 $h$。这里 $J=\lfloor(U-1)/2\rfloor$，$J\log K\asymp n\rho$。不要求核对任意两个同差尺的风险比即可证明这条关于先验的结论。

## 1. 一条精确的分离引理

对概率分布 $P$ 定义
$$
 \mathcal C(P)=\inf_{W,Q}
 \left\{I(X;W)+\int D(P_{X\mid W=w}\Vert Q_w)\,P_W(dw)\right\},\quad X\sim P.
$$
标签可为任意标准 Borel 变量，$Q_w$ 是可测对数凹概率核。可限定参考分量在闭算子球内。下界甚至允许其在整个空间取值。

设 $P=\sum_{a\in\mathcal A} p_a P_a$，$\mathcal A$ 有限，$p_a>0$，每个 $P_a$ 对数凹且支撑在紧凸集 $C_a$。若对所有**有序**标签对 $(a,b)$，包括 $a=b$，下列集合两两不交，
$$
                    (2C_a+C_b)/3 ,
$$
则
$$
              \boxed{\mathcal C(P)=H(p).}                       \tag{1}
$$
最少对数凹分量个数也恰好为 $|\mathcal A|$。

**证明。** 固定任意对数凹测度 $Q$，置 $q_a=Q(C_a)$。由对数凹测度的集合定义及 Cauchy，
$$
 1\ge\sum_{a,b} Q((2C_a+C_b)/3)
 \ge \Big(\sum_a q_a^{2/3}\Big)\Big(\sum_a q_a^{1/3}\Big)
 \ge \Big(\sum_a\sqrt{q_a}\Big)^2.                               \tag{2}
$$
取 $A$ 为样本所属的集合编号，它几乎处处由 $X$ 唯一确定。对任意给定的替代标签 $w$，记 $r_a=P(A=a\mid w)$、$q_a=Q_w(C_a)$。把 KL 投影至 $A$，加上集合外的剩余类别（实际概率为零）。设 $Z=\sum_a\sqrt{q_a}\le1$。若条件 KL 有限，则 $Z>0$ 且
$$
 \begin{aligned}
 D(P_{X\mid w}\Vert Q_w)-H(r)
 &\ge\sum_a r_a\log(r_a^2/q_a)\\
 &=2 D(r\Vert(\sqrt{q_a}/Z)_a)-2\log Z\ge0.
 \end{aligned}
$$
因此任何替代方案至少付出 $I(A;W)+H(A\mid W)=H(A)$，原标签取 $Q_a=P_a$ 达到等号。若要求精确对数凹混合，任何正权分量都全部落于 $\bigcup_a C_a$ 中。此时 $\sum q_a=1$ 与 (2) 强制它只落于一个 $C_a$ 中，因此至少需要 $|\mathcal A|$ 项。证毕。

**适用于整个矩阵的编码。** 令 $u_1,\ldots,u_K$ 为 $\mathbb R^K$ 的标准单位向量。若每个标签 $a$ 是长度 $m$ 的字串，有线性映射 $R$ 将 $C_a$ 逐行送入各球 $B(u_{a_i},\eta)$，其中 $\eta<\sqrt2/6$，则上述分离自动成立。确实不同有序符号对对应的中心 $(2u_i+u_j)/3$ 互异，任意两中心距离至少 $\sqrt2/3$。两个不同的有序字串对至少在一行的有序符号对不同。对该行应用线性映射、取像即知不同内分集不交。这个证明直接对整个字串成立，不需要对数凹近似核按行独立。

## 2. 在同一个全维先验中实现两种难度

参数和实验同 v16。对任一固定 $\sigma>0$（平移噪声尺度），存在 $c=c(\sigma)>0$，同时适用于平移和所有真实尺实现。只考虑真实协方差时可选绝对常数。记 $\mathcal T$ 为第 6 节的线性窗口合成，令幅度因子 $\lambda=1$，编码表本身吸收所有幅度。由该节式 (5)，
$$
 \|\mathcal T(b)-\mathcal T(b')\|_F^2
 \ge d\|b-b'\|_F^2/(16U).
$$
故有线性左逆 $R_0$，可由先正交投影到像空间再取逆实现，$\|R_0\|_{F\to F}\le4\sqrt{U/d}$。坐标 $x$ 与完整 Toeplitz 位移 $E(x)$ 间线性一一对应。下文直接写矩阵位移。

令 $0\le h\le J\log K$，$m=\lfloor h/\log K\rfloor$，$h'=h-m\log K$。取 $k=\lceil\sqrt L\rceil$。造 $J\times K$ 的实表 $b$，各行独立。

* 前 $m$ 行各等概率取 $cu_i$，$1\le i\le K$。
* 若 $h'>0$，下一行仍取 $cu_i$，以某个熵恰为 $h'$ 的概率向量抽取。可沿点质量与均匀分布之间的线段用连续性取得。
* 其余行前 $k$ 格独立取 $[-c/k,c/k]$ 上的均匀分布，后面为零。

前两类行的选择构成原标签 $A$，$H(A)=h$。各行一范数至多 $c$，故 $\|\mathcal T(b)\|_{\rm op}\le c$。取 $c\le1/4$，再加独立的全维对数凹随机 Toeplitz 位移 $\Xi$，满足
$$
 \|\Xi\|_{\rm op}\le1/4,\qquad
 \|R_0\Xi\|_F\le c/10.
$$
具体可在 $d$ 维 Toeplitz 线性空间取半径 $\tau=\min(1/4,c\sqrt{d/U}/40)$ 的 Frobenius 球内密度
$$
        f(M)\propto \exp\big[-1/(1-\|M\|_F^2/\tau^2)\big]
$$
并在其余处取零。势函数是非减凸函数与凸函数的复合。边界处所有阶导数都趋零。这给出全维紧支撑光滑对数凹密度。也可仅用该球上的均匀分布。

真值为 $I_d+\mathcal T(b)+\Xi$，其特征值均在 $[1/2,3/2]$。给定 $A$ 后，编码盒的线性像与独立光滑噪声卷积仍是光滑且全维的对数凹分布，见 [Saumard–Wellner 综述第 3 节](https://arxiv.org/pdf/1404.5886#page=13)。每个条件分布的闭支撑 $C_a$ 是紧凸集。在原标签对应的行上取 $R_0/c$，各条件支撑逐行都在相应单位向量的半径 $1/10$ 球内。第 1 节直接给出
$$
 \mathcal C(P)=h,\qquad
 \inf_{\text{精确对数凹表示}} I(X;W)
   =\inf_{\text{离散精确对数凹表示}} H(W)=h.                      \tag{3}
$$
没有符号行时按单分量解释。若 $h=m\log K$，最小精确分量数恰为 $K^m$。全维分别指各分量在 $d$ 维空间内有内点。未要求其支撑覆盖整个算子球。

## 3. 同一先验的风险下界

给解码器额外提供 $\Xi$，这只会降低贝叶斯风险。减去已知中心及 $\Xi$ 后，对线性像作正交投影再解码。条件于 $\Xi$ 后的两种实验在改动单格 $\Delta$ 时的 KL 不超过
$$
 C_\sigma n\rho\,\Delta^2/U.
$$
平移实验由均值差给出。真实实验因谱下界仍有 $1/2$，上游二阶展开照用。注意这里给出的是 $\Xi$ 的值，无须把协方差采样数据本身变换到无扰动的协方差模型。

给出其他行、删除目标行作共同参考，Fano 检验使前 $m$ 行每行的平方误差至少为常数乘 $c^2$，因相对熵至多 $C_\sigma c^2 L$。对连续编码行给出其余格及本格经 $k/c$ 缩放后的小数部分，两点检验给每格误差至少为常数乘 $c^2/k^2$。$c$ 固定足够小即可同时满足。故
$$
 B_{\mathcal Y}(P)
 \gtrsim_\sigma \frac dU
 \left(m+\frac{J-m-\mathbf1_{h'>0}}{k}\right)
 \gtrsim_\sigma d\min\left(1,\frac1{\sqrt L}+\frac{h}{n\rho}\right).
$$
最后一步分 $m\ge J/2$ 和 $m<J/2$。前者已有常数倍 $d$，后者至少 $J/2-1$ 行用于连续编码，且 $h/(n\rho)\lesssim(m+1)/U$。这条证明用到同一先验下的逐行逐格下界，未把不同先验的风险相加。$h>J\log K$ 时取全部 $J$ 行均匀编码即在预算内达到饱和量级。

对分量数上限 $N$ 的版本，直接取 $m=\min(J,\lfloor\log N/\log K\rfloor)$ 且 $h'=0$，所需分量数 $K^m\le N$。对数取整至多差一行，仍由连续行或已饱和的离散行吸收。若接受 v16 证明的上界，则上下界在各分量都要求全维光滑时仍匹配。这里没有证明同差尺之间的极小极大比值发散。

## 4. 不预先指定标签条件律的变分表示

该附记独立于前面三节，也允许将对数凹参考族改为其他任意给定的参考族。取标准 Borel 空间上的概率 $\lambda(dw)$ 和可测参考核 $Q_w$，置 $M=P(dx)\lambda(dw)$，$N=Q_w(dx)\lambda(dw)$。令 $r(x,w)$ 为 $N$ 相对 $M$ 的绝对连续部分的密度。则
$$
 \boxed{\displaystyle
 \mathcal C(P)=
 \inf_{\lambda,Q}\int -2\log\left(\int\sqrt{r(x,w)}\,\lambda(dw)\right)P(dx).
 }                                                                    \tag{4}
$$
对密度 $r$ 用的是联合测度的 Lebesgue 分解，故无需逐个标签额外选择可测版本。记 $Z(x)=\int\sqrt r\,d\lambda$，则 $\int Z^2dP\le1$，右端积分在扩充实数意义有定义，取值非负。这里各 $Q_w$ 是概率分布，而 $Z^2P$ 一般只是质量不超过一的测度。

取 $X$ 边缘为 $P$ 的任意联合分布 $R$，标签边缘为 $\lambda_R$。链式法则给
$$
 D(R\Vert M)+D(R\Vert N)
 = I_R(X;W)+\mathbb E_R D(R_{X\mid W}\Vert Q_W)
    +2D(\lambda_R\Vert\lambda).
$$
对 $R,\lambda,Q$ 同时取下确界，右端即为 $\mathcal C(P)$，因为对每个 $R$ 可取 $\lambda=\lambda_R$。换个顺序，固定 $\lambda,Q$。有限的左端要求 $R\ll M$ 且 $R\ll N$。若 $P(Z=0)>0$ 则不存在这样的 $R$。否则令 $R_*(dx,dw)=M(dx,dw)\sqrt{r(x,w)}/Z(x)$。它的第一边缘恰好是 $P$，且 $R_*\ll M,N$。对所有满足绝对连续的 $R$ 有
$$
 D(R\Vert M)+D(R\Vert N)=
       2 D(R\Vert R_*) -2\int\log Z\,dP.
$$
这是在 $R$ 下相加两个对数密度比所得。各项负部可积，因为任意两个概率间对数似然比的负部在分子测度下可积，且 $\int Z^2dP\le1$。因此允许左端正无穷。取 $R=R_*$ 即得 (4)。相应的有限分格恒等式在[核查脚本](audit-mixture-check.py)中以 200 组连续分段常数密度验证。该概率恒等式来自通常的熵变分与几何均值，未主张该恒等式本身有优先权。

特别地，对纯离散 $P$，任何对数凹参考要么无原子，要么为单点质量。若 $\alpha_x$ 表示参考权重中恰为 $\delta_x$ 的质量，则 $P$ 的每个正原子上 $Z(x)=\alpha_x/\sqrt{P\{x\}}$，最优取 $\alpha_x=P\{x\}$，故 $\mathcal C(P)=H(P)$。第 1 节说明即使去掉所有原子，也可以有这种精确熵代价。


## 5. 即使每一分量都覆盖全域，结论也稳定

第 2 节把奇异分量替换为光滑分量，但不同标签的支撑互不相交。这里再要求每个分量在同一个开算子球 $\mathcal O=\{x:\|E(x)\|_{\rm op}<1\}$ 内处处有正密度。以下仍保留风险下界，标签实际最低成本可任意逼近 $h$。一般不主张此时精确等于 $h$。

固定 $j,h$，在归一化坐标中把每个条件密度 $p_a$ 替换为
$$
 p_{a,\varepsilon}(x)=
 \frac{\mathbf1_{\mathcal O}(x)\exp(-\varepsilon\|x\|_2^2)
             (p_a*\varphi_\varepsilon)(x)}
      {\int_{\mathcal O}\exp(-\varepsilon\|u\|_2^2)
             (p_a*\varphi_\varepsilon)(u)\,du},
$$
其中 $\varphi_\varepsilon$ 是协方差为 $\varepsilon^2 I$ 的高斯密度。分量数和原权重保持不变。每个新分量在开球内严格正、光滑，强对数凹模量至少 $2\varepsilon$。不要求该模量对维数一致，也不主张密度在边界光滑。新先验仍给严格正定真值以概率一。

$\varepsilon\downarrow0$ 时，各分量全变差收敛于原分量，因为高斯卷积为 $L^1$ 近似恒等映射，原密度质量全在 $\mathcal O$ 内。故新混合 $P_\varepsilon$ 全变差收敛于 $P$。任一实验中把位移估计投影至 Frobenius 半径 $\sqrt d$ 的闭球，损失至多 $4d$，于是贝叶斯风险变化至多 $4d\,\mathrm{TV}(P_\varepsilon,P)$。每个 $j,h$ 可以选足够小的正 $\varepsilon$，使第 3 节的所有风险下界至多损失因子二。

还可直接验证复杂度不会突然消失。对任意 $P'$ 令 $A'$ 取原来的分支编号，落在所有 $C_a$ 之外时置为 $\star$，并写 $\delta=P'(A'=\star)$。则
$$
 \mathcal C(P')\ge H(A')-2H_2(\delta),
$$
其中 $H_2$ 为二元熵。事实上给定替代标签 $w$，记外部概率为 $r_\star$。第 1 节非星号部分的 $\sum_a r_a\log(r_a^2/q_a)$ 由 (2) 和 Gibbs 不等式至少为 $2(1-r_\star)\log(1-r_\star)$。再加入星号部分，下界为 $-2H_2(r_\star)$。条件平均用二元熵的凹性即得。应用于 $P_\varepsilon$，因每个固定 $j$ 的标签数有限，$H(A')\to h$ 且 $\delta\to0$。原分量表示给 $\mathcal C(P_\varepsilon)\le h$，故 $\mathcal C(P_\varepsilon)\to h$。

当 $h=m\log K$ 且 $m\ge1$ 时，取 $\varepsilon$ 足够小使 $\mathcal C(P_\varepsilon)>\log(K^m-1)$。任何至多 $K^m-1$ 个对数凹分量的精确表示均违反该下界。于是即便各分量都有相同的满支撑，最小精确分量数仍可严格等于 $K^m$。该论证先固定 $j,h$ 再选平滑尺度，不能导出各分量重叠质量的一致正下界。
