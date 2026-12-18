# 允许先验与有限混合之间有运输误差时的两参数风险律

2026 年 12 月 18 日，独立查新中得到的推论草案，尚待第二次复核。依赖 [v16 混合先验定理](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture.md)和[其 KL 补充](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)。本页未将这些基础结果当成已通过同行评审的定理。本页只研究该族重数表，不能作为两尺全局风险分离的例子。

## 1. 允许近似，仍能给出匹配的上下界

沿用 v16 的频带例。$d=j^8,\ n=\lceil j^{5/2}\rceil,\ \rho=j^3,\ L=\log(2K)\asymp\log\log j$。以 $x_s=\sqrt{(2-\mathbf1_{s=0})m_s}\,\delta_s$ 表示标准化滞后，$E(x)$ 为完整位移。真实先验 $P$ 支撑在 $\|E(x)\|_{\rm op}\le1,\ I+E(x)\succ0$。$B(P)$ 是观测下的最优平均平方 Frobenius 损失，既可以取固定噪声常数的高斯平移，也可以取原始高斯协方差观测。每个实验中估计者只获得其原始数据。

令 $\mathcal Q_N$ 为闭算子球上的至多 $N$ 个对数凹概率测度的混合，点质量也允许。用归一化 $x$ 空间的普通欧氏距离作为运输代价的基础度量。对每个 $N\ge1,\ b\ge0$ 定义
$$
 \mathcal R_N(b)=
 \sup_{P:\ \inf_{Q\in\mathcal Q_N}W_2^2(P,Q)\le b} B(P).
$$
如果 v16 上述基础估计成立，则对两种实验一致有
$$
 \boxed{\displaystyle
 \mathcal R_N(b)\asymp d\min\left\{1,\
 L^{-1/2}+\frac{\log N}{n\rho}+\frac b\rho\right\}.}                  \tag{1}
$$
比较常数与 $N,b,j$ 无关，平移实验中允许依赖固定噪声常数。$b$ 是平方运输距离，改用矩阵 Frobenius 距离后不能直接套用。特别地，若 $B(P)\ge c d$，则对一切 $N$ 有
$$
 \log N+n\inf_{Q\in\mathcal Q_N}W_2^2(P,Q)\gtrsim_c n\rho
$$
（$j$ 充分大）。当 $\log N=o(n\rho)$ 时，即便允许近似，也要付出至少常数乘 $\sqrt\rho$ 的二阶 Wasserstein 距离。这一结论对离散真实先验也有意义。

## 2. 从先验耦合到后验耦合

取任意 $\varepsilon>0$，选择 $X\sim P,X'\sim Q$ 的耦合使 $\mathbb E\|X-X'\|^2\le b+\varepsilon=:b'$。按 $Q$ 的混合表示给 $X'$ 贴标签 $W$，条件于 $X'$ 与 $X$ 独立。于是 $H(W)\le\log N$ 且 $X'\mid W=w$ 对数凹。取 $t\in[n/(2\sigma^2),n/\sigma^2]$。考虑两种联合测度，保留 $(X,X',W)$ 的同一分布，在第一种中 $Y=\sqrt t X+g$，第二种中 $Y=\sqrt t X'+g$，$g$ 是独立标准正态。记第一种的 $(W,Y)$ 期望为 $\mathbb E$。对相同的 $(w,y)$ 记三种后验为

* $\mu$ 是第一种下 $X$ 的后验，
* $\widetilde\mu$ 是第一种下 $X'$ 的后验，
* $\nu$ 是第二种下 $X'$ 的后验。

两种联合测度之间的 KL 至多为 $tb'/2$，由同方差高斯的 KL 公式直接得到。丢弃 $X$ 后再作 KL 链式分解，
$$
 \mathbb E D(\widetilde\mu\Vert\nu)\le tb'/2.
$$
由 $\nu$ 的 $t$ 强对数凹性以及 [v16 的运输界式 (2)](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)，$\mathbb E W_2^2(\widetilde\mu,\nu)\le2b'$。第一种测度中的条件耦合给 $\mathbb E W_2^2(\mu,\widetilde\mu)\le b'$。故
$$
 \mathbb E W_2^2(\mu,\nu)\le 6 b'.                                   \tag{2}
$$
这一步对任意先验耦合都可用。无需 $\mu\ll\nu$，没有对 $\mu$ 与 $\nu$ 直接套运输熵界。

## 3. 上界

给出标签 $W$。在每个 $(w,y)$ 固定后，把实际后验 $\mu$ 与参考后验 $\nu$ 作最优运输耦合，再取两份独立复制，组成两种后验半差。半差的归一化均方偏差至多 $W_2^2(\mu,\nu)$。按 [v16 KL 补充第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)的一次矩分割和角度积分，实部及虚部的误差总代价至多
$$
     C \rho^{-1} W_2^2(\mu,\nu) .
$$
具体地，在频带上每个滞后还原时平方因子至多 $1/(4\rho)$，相位平移保模。每带 Parseval 正好将平方积分还原为系数平方和。对数凹一次二次矩比较只需对 $\nu$ 的投影使用。带外误差项依然用 $\mu$，在真实联合测度下，归一化后验样本减 $Y/\sqrt t$ 的边缘律仍为高斯，是否给出标签不影响这点。因此第 2 节原来的 $h_1/(n\rho)$ 可直接替换成 $C b'/\rho$。由 (2)，已知标签平移风险一致至多
$$
 C_\sigma d(L^{-1/2}+b'/\rho+S_0/n),
$$
其中 $S_0/n=o(1/L)$ 为 v16 带外项。先做条件角度积分再对 $(W,Y)$ 积分，避免选择可测最优耦合的额外步骤。

对真实测度有 $W-X-Y$，所以隐去标签按 [v16 的 I-MMSE 积分](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-poincare.md)只需加 $C_\sigma d\log N/(n\rho)$。这也可由 [Guo、Shamai、Verdú 的定理 2 和定理 10](https://arxiv.org/pdf/cs/0412108#page=13)得到。真实协方差实验再用 v16 混合先验稿第 5 节的逐先验比较，带外单独估计。令 $\varepsilon\downarrow0$，与中心规则取小即得上界。

## 4. 运输代价方向的下界

由于 $\mathcal R_N(b)\ge\mathcal R_N(0)$，原定理已给出前两项。证明第三项可只用一个参考分量。$b>0$ 时取 v16 第 6 节全部 $J=\lfloor(U-1)/2\rfloor$ 行，每行独立均匀选一格，令
$$
 \lambda=c_0\min(1,\sqrt{b/\rho}).
$$
第 6 节实偶窗口给出位移符号绝对值至多 $\lambda$，正频率全在带内，$m_s\le3\rho$。Parseval 给出逐点
$$
 \|X\|^2=\sum_{s\in D}2m_s\delta_s^2
 \le 3\rho\|f_\gamma\|_{L^2}^2\le3\rho\lambda^2.
$$
因此取足够小的固定 $c_0$ 后，$W_2^2(P,\delta_0)=\mathbb E\|X\|^2\le b$。真值算子范数余量同原稿。给定其他行，以删除本行为共同参考，第 (6) 式给行互信息至多 $C_\sigma n\rho\lambda^2/U\lesssim_\sigma c_0^2 L$。固定 $c_0$ 可使 Fano 错误率有正常数下界。第 (5) 式解码给出
$$
 B(P)\gtrsim_\sigma d\lambda^2 J/U\gtrsim_\sigma d\min(1,b/\rho).
$$
与另两项取最大只差绝对常数，故得式 (1)。

## 5. KL 近似推论及光滑化

还可定义 $a_N(P)=\inf_{Q\in\mathcal Q_N}D(P\Vert Q)$。给定 $Q$，把混合标签按 $Q(dW\mid X)$ 贴到 $P$ 上。若 KL 有限，两联合分布的 KL 就是 $D(P\Vert Q)$。先按 $W$ 分解便有 $\mathbb E_P D(P_{X|W}\Vert Q_{X|W})\le D(P\Vert Q)$，且 $I_P(X;W)\le\log N$。所以由 v16 KL 推广，
$$
 B(P)\lesssim d\min\{1,L^{-1/2}+(\log N+a_N(P))/(n\rho)\}.
$$
对预算 $\inf_N(\log N+a_N(P))\le h$ 取最坏风险，匹配下界来自 v16 原来的等权混合。这里没有声称固定 $N$ 与固定 KL 容差各自都有匹配下界。

原定理有限混合下界的每个分量还能选为满维、在开球内处处正且光滑的强对数凹密度。将每个原分量与协方差 $\tau^2 I$ 的高斯卷积，在开球 $\|E(x)\|_{\rm op}<1$ 内乘 $\exp(-\tau\|x\|^2)$，球外置零，逐个分量归一，保持原混合权重。卷积保持对数凹，见 [Saumard 与 Wellner 第 3 节](https://arxiv.org/pdf/1404.5886#page=13)。额外二次项提供强对数凹性。每个下界使用有限个分量且原支撑距球边界有正余量，因此固定 $j$ 后 $\tau\downarrow0$ 时各分量弱收敛。球内闭包紧，可作几乎处处收敛耦合。两通道在原支撑连续且条件分布按全变差收敛。投影到共同有界决策球后，损失一致有界且随真值一致连续，故风险收敛对规则一致，可取下确界。选足够小的正 $\tau$ 就能保留下界的一半。式 (1) 新增的 $b>0$ 构造只需原先保留一半运输预算，平方距离连续性使光滑化后仍合法。强凸模量可随 $j$ 变化。

对固定的 $j$，每个光滑化密度在开球内有正下界与有限上界，因此与开球均匀分布双向 KL 都有限。即使在这个范围，达到固定正比例 $d$ 的先验也必须满足 $\log N+a_N(P)\gtrsim n\rho$。所以 KL 障碍无需借助奇异分布。
