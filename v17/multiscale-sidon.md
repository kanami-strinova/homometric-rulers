# 各频带重数不同的完整球极小极大风险

2026 年 12 月 18 日。新推导，已附[独立 AI 复核](review-example.md)，尚未专项查新。以下给定共同重数表与频带结构，不假设有固定比例的频带具有相同重数，也不声称任一指定重数序列都能由完整尺实现。

## 1. 模型与结论

沿用 [v13 频带稿](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v13/review-lift-risk.md)的模型。$T=T_0+T(z)\succ0$ 是实对称 Toeplitz 协方差，$T(z)_{ab}=z_{|a-b|}$，$\|T(z)\|_{\rm op}\le r$，$0<r\le1$。中心是单位矩阵，或更一般地 $\|T_0\|_{\rm op}\le2$ 且 $T_0\succeq b_0 I$，$b_0>0$ 固定。在完整尺 $S$ 观测 $n\ge1$ 个独立实高斯向量，均值零，协方差 $T_{SS}$，记重数为 $m_h$。风险 $\mathcal M$ 是允许任意估计器的完整矩阵平方 Frobenius 极小极大风险。也可换成独立标准高斯坐标的平移实验 $Y_h=\sqrt{c_h}z_h+g_h/\sqrt n$，$c_h=(2-\mathbf1_{h=0})m_h$，目标与损失不变。固定倍数的平移噪声只改变常数。

取充分大整数 $q$，$K=\lceil q^{5/2}\rceil$，$W=\lceil e^{12q}\rceil$，取 [v11 全系数选频引理](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v11/all-coefficients.md) 的互异整数 $b_i\in[1,W]$。令 $U\ge3,\ H>12U$，两者为整数。设
$$
 p_i=C+H b_i,\qquad E_i=p_i+[0,4U],\qquad h_i=p_i+2U,\quad E=\bigcup_i E_i.
$$
频带均为整数带并含两端，位于 $[7d/12,3d/4]$。按有效重数重新排列频带及对应频率。设 $0<\rho_1\le\cdots\le\rho_K$，某固定常数 $C_0$ 使
$$
 \sum_{h\in E_i}\frac1{m_h}\le C_0 U/\rho_i,\qquad
 m_{h_i+b}\le C_0\rho_i\quad (|b|<U),\qquad
 S_0\log d:=\Big(\sum_{h\notin E}1/m_h\Big)\log d\le C_0 U/\rho_1 .             \tag{1}
$$
末项只用最大 $U/\rho_i$，故允许题设的更强假定。设
$$
 \sigma_i^2=\frac{U}{nr^2\rho_i},\quad
 V=\sum_{i=1}^K\sigma_i^2,\quad
 s=\max\{m\in\{0,\ldots,K\}:\ \sum_{i\le m}\sigma_i\le1\},
$$
$$
 A=\sum_{i\le s}\sigma_i^2,\qquad
 B_i=\sigma_i\sqrt{\log(e+i\sigma_i)},\qquad B=\max_{s<i\le K}B_i .
$$
空和及空最大值取零。则两种实验分别有
$$
 \boxed{\displaystyle
 \frac{\mathcal M}{dr^2}\asymp
 \min\big\{1,\ V,\ A+B+q^{-1}\big\}.}                              \tag{2}
$$
常数只依赖 $C_0,b_0$、固定噪声倍率及选频常数。结论统一适用于所有 $n,r$，每个实现该表的完整尺分别成立。第一段 $A$ 对最难的少数频带逐项付费。$B_i$ 只在前 $i$ 条内编码，$i\sigma_i$ 衡量在该噪声下能区分多少稀疏位置。对数项在上下界中相同。

## 2. 后验半差上界

取有限先验。给定数据独立抽两份后验样本 $z',z''$，令 $Z=(z'-z'')/(2r)$。有 $\|T(Z)\|_{\rm op}\le1$，Bayes 风险为 $2r^2\mathbb E\|T(Z)\|_F^2$。每个固定实线性形式满足
$$
 \Pr(|a^\top Z|\ge t)\le2\exp[-c nr^2 t^2/\textstyle\sum_h(a_h^2/m_h)] .          \tag{3}
$$
平移实验只需两个样本分别减去反归一化的观测再用高斯尾界和并集，调整前置常数或指数即得。协方差实验可直接验证如下。给滞后坐标加权内积 $\langle\cdot,\cdot\rangle_c$。估计 $\widetilde z$ 取样本二阶矩减中心后逐滞后平均。对任意固定 $v$ 满足 $\|T(v)\|_{\rm op}\le1$，$n\langle v,\widetilde z-z\rangle_c$ 是 $n$ 个独立中心化高斯二次型之和。白化矩阵的算子范数至多 3，平方 Frobenius 范数至多 $9\|v\|_c^2$。逐特征值用高斯二次型矩母函数，在 $|\lambda|\le1/12$ 时，对两份后验复制分别减去 $\widetilde z$ 再用 Cauchy 得
$$
 \log\mathbb E\exp(\lambda nr\langle v,Z\rangle_c)\le18n\lambda^2\|v\|_c^2.
$$
对正概率事件 $F$ 取 $v=\mathbb E[Z\mid F]$ 和 $\lambda=r/36$，由条件 Jensen 得 $nr^2\|v\|_c^2\le72\log(1/\Pr(F))$。两侧尾事件分别代入即可。没有假设滞后误差独立。

直接逐项用 (3) 得 $\lesssim dr^2 V$，因为 $S_0/(nr^2)\lesssim\sigma_1^2$。中心估计给 $dr^2$。若 $s=0$，则 $\sigma_1>1$ 且 $B>1$，上界已足。下设 $s\ge1$，故 $\sigma_1^2\le A\le1$。

取任意角度 $\theta$，令
$$
 v_i=\Re\left[e^{\mathrm i H b_i\theta}
 \sum_{b=0}^{4U}(1-(p_i+b)/d)Z_{p_i+b}e^{\mathrm i b\theta}\right]
$$
或全部换成虚部。由 (1) 和 (3)，$\Pr(|v_i|>t)\le2e^{-c t^2/\sigma_i^2}$。另有随机 $M$ 使
$$
 A_q(v):=\sum_{i\le q}v_i^*+\sqrt q\|v^*_{>q}\|_2\lesssim M,\qquad
 \mathbb E M^2\lesssim1 ,                                               \tag{4}
$$
其中 $v^*$ 是绝对值降序。具体按 [v13 频带稿第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v13/review-lift-risk.md)用 $V_b=2F_{2b}-F_b$ 滤波，$F_b$ 为 Fejér 核。先以指数单位向量测试 $T(Z)$，中心 $\lfloor2d/3\rfloor$、宽度 $\lfloor d/8\rfloor$ 滤得正频部分再平移 $-C$。带外项 $N$ 在 $8d$ 点插值，用 (3) 得 $\mathbb E\|N\|_\infty^2\lesssim S_0\log d/(nr^2)\lesssim \sigma_1^2$。若 $|C|$ 很大，先在未平移的原正频上对 $N$ 插值，因为平移不影响模。去掉 $N$ 后，在 $\theta+(x+2\pi\ell)/H$ 乘 $V_{4U}((x+2\pi\ell)/H)$ 平均，$H>12U$ 使低频精确消去。对 $x,-x$ 平均再应用选频不等式，即得 $M=1+\|N\|_\infty$。

先把前 $s$ 项直接估成 $\mathbb E\sum_{i\le s}v_i^2\lesssim A$。若 $s=K$ 则已足。否则，在余下各项上取阈值 $D B$，其中 $D$ 为足够大的绝对常数（允许依赖 (1)）。令 $x_i=B/\sigma_i\ge1$。有
$$
 \log(e+iB)\le\log x_i+\log(e+i\sigma_i)\le 2 x_i^2 .
$$
对超过阈值的项用分布尾积分，
$$
 \begin{aligned}
 \mathbb E\sum_{i>s}v_i^2\mathbf1_{\{|v_i|>DB\}}
 &\lesssim_D B^2\sum_{i>s}e^{-cD^2 x_i^2}\\
 &\lesssim_D B^2\sum_{i\ge1}(e+iB)^{-2}\lesssim_D B .
 \end{aligned}                                                       \tag{5}
$$
最后一步将和式以上限从零开始的积分控制。**不把尾部绝对最大值单独估成 $O(B)$**，那样会出现额外对数。对余下小项，前 $q$ 个最大绝对值的平方和至多 $DB A_q(v)$，更小项平方和至多 $A_q(v)^2/q$，因为删除坐标不会增大任一个次序统计量。由 (4)–(5)，
$$
 \mathbb E\|v\|_2^2\lesssim A+B+1/q .
$$
积分角度并相加实虚部，带内 $1-h/d\ge1/4$，由 Parseval 即得带内风险上界。带外 $S_0/(nr^2)\lesssim A$，故完成有限先验估计。

**到极小极大的过渡。** 平方损失下可将位移估计投影至 Frobenius 半径 $r\sqrt d$ 的球。用任一处处正密度的概率为支配测度，在向量值 $L^\infty$ 上这些规则构成弱星紧凸集。每个合法真值下风险弱星下半连续，因为平方项是有界可测测试向量给出的仿射泛函之上确界，所有合法协方差均严格正定。对每个有限参数子集，用有限维混合概率单纯形上的极小极大定理得到相同上界。弱星紧性和闭风险次水平集的有限交性质给全参数上界。

## 3. 三个同时可用的下界

以下用同一线性窗口合成。令 $J=\lfloor(U-1)/2\rfloor$，
$$
 G_\ell(\theta)=\frac{F_U(\theta-2\pi\ell/U)+F_U(\theta+2\pi\ell/U)}{2U},
 \qquad 1\le\ell\le J .
$$
$G_\ell\ge0$ 且 $\sum G_\ell\le1/2$。对实表 $a=(a_{\ell i})$，令 $T_a$ 的非负滞后为
$$
         2r\sum_\ell G_\ell(\theta)\sum_i a_{\ell i}\cos(h_i\theta)
$$
的非负 Fourier 系数。只要每行 $\|\sum_i a_{\ell i} e^{\mathrm i b_i x}\|_{\infty,x}\le c_*$，便有 $\|T_a\|_{\rm op}\le rc_*$，因为 $h_i=C+2U+H b_i$。取 $c_*=\min(1/4,b_0/2)$，使 $T_0+T_a$ 合法，谱下界至少 $b_0/2$。

频率 $h_i+b$ 的位移系数为 $r(1-|b|/U)_+ U^{-1}\sum_\ell a_{\ell i}\cos(2\pi\ell b/U)$。取连续 $U$ 个居中的余数，乘子至少一半，余弦列正交且平方和 $U/2$。故
$$
 \|T_a-T_{a'}\|_F^2\ge\frac{dr^2}{16U}\|a-a'\|_F^2 .
$$
任一估计扣除中心后正交投影到线性像再取逆，得到系数表估计，原损失至少为对应的右端。对于只改第 $i$ 列某个格子 $\Delta$ 的两个合法表，使用 (1) 的中央重数上界、归一化坐标或观测子矩阵的平方 Frobenius 范数上界 $4 C_0 r^2\rho_i\Delta^2/U$，由高斯公式得
$$
           D_{\rm KL}(P_a\Vert P_{a'})\lesssim\Delta^2/\sigma_i^2.       \tag{6}
$$
因此统一只需控制可行行以及单格检验。不能假定各窗口使用不同样本。

**前缀项 $A$。** 若 $s=0$，第一列每行用等概率 $\pm c$，其余零，$c$ 固定充分小。由 (6) 与 Pinsker，每行风险至少为正常数，$J\asymp U$，故已给满阶下界。下设 $s\ge1$。每行前 $s$ 格独立均匀取 $[-c\sigma_i,c\sigma_i]$，其余零。每行一范数至多 $c$。给出其他格及目标格除以 $c\sigma_i$ 后的小数部分，几乎处处剩两个等概率候选。取 $c$ 小使 (6) 的 KL 不超过 $1/8$，每格均方误差至少 $c'\sigma_i^2$。合计归一化风险 $\gtrsim A$。

**尾部 $B$。** 注意
$$
             A\ge \sigma_i/2\qquad(i>s).                       \tag{7}
$$
若 $\sigma_{s+1}\le1/2$，则前 $s$ 项一范数大于 $1/2$，每项均至少为 $\sigma_i$。否则 $\sigma_1\ge1/2$ 且 $\sigma_1^2\ge\sigma_i/2$。所以 $i\sigma_i<16$ 时，$B_i\lesssim A$。任取剩余的 $i>s$，写 $x=i\sigma_i\ge16$，$k=\lceil 1/B_i\rceil$，前 $i$ 列分成 $k$ 组，每组 $m=\lfloor i/k\rfloor$ 列，余列不用。由于 $\sigma_i\le1$，
$$
 k\le2/\sigma_i,\qquad m\ge x/4,\quad
 \log m\asymp\log(e+x).
$$
上界最后一式用 $m\le iB_i=x\sqrt{\log(e+x)}$。每行每组独立选一个位置置 $c/k$，其他为零，每行一范数至多 $c$。给出其他所有标签，以删除本标签的合法表为共同参考。因前 $i$ 列的 $\sigma$ 均至少为 $\sigma_i$，条件互信息由 (6) 至多
$$
        Cc^2/(k^2\sigma_i^2)\le Cc^2\log(e+x).
$$
$m\ge4$ 且 $c$ 可固定得足够小，Fano 给每标签正常数错误率。每个误判经最近模板解码付出至少 $c^2/(2k^2)$ 的系数平方误差，故归一化风险 $\gtrsim1/k\gtrsim\min(1,B_i)$。取所有 $i$ 的最大值即可。

**稠密部分 $\min(V,1/q)$。** 以下采用连续先验，以备对数凹限制。置 $t_i=c\sigma_i\min(1,(qV)^{-1/2})$，则 $\sum_i t_i^2\le c^2/q$。每行独立均匀于盒 $\prod_i[-t_i,t_i]$，并分别条件于该行满足上面的载波上确界界限。条件后的行独立且均匀于凸集。条件前，$8W$ 个等距点上分别对实虚部用独立有界和尾界，再用 $V_{2W}$ 插值（核绝对平均至多三），单行失败概率至多 $32W e^{-c' c_*^2 q/c^2}\le1/16$。其中 $W=\lceil e^{12q}\rceil$，$c$ 足够小且不依赖 $U$。没有对 $J$ 行同时作并集。

检验一个格子时，先固定其他行（服从已截断的独立行分布），仅对目标行从原盒的均匀分布积分。给出该行其余格和目标格除以 $t_i$ 后的小数部分，两候选相距 $t_i$。未条件时两个候选都合法的底层参数占比至少 $1-2/16$，由单行失败率和两等概率候选即得。保留这些参数、舍去其余非负损失，再除以该行通过概率，得到条件先验下每格风险 $\gtrsim t_i^2$，因为 (6) 至多 $Cc^2$。整表累计给 $\gtrsim \sum_i t_i^2=c^2\min(V,1/q)$。即使 $J$ 非常大，条件化也只支付目标行一次。

取上述三项的最大值，控制 $\min\{1,V,A+B+q^{-1}\}$ 至多损失三倍，证明 (2)。

## 4. 分段和边界核对

当 $\rho_i=\rho$，写 $u=nr^2\rho/U$。则 $s=\min(K,\lfloor\sqrt u\rfloor)$，$A=s/u$。若 $s<K$，$B=u^{-1/2}\sqrt{\log(e+K/\sqrt u)}$。对 $u<1$ 则 $s=0$，$B>1$，$V>1$，两版等价式都直接给一。对 $1\le u\le Kq$ 有 $\log(e+K/\sqrt u)\asymp\log(2K)$，对 $u>Kq$ 有 $V=K/u\le1/q$。故 (2) 还原为
$$
        \min\left\{1,\ K/u,\ \sqrt{\log(2K)/u}+1/q\right\},
$$
即 v13 四段。若 $s=K$，所有重数联合直接估计就给 $V=A$，前缀连续先验达到同阶。若第一个有效噪声尺度单独突出，$i\sigma_i$ 很小的稀疏项已由 (7) 吸收，不会人为加上 $\sqrt{\log K}$。

这是一项条件于频带结构的结论。证明没有约束 $\rho_{i+1}/\rho_i$ 或重数分组数，也不需要至少半数频带的 $\rho_i$ 在最小值附近。选频条件和带外条件仍是实质假设。
