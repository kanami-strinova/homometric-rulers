# 用后验复制处理一组任意高负载的距离

**后续补充。** 第 5 节的正向式 (7) 是便于核对的特例。另见[通过额外协方差消除干扰的正向稿](fwd-info.md)以及[权重与局部重数补充](rev-info-weight.md)。第 6 节的困难只针对直接把复泄露项解释成实平移这一种做法。

2026 年 12 月 17 日，v15 后的 AI 研究草案。这里的方法不要求困难距离本身有任何设计界。正向要求能从额外样本中单独读取其余距离，逆向不要求这种分离。结论不能直接覆盖任意同差表。

## 1. 共同的有限先验引理

令 $x$ 取有限个实向量值，损失为 $\|a-x\|_\Lambda^2$，其中 $\Lambda$ 对称正定。令 $w_*=\|\Lambda\|$，$m\ge1$。先观察任意侧信息 $S$。两个试验分别再观察 $P$ 和 $Q$，给定 $(x,S)$ 可取它们独立。假定下列两条成立。

* 在 $P$ 端有实值统计量 $\widehat L(a,b;P,S)$，交换 $a,b$ 时反号。令 $L_x(a,b)=\|a-x\|_\Lambda^2-\|b-x\|_\Lambda^2$。存在 $c>0$，对固定的 $x,S,a,b$ 同时有
$$
 \mathbb E_{P|x,S}\exp\!\left\{
 \frac{cm}{w_*}
 \left(\widehat L(a,b)-L_x(a,b)-\frac1{16}\|a-b\|_\Lambda^2\right)\right\}\le1 .
 \tag{1}
$$
* 对相同侧信息取值 $s$，有
$$
 D_{\rm KL}(Q_{x,s}\|Q_{y,s})
 \le \frac{cm}{8w_*}\|x-y\|_\Lambda^2 .                     \tag{2}
$$

则对任意有界决策 $f(s,Q)$，
$$
 \boxed{\quad
 {\rm mmse}(x\mid S,P;\Lambda)
 \le 2\,\mathbb E\|x-f(S,Q)\|_\Lambda^2 .
 \quad}                                                       \tag{3}
$$
这里的 $\mathrm{mmse}$ 表示该有限先验下的最优平均平方损失。若 $\Lambda$ 为对角阵，$Q$ 对给定 $S$ 只依赖 $x_I$，且 $w_h=\Lambda_{hh}\ge w_*/\Gamma$ 在 $I$ 上成立，则 (2) 只需
$$
 D_{\rm KL}(Q_{x,s}\|Q_{y,s})\le\frac{cm}{8\Gamma}\|x_I-y_I\|^2 .
 \tag{4}
$$

**证明。** 给定 $S,P$，从后验独立复制 $x'$。再给定 $S,P,x,x'$，独立生成 $Q\sim Q_{x,S}$ 和 $Q'\sim Q_{x',S}$。令 $a=f(S,Q)$，$b=f(S,Q')$，对应风险分别为 $R_a,R_b$，记左端 Bayes 风险为 $B$。给定 $S,P$ 时 $a,b$ 同分布且独立，所以 $\mathbb E\widehat L=0$。同时 $b$ 与 $x$ 条件独立，故 $R_b\ge B$。

保持其余联合分布不动，只把 $Q'$ 改为从 $Q_{x,S}$ 抽取，得到参考分布。在参考分布下给定 $x,S$，$a,b$ 与 $P$ 独立，因而可用 (1)。真实分布相对参考分布的相对熵就是 $\mathbb E D_{\rm KL}(Q_{x',S}\|Q_{x,S})$。由熵不等式、(2) 和 $\mathbb E\|x-x'\|_\Lambda^2=2B$，
$$
 R_b-R_a
 \le \frac1{16}\mathbb E\|a-b\|_\Lambda^2+\frac14 B
 \le \frac18(R_a+R_b)+\frac14 R_b .
$$
因此 $B\le R_b\le 9R_a/5$。这也说明只要求 (2) 在相应后验复制下平均成立即可。此处使用的熵不等式可由对 $\exp(g)\,dP_0/\int\exp(g)\,dP_0$ 的相对熵非负直接得到。比较[早期后验差引理](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v11/posterior.md)，关键改变是**保留同一侧信息与两份候选决策，并对经验损失差换测度**。整个证明没有要求后验在给定额外信息后仍有统一的次高斯尾。

## 2. 两种经验损失差

第一种 $P=x+\sigma_0g/\sqrt m$，$g$ 为标准高斯，给定 $x$ 后与 $S$ 独立。直接以 $P$ 代替 $x$ 计算 $L_x$。其条件波动为零均值高斯，方差至多 $4\sigma_0^2w_*\|a-b\|_\Lambda^2/m$。故 (1) 可取 $c\le 1/(32\sigma_0^2)$。

第二种是 $m$ 个协方差为 $\Sigma_0+D(x)$ 的独立实中心高斯向量，给定 $x$ 后与 $S$ 独立。设 $D$ 是从坐标欧氏空间到对称矩阵 Frobenius 空间的线性等距，$\|D(x)\|\le1$，$\|\Sigma_0+D(x)\|\le3$。记未中心化样本二阶矩均值为 $\widehat\Sigma$。令
$$
  U=D\big(\Lambda(a-b)/w_*\big),\qquad
  U^\sharp=\operatorname{clip}_{[-128,128]}(U)
$$
按特征值截断。取
$$
 \widehat L=\|a\|_\Lambda^2-\|b\|_\Lambda^2
       -2w_*\operatorname{tr}U^\sharp(\widehat\Sigma-\Sigma_0) .
$$
这个截断是奇函数，交换两候选仍反号。记 $\|\cdot\|_1$ 为迹范数。因 $\|U\|_F^2\le\|a-b\|_\Lambda^2/w_*$，偏差绝对值至多
$$
 2w_*\|U-U^\sharp\|_1\|D(x)\|
 \le 2w_*\|U\|_F^2/128\le\|a-b\|_\Lambda^2/64 .
$$
令 $V=(\Sigma_0+D(x))^{1/2}U^\sharp(\Sigma_0+D(x))^{1/2}$，则 $\|V\|\le384$，$\|V\|_F\le3\|U\|_F$。对标准实高斯 $g$，当 $2|s|\|V\|\le1/2$ 时由对角化和 $-\log(1-t)-t\le t^2$ 得
$$
 \log\mathbb E\exp\{s(g^\top Vg-\operatorname{tr}V)\}\le2s^2\|V\|_F^2 .
$$
取 $s=-2c$ 并加总 $m$ 份样本，中心波动的对数矩母函数至多 $72c^2m\|a-b\|_\Lambda^2/w_*$。故 (1) 例如可取 $c=10^{-5}$。这里不用假设随意给滞后乘以 $w_h/w_*$ 后的 Toeplitz 矩阵算子范数仍然有界。

## 3. 同差模型和结论

沿用[余数分组稿](rev-eta.md)记号。$T_0$ 主对角为 1、相邻对角为 $a$，$|a|\le1/2$，$0<r\le1$。完整尺 $A,B$ 有同一距离重数 $m_h$。取 $x_h=\sqrt{(2-\mathbf1_{h=0})m_h}\,\delta_h$，其中 $\delta_h$ 为完整 Toeplitz 位移 $E(x)$ 的第 $h$ 条滞后。协方差观测子阵的位移为 $D_S(x)=\sum_h x_h V_h^S$，对应完整矩阵损失在坐标中恰为
$$
 \|x-\hat x\|_\Lambda^2,\qquad
 w_h=\Lambda_{hh}=\frac{d-h}{m_h},\qquad w_*=\max_h w_h .
$$
任意输出先正交投影到 Toeplitz 子空间即得这一损失。记 $\mathcal G_\sigma$ 为在相同参数集和损失下观察 $x+\sigma g/\sqrt n$ 的极小极大风险。令 $H=((1+r)/(1-2|a|+r))^{1/2}$。

把距离任意分成 $I$ 与 $E_0$ 两组，令 $\Gamma\ge1$，假定 $w_h\ge w_*/\Gamma$ 对 $h\in I$ 成立。**不给 $I$ 的个数、输出平方和或投影代价加限制。** 下面给出两条互补的充分条件。两端可选不同的 $I$。固定 $K,L,\Gamma$，且 $d\le K n^L$。

**逆向。** 沿用[余数分组稿](rev-eta.md)的 $C=(T_0+rI_d/2)_{BB}$、$W=C^{-1}$、模 $\lceil H\rceil$ 的正负合并组 $J$，令
$$
  B_h=H^{-3/2} W^{1/2} V_h^B W^{1/2}.
$$
若每组都满足
$$
 \left\|\sum_{h\in J\cap E_0} B_h^2\right\|\le K n,                 \tag{5}
$$
则对任意固定 $\sigma>0$，
$$
              \mathcal G_\sigma\lesssim_{K,L,\Gamma,\sigma}
                  H^3\mathcal M_B .                            \tag{6}
$$
例如 $m_h\ge p/(K n)$ 对 $h\in E_0$ 成立时，(5) 在增大固定常数后自动成立。这里 $p=|B|$。证明用余数分组稿式 (11) 前的 $WR'$ 行和推导，把高点集合取为全部点，将 $1/m_h$ 统一替换为 $K n/p$。不需要 $\max_{h\in I}m_h\le n/r^2$。

**正向。** 若有实正交投影 $P$，常数 $q>0$，使
$$
 P V_h^A=0\ (h\in I),\qquad
 \left\|P\sum_{h\in E_0} z_hV_h^A\right\|_F\ge q\|z\|_2,\qquad
 \left\|\sum_{h\in E_0}P(V_h^A)^2P\right\|\le c_{K,L,q}n ,       \tag{7}
$$
其中 $c_{K,L,q}>0$ 充分小，则存在固定 $\sigma=\sigma(K,L,q,\Gamma)$ 使
$$
                    \mathcal M_A\lesssim \mathcal G_\sigma .    \tag{8}
$$
投影可以是选择部分行。这时 (7) 要求 $I$ 的点对不触及所选行，$E_0$ 每个距离在所选行保留固定正比例的有向点对，所选行的最大费用不超过小常数乘 $n$ 即可。两端合用得到 $\mathcal M_A/\mathcal M_B\lesssim H^3$。即便 $d r^2/n^3$ 发散，这些条件仍有意义。这里没有证明所有完整同差尺总能找到这样的分割。

## 4. 逆向证明

在每个组 $J$ 内单独工作。令 $x\in P_J\mathcal X$ 是分组后的合法位移坐标，其他位置补零，$B(x)=\sum_{h\in J}x_h B_h$。由[余数分组稿](rev-eta.md)式 (2)、(5)、(7)，
$$
 \|B(x)\|\le C_0,\qquad \|B(z)\|_F\le C_1\|z\|_2
$$
对合法 $x$ 和任意 $z$ 分别成立。不主张把 $x$ 再限制到 $I$ 或 $E_0$ 以后第一式仍成立。这里 $B_I$ 和 $B_E$ 分别指该映射读取 $J\cap I$ 和 $J\cap E_0$ 的部分。

取任意有限先验。设 $P_0=x+\sigma_0g/\sqrt n$，$S=(Y_1,Y_2)$，其中 $Y_i=x_{J\cap E_0}+\sigma_0g_i/\sqrt n$，$\sigma_0=\sqrt3\,\sigma$，各噪声独立。因此 $(S,P_0)$ 的 Bayes 风险至少等于噪声 $\sigma$ 的整组平移 Bayes 风险。令
$$
 U=B_E(Y_1),\qquad \mathcal A=\{\|U-B_E(x)\|\le C_2\}.
$$
由 (5) 与[实高斯乘法矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md)，取充分大的固定 $C_2=C_2(K,L,\sigma)$，则 $\Pr(\mathcal A^c)\le(4dn)^{-3}$。确切地先按 $C_1$ 归一，取矩阶 $\lceil10\log(4dn)\rceil$，用 $(\log(4dn))^2=O_{K,L}(n)$ 即可。

取 $m=n$，对称矩阵按 Frobenius 距离投影到算子范数至多 $C_0+C_2$ 的球，记此投影为 $\Pi$。定义给定 $x,S$ 的 $Q$ 为 $n$ 列独立高斯，协方差为
$$
           I_p+2\alpha\,\Pi\big(B_I(x)+U\big).                  \tag{9}
$$
让 $\alpha>0$ 足够小，所有真值和所有侧信息下谱都在 $[1/2,3/2]$。由高斯相对熵和投影不增距，
$$
 D_{\rm KL}(Q_{x,S}\|Q_{y,S})
       \le C n\alpha^2 C_1^2 \|x_{J\cap I}-y_{J\cap I}\|^2 .
$$
例如用 $-\log\det$ 的 Hessian $\operatorname{tr}(M^{-1}U M^{-1}U)\le4\|U\|_F^2$ 即得。再减小固定的 $\alpha$，满足 (4)。所以只需在 $S,Q$ 上估计组目标。此处 $\Pi$ 不作用于真实模型，是为了使比较试验在坏预备值上也成立。

给定好预备值，(9) 内的投影不起作用。再给一组独立的 $n$ 列样本，协方差为 $I_p+2\alpha(B_E(x)-U)$。两组相加除以 $\sqrt2$ 正好给出 $I_p+\alpha B(x)$。第二组不用实际提供。由 (5) 和 [v14 对称设计矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md) 或[矩形矩界](fwd-rectangular.md)，有 $\|z\mapsto B_E(z)G\|\le C_3\sqrt n$ 的实标准高斯设计概率至少一半。固定 $Y_1$ 和第一组样本，第二组可用 $Y_2$ 按[单侧引理](one-sided.md)的仿射形式替换。把跨块的两端相加除以 $\sqrt2$ 即得所需对称协方差。所需真算子界为 $2\alpha C_2$。取 $\alpha$ 同时满足单侧引理、(4) 及余数分组稿的合法性约束。这一替换对每个给定的真值和好 $Y_1$ 成立，无需知道好事件是否发生。坏事件的输出作半径截断，损失至多常数乘该组目标半径平方。

令 $\theta=\alpha H^{-3/2}$。余数分组稿第 2 节给出 $T'=T_0+3rI_d/4+\theta\sum_J E(x_J)$ 的合法乘积子模型。给定其余组，在 $I_p+\alpha B(x)$ 样本上左乘 $C^{1/2}$、再加已知独立噪声，得到 $T'_{BB}$ 样本。取原规则的该组输出，减去已知中心后投影到半径 $2\theta r\sqrt d$ 的目标球，再除以 $\theta$，即可作为上文估计未缩放坐标的规则。由 (3)，本组平移 Bayes 风险至多常数乘 $\theta^{-2}$ 倍原规则在该组的风险，加 $Cdr^2(4dn)^{-3}$。按余数分组稿第 5 节取各组近最不利有限先验的乘积，积分掉其余参数后正交求和，得到
$$
 \mathcal G_\sigma\le C\theta^{-2}\mathcal M_B+Cdr^2/n .
$$
由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 吸收最后项，得到 (6)。空 $E_0$ 时只需 (9)，无需设计估计或预备值。空 $I$ 时 (9) 的实验不含未知参数。

## 5. 正向证明

先用至多 $\lfloor n/2\rfloor$ 份样本读取 $S=x_{E_0}+\tau g/\sqrt n$。此处的“读取”是任意有界规则的平方损失比较，允许固定其他独立数据，不主张存在真实平移样本的联合模拟。为核对这一点，令 $l=\lfloor n/4\rfloor$，取 $p\times l$ 标准复圆高斯 $G$，在全对称矩阵空间上取映射
$$
            \mathcal B_G X=P XG .
$$
由 (7) 和[矩形矩界](fwd-rectangular.md)，$\mathcal L_G:z\mapsto P(\sum_{h\in E_0}z_h V_h^A)G$ 的最小奇异值至少 $q\sqrt{l/2}$ 的概率至少一半。取幂阶固定且大于 $L$，再取 $c_{K,L,q}$ 小及 $n$ 充分大即可。好事件上 $R_G=\mathcal L_G^\dagger$ 范数至多 $\sqrt{2/l}/q$，并有
$$
              R_G\mathcal B_G D_A(x)=x_{E_0}
$$
对每个好设计都成立。右端是实向量且不含 $x_I$。按 [v14 全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md) 第 3 节，把多项式 $P_1$ 延拓成好设计条件平均 $\mathbb E_+P_1(R_G\mathcal B_G(M-\Sigma_0))$。逐张量槽左乘正交投影只会缩小其式 (9) 的右端，$\|\Sigma_0+D_A(x)\|\le3$，其余反演和极限同该稿。故对足够大的固定 $\tau$，这个侧信息可由 $2l$ 份样本替换，风险至多常数倍。多余样本不用。空 $E_0$ 时侧信息是常数。

余下至少 $m=\lfloor n/2\rfloor$ 份协方差样本作为 $P$。在有理想侧信息 $S$ 的试验上应用第 1 节引理。取 $Q=x_I+\sigma g'/\sqrt n$，使 $\sigma\ge\tau$ 且 $n/(2\sigma^2)\le cm/(8\Gamma)$。由第 2 节的截断统计量，(4) 成立。合并 $S,Q$ 后给 $S$ 补独立高斯噪声至 $\sigma$ 的水平，得到标准整表平移。因此对每个有限先验，$(P,S)$ 的 Bayes 风险至多 $2\mathcal G_\sigma$。先在该理想试验选择有界规则，再按上段的全锥反演替换侧信息。条件于 $P$ 时，侧信息和用于替换它的样本均与 $P$ 给定真值后独立。对有限先验还可直接把 $P$ 划分成有限个可测事件，以简单规则逼近，从而避免随 $P$ 选择的可测性问题。对所有有限先验取上确界，用[有限先验的极小极大过渡](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v11/posterior.md)第 4 节得到 (8)。以上只要求 $n$ 大于固定门槛。有界 $n$ 和 $d\le K n^L$ 时，平移模型在 $x=0$ 与小固定倍数 $rI_d$ 间作两点检验即有 $\mathcal G_\sigma\gtrsim_{K,L,\sigma}dr^2$，直接用中心估计即可。

## 6. 尚缺的环节

如果只知道 $E_0$ 的使用费用很小，直接在全体点上反演 $E_0$ 的列，右端一般会变成 $x_{E_0}+F_G x_I$。只要 $F_G$ 为实，且 $\|F_G\|$ 有固定上界，就可在第 5 节的 $Q$ 中再给 $F_G x_I$ 一份高噪声编码，用以扣去泄露，(4) 仍可由增大 $\sigma$ 保证。全锥核中的 $G$ 为复圆高斯，一般算得的 $F_G$ 是复矩阵，不能把这个量直接当真实高斯观测的均值。本文没有去掉 (7) 的第一项。第 4 节没有这个困难。
