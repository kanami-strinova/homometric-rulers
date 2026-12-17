# 完整对数例子的造尺与风险核对

2026 年 12 月 17 日。此页只负责核对一条频率不等式的后续推论。例外位置需取互异整数 $b_j\in[1,W]$，并假定存在绝对常数 $c>0$，使得所有实向量 $z$ 满足
$$
 \|z\|_\infty\le\|z\|_2/\sqrt q
 \quad\Longrightarrow\quad
 \left\|\sum_{j=1}^K z_j e^{i b_j v}\right\|_\infty
 \ge c\sqrt q\,\|z\|_2.                                     \tag{F}
$$
取 $K=n=\lceil q^{5/2}\rceil$、$W=\lceil\exp(12q)\rceil$、$r=1$、$a=0$，并令 $B=64W$，$d=12B^6=6Q$，$D=4Q$，$E=\{D+3+16b_j\}$。

## 一、造尺

[现有构造第二节](budget-gap.md) 证明计数 (C) 的部分逐字可用，仅需将并集界后的增长率替换为 $\log d=72q+O(1)$。它没有用到无短关系。互异性负责间隔至少十六，$16W<B$ 保证例外位于窗口内。$t=4K^{20}$ 是四的倍数，$Kt=o(d)$，$t/K^7=4K^{13}\gg \log d$，故同时成功的概率仍趋于一。所有非镜像与完整性检查不变。

## 二、上界

取任何一个实现和任意有限先验，沿用[重组引理第四节](recombination.md) 的后验半差 $X$。它满足 $\|T(X)\|_{\rm op}\le1$、$\Pr(|X_h|\ge t)\le 2\exp(-na_ht^2/72)$。计数 (C) 给出
$$
 \sum_{h\notin E}\omega_h\mathbb E X_h^2
 \lesssim (BK^2+d\log d)/n = O(d q^{-3/2}).
$$
同一指数向量测试与光滑窗口给出，若 $z_j=(1-e_j/d)X_{e_j}$，$e_j=D+3+16b_j$，且 $P(v)=\sum z_j e^{16i b_jv}$，则
$$
 \mathbb E\|P\|_\infty^2\lesssim1+B^2K^2/(dn)=O(1).
$$
此处减掉非例外项的期望代价只需窗口内的重数下界，$z$ 为实数，变量替换 $v\mapsto16v$ 保持圆上上确界。

逐个样本应用 (F)。若条件不成立，直接有 $\|z\|_2^2<q\|z\|_\infty^2$。两种情况统一给出
$$
 \|z\|_2^2\le c^{-2}q^{-1}\|P\|_\infty^2+q\|z\|_\infty^2.
$$
单坐标尾界和并集积分给 $\mathbb E\|z\|_\infty^2\lesssim\log(2K)/n$。故
$$
 \mathbb E\|z\|_2^2
 \lesssim q^{-1}+q\log(2K)/n
 =O(q^{-1}),
$$
因为 $\log q/\sqrt q\to0$。又 $1-e_j/d\ge1/4$，故例外滞后加权损失为 $O(d/q)$。取贝叶斯风险的上确界，得到每尺 $\mathcal M_S\lesssim d/q$。

## 三、下界与适用范围

$G$ 的预算在例外位置各放 $1/n$ 恰好填满，所以 $d/2\le G\le2d$。由 v7 单尺界，$\beta=1$ 且 $\log(1+d/n)\asymp q$，每个实现皆满足 $\mathcal M_S\gtrsim d/q$。因此 $\mathcal M_S\asymp d/q$，且 $G/\mathcal M_S\asymp\log d$。这个结论已直接说明两尺真实风险之比有绝对常数上界。它排除通过普遍提升 $G$ 的单尺下界消去对数，不能作为同差尺最优风险比的反例。
## 四、对完整频率证明的独立复核

复核 [完整对数稿](../full-log.md) 第一节后，未发现影响 (2) 的问题。该稿的网格最大实部形式比本页所需的 (F) 更强。主要核对点如下。

* 并集界是在所有有序前缀上取，先前权重仅依赖于已经揭示的频率。互异性在最后才以并集界另行要求。若先把抽样改成无放回，再直接套离散正交性就需额外论证。现稿没有这样做。
* $l=1,2$ 时每个 $lk\bmod W$ 的原像数至多二，故不要求 $W$ 为素数或奇数。四个实检查的失败概率之和至多 $8q^{14}e^{2q}/W$。对给定长度 $i$ 的前缀用 $s=\lfloor3i\log q/q\rfloor+1$，全部前缀出错概率至多 $(2q^{-18})^i$。这个计算包括 $\gamma i<1$ 的短前缀。
* $P_\lambda(x)\ge 1-1/8-1/256>0$。写 $t=\lambda x$，用 $e^{1/8}\le8/7$ 可得
$$
 e^t-P_\lambda(x)\ge(1/4-1/42)\lambda^2
 \ge e^t\lambda^2/8.
$$
所以 (4) 中的对数上界成立。关于 $w\log w$ 的两个检查控制 $\langle(w'-w)\log w\rangle$。而
$\lambda\langle wP_\lambda x\rangle\le|\lambda|\delta+2\lambda^2\langle w\rangle$，适用于两种符号。删除质量 $u$ 至少减少 $qu$ 的非归一化熵，终值下界 $-1/e$ 足够。
* 最终找到的行在整个过程中均未被删。分部求和控制失败项的平方和与绝对值和。$2\gamma\sqrt K/\sqrt q=O(\log q/q^{1/4})\to0$，故失败项不足以抵消成功项。先做所有网格前缀的统一并集界，再舍入依赖频率选取的向量，不要求将向量视为独立。
* 取 $v=2\pi k/(16W)$，$\operatorname{Re}P(v)$ 即该稿的行和。零向量单独处理即可，所有非零向量先归一化。

另有等价的截断核查，可将 $f=w\log w$ 改成 $f=w^2$，并相应调整失败概率。此时条件失败概率至多 $8q^{12}e^{4q}/W\le e^{-7q}$，同一前缀并集上界改为 $(2q^{-12})^i$。记 $M=\langle w^2\rangle$。由 $|P_\lambda-1|\le2|\lambda|$ 及两个二次权重检查，
$$
 \langle(w')^2\rangle
 =M+2\langle w^2(P_\lambda-1)\rangle+\langle w^2(P_\lambda-1)^2\rangle
 \le(1+4\lambda^2)M+4\delta .
$$
截断只会减小 $M$。归纳后任一步截断前的二阶矩至多
$(1+4K\delta)\exp(4\varepsilon^2q\|y\|_2^2)\le e^{q/8}$。因此每步删去的质量至多 $e^{-q}\langle(w')^2\rangle\le e^{-7q/8}$，总和趋于零。此复核路线独立于原稿的熵递推，给出相同频率结论。
## 五、可不用 v7 结论的直接下界

取每个例外坐标的扰动为 $\lambda\epsilon_e$，其中 $\epsilon_e$ 独立取公平符号，$\lambda=10^{-3}/\sqrt{Kq}$，中心为 $I$。对 $2d$ 阶循环嵌入应用 Hoeffding 不等式，算子范数超过 $1/4$ 的概率至多
$$
 4d\exp[-1/(128K\lambda^2)]=o(1)
$$
因为 $\log d=72q+O(1)$。把失败点映到中心。任一例外方向上，翻转边两端均成功的比例至少 $1-o(1)$。沿好边，两协方差特征值都在 $[3/4,5/4]$，而观测协方差的平方 Frobenius 距离为 $8\lambda^2$，只用到重数为一。因此 $n$ 次样本相对熵为 $O(n\lambda^2)=O(1/q)$，总变差趋于零。投影到对称 Toeplitz 空间后按符号判错，错误一次该坐标的平方损失至少 $\omega_e\lambda^2$。逐坐标在好边上配对求和给出 $\mathcal M_S\gtrsim d K\lambda^2\asymp d/q$。这一步不需要任何正式的单尺风险比较定理。
## 六、同一构造的参数范围

同一张重数表还能同时满足
$$
 \mathcal M_S\asymp dr^2/q,\qquad G\asymp dr^2
 \qquad(q^2\log(2q)\le nr^2\le K,\ 0<r\le1,\ |a|\le1/2).
$$
上界把 $X$ 换成 $X/r$，尾界中的样本数换成 $nr^2$ 即可，因为 $q\log(2K)/(nr^2)\lesssim1/q$。$G$ 在例外位置放 $r^2/K$ 即可填满。下界利用 [四段稿第 3 节的因子论证](../four-regimes.tex)，本同差类有一个成员为 $R\oplus\{0,1,3\}$，故每把实现的最长连续段都至多三，中心在观测尺上的最小特征值至少 $1-1/\sqrt2$。取上一节的符号扰动再乘 $r$，把中心改成 $T_0+rI/2$。好点的全协方差至少为 $T_0+rI/4$，距 $T_0$ 不超过 $3r/4$，且观测协方差有绝对下谱界。好边的相对熵为 $O(nr^2\lambda^2)=O(1/q)$。因此上述下界对原模型全范围的 $a$ 一致。若只需 $|a|\le1/4$，则中心本身已有下谱界，无须因子引理。
