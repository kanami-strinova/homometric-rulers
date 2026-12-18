# 各带重数不同的混合先验风险

本页沿用[多重数主稿](multiscale-sidon.md)所有假设和记号，另要求每带逐点有 $m_h\ge c_1\rho_i$，或满足第 4 节的例外集条件。先证明高斯平移实验的精确熵律。两种实验共用下界。真实协方差观测的额外结论见[真实多重数稿](real-multiscale.md)，其上界另需载波跨度条件。

## 1. 公式

令 $\mathcal B(h)$ 为先验标签熵至多 $h$、各分量对数凹时，平移实验的最坏贝叶斯风险。标签对估计器不可见。令
$$
 A_0=A+\mathbf1_{\{s=0\}},\qquad B(h)=\max_{i>s}\min\left\{B_i,\frac{h\sigma_i^2}{U}\right\}.
$$
则
$$
 \boxed{\quad
 \frac{\mathcal B(h)}{dr^2}\asymp
 \min\left\{1,V,A_0+B(h)+1/q\right\}. \quad}                         \tag{1}
$$
空最大取零。标签可放宽为一般标准 Borel 变量且 $I(X;W_{\rm lab})\le h$，进一步允许 [v16 相对熵近似](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)的总成本至多 $h$。若限制至多 $N$ 个对数凹分量则置 $h=\log N$。所有版本均要求给定真值后观测与标签条件独立。$h=0$ 时损失仅为 $\min(1,V,A_0+1/q)$ 的量级。

## 2. 低费用尾部和高费用前缀

$s=0$ 时直接使用首列的连续均匀小幅度编码。$s=K$ 时前缀连续先验及总方差控制已足够。以下假定 $1\le s<K$。对任一先验，取 $Z$ 与主稿相同。无条件控制前 $s$ 条和带外只需 $O(A)$。置 $B_*=B(h)$。取最大 $\ell>s$ 使 $h\sigma_\ell^2/U>B_*$，没有则取 $\ell=s$。对 $s<i\le\ell$ 必有 $B_i\le B_*$，而对 $i>\ell$ 有 $h\sigma_i^2/U\le B_*$。对前一组直接用主稿式 (5) 的超额积分，以 $B_*$ 代 $B$ 并只对该组求和，得 $O(B_*+1/q)$。若 $B_*=0$ 则该组为空。

给定标签时，在信噪比 $t\in[n/2,n]$ 的平移观测 $Y_t=\sqrt t X+g$ 中，$X_h=\sqrt{c_h}z_h$。对数凹先验的后验协方差上界为 $I/t$。对尾部 $i>\ell$ 的每个带内实部或虚部 $v_i$，给定数据及标签的条件绝对一阶矩满足
$$
 a_i=\mathbb E_{y,w}|v_i|\lesssim\sigma_{\ell+1}\le2A,\qquad
 \mathbb E_{y,w} v_i^2\lesssim a_i^2 .
$$
第一式用 (7)，第二式用对称对数凹一维分布的尾积分，见[复核第 2 节](audit-mixture.md)。与该节相同，$A_q(a)\le2\mathbb E_{y,w} A_q(v)$。故
$$
 \mathbb E_{y,w}\sum_{i>\ell}v_i^2
 \lesssim A\mathbb E_{y,w} M+q^{-1}\mathbb E_{y,w} M^2 .
$$
主稿 (4) 对上述全部 $t$ 仍一致成立。积分并用 Parseval，已知标签的归一化尾部风险为 $O(A+1/q)$。

标签未知时，不宜用整张表的最大权重。先在第 $i$ 带内只保留满足 $m_h\ge c\rho_i$ 的坐标这一做法也不总可行，因为主稿 (1) 只限制倒数和。为使下述结论成立，本页**额外假设**
$$
                  \min_{h\in E_i}m_h\ \ge c_1\rho_i                 \tag{2}
$$
对每个带成立，$c_1>0$ 固定。以下可用第 4 节的简化来取代 (2)。在 (2) 下，尾部最大权重 $\le d/(c_1\rho_{\ell+1})$，故 [I-MMSE 区间积分](audit-mixture.md)第 3 节给归一化额外代价 $O(h/(nr^2\rho_{\ell+1}))=O(B_*)$。KL 近似成本也一样，从[复核第 4 节](audit-mixture.md)后验耦合得到的 Parseval 误差只需使用相同的最小重数界。尾部若为空则无此项。合并无条件前缀、带外、中心及总方差界，得到上界。

## 3. 下界只需主稿的假设

主稿的前缀项和稠密部分均由对数凹先验取得。$s=0$ 的首列改为均匀于 $[-c,c]$，按同样的小数部分检验即得。只需处理 $1\le s<i$ 且 $x=i\sigma_i\ge16$。令 $k=\lceil1/B_i\rceil,\ m=\lfloor i/k\rfloor$。把主稿的每组字母表缩到
$$
        M=\min\{m,\ \max(4,\lceil\exp(1/(k^2\sigma_i^2))\rceil)\}.
$$
由 $k\le2/\sigma_i$ 及 $1/(k^2\sigma_i^2)\le\log(e+x)\lesssim\log m$，
$\log M\asymp1/(k^2\sigma_i^2)$。这个缩小对 $B_i\gg1$ 的情况很重要。每一行的总熵费 $b=k\log M\asymp1/(k\sigma_i^2)$，启用 $m'=\min(J,\lfloor h/b\rfloor)$ 个窗口行。全部标签总成本不超过 $h$，实际先验是 $M^{km'}\le e^h$ 点的等权混合。由主稿的 Fano 论证，若 $h\ge b$，得到归一化风险
$$
   \gtrsim \frac{m'}{Uk}
   \gtrsim \min\left(\frac1k,\frac{h\sigma_i^2}{U}\right)
   \asymp\min\left(1,B_i,\frac{h\sigma_i^2}{U}\right).
$$
若 $h<b$，目标额外项至多常数乘 $1/(kU)\le B_i/U\lesssim A$。最后一步因为 $\sigma_i\le2A$，且 $U\gtrsim\log d$，由 $S_0\ge1$ 和主稿 (1) 中 $\rho_1\gtrsim1$ 得出。故取每个 $i$ 的最大值给下界。这里全组均匀先验并非必需。

## 4. 适用范围

对带端低重数的情况，如果能选每带的坏坐标集 $R_i\subset E_i$，使剩余坐标满足 (2)，且 $\sum_i\sum_{h\in R_i}1/m_h\lesssim U/\rho_1$，则 (1) 仍成立。当 $s=0$ 时直接用中心规则。$s\ge1$ 时那些坐标单独逐滞后估计，归一化误差 $\lesssim\sigma_1^2\le A$。对尾部其余坐标的后验积分只保留好坐标，已知标签上界仍先按整带证明。若需要 KL 近似，可在各带变换前先删除坏坐标。此时还要求 $\log d\sum_i\sum_{h\in R_i}1/m_h\lesssim U/\rho_1$，这样主稿 (4) 的 $M$ 仍可由无条件带外加坏点控制，只有好坐标收取运输费用。
