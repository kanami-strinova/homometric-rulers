# 在指定稀疏预算上实现完整对数损失与四段风险

2026 年 12 月 17 日，v12 发布后的工作稿。Codex 推导，尚未经人类独立审稿或形式化验证。用到 [v11 频率引理](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v11/all-coefficients.md)。

## 1. 结论和问题边界

$T(t)_{ij}=t_{|i-j|}$ 为实对称 Toeplitz 矩阵，$0\le i,j<d$。中心 $T_0$ 对角为一、相邻对角为 $a$，其余为零。参数为 $T(t)\succ0$ 且 $\|T(t)-T_0\|_{\rm op}\le r$。在标记集 $S$ 观测 $n$ 个独立的零均值实高斯向量，协方差为 $T(t)_{SS}$。记 $\mathcal M_S$ 为允许任意估计量的全矩阵平方 Frobenius 极小极大风险。记
$$
 m_h=|\{v\in S:v+h\in S\}|,\qquad
 \omega_h=(2-\mathbf1_{h=0})(d-h),\qquad
 G=\max_{0\le z_h\le1/(nm_h),\,\sum z_h\le r^2}\sum_h\omega_h z_h .
$$

**定理。** 对所有充分大的整数 $j$，置
$$
 d=j^8,\quad Q=j^4,\quad q=\lfloor(\log j)/20\rfloor,\quad
 K=\lceil q^{5/2}\rceil,\quad L=\log(2K),\quad U=\lfloor j^5/K\rfloor .
$$
存在一张所有 $m_h>0$ 的重数表，至少有两把非镜像的尺实现它，且 $c j^6\le |S|\le j^6$，故 $|S|^2\le Qd$。每个实现、每个 $n\ge1,0<r\le1,|a|\le1/2$ 同时满足，令 $u=nr^2/U$，
$$
 \frac{\mathcal M_S}{dr^2}\asymp
 \min\{1,\sqrt{L/u}+1/q,K/u\}
 \asymp
 \begin{cases}
 1 &u\le L,\\
 \sqrt{L/u}& L\le u\le q^2 L,\\
 1/q&q^2 L\le u\le Kq,\\
 K/u& u\ge Kq .
 \end{cases}                                                     \tag{1}
$$
常数绝对。特别取 $n=j^5,r=1,a=0$，有 $u=(1+o(1))K$，此时
$$
 \mathcal M_S\asymp d/\log j,\quad G\asymp d,\quad
 G/\mathcal M_S\asymp\log j,\quad
 \sup_{A,B\ {\rm realizing\ this\ table}}\mathcal M_A/\mathcal M_B\asymp1.
$$
所以在该检验点，单尺预算的对数障碍在稀疏类中确实存在。本定理只给出一族表，不决定预算内对所有表取最大值的结果。

## 2. 构造宽频带的完整尺

### 2.1 粗网格

取 $W=\lceil e^{12q}\rceil$，选 v11 引理中的互异 $b_i\in[1,W]$。置
$$
 H=\lfloor d/(4U)\rfloor-1,\quad D=\lfloor2H/3\rfloor,\quad
 e_i=D+16K^2 b_i,\quad x=\lfloor H/4\rfloor,\quad
 \mathcal F=\bigcup_{i=1}^K\{e_i,e_i+1\}.
$$
有 $H\asymp j^3 K,\ K^2 W=o(H)$。粗点为 $0,\ldots,H-1$。按差在 $\mathcal F$ 内连边，度数至多 $4K$。令 $t=K^{20}$。强制保留首尾各 $t$ 点及特殊点 $x$、$x+f$（$f\in\mathcal F$）。强制点内部的禁边恰为 $(x,x+f)$。这由上述四段位置分别在 $0,1,1/4,11/12$ 附近直接得到，距离均以 $H$ 归一化。另禁用下列尾块可能碰到的点
$$
 \{H-1-v:\ e_i-3\le v\le e_i+2\text{ for some }i\}.
$$
其归一化位置趋于 $1/3$，不碰强制点。

从强制点及其邻域、禁用点之外独立以概率 $1/(20K)$ 标记。保留强制点和无标记邻点的已标记点。再加入 $[0.45H,0.55H]$ 的全部粗点，这些点没有禁边。记结果为 $C$，称除 $x$ 与 $x+f$ 外的所选点为普通点。可保证所有非禁差 $0\le v<H$ 的普通点对数满足
$$
 M_v\gtrsim (H-v)/K^2 .                                          \tag{2}
$$
事实上当 $H-v\le t$ 时，首尾强制点已给出全部代表。当 $t<H-v<H/20$ 时两端均在首尾二十分之一区间。那里除强制点本身外没有强制点邻域或禁用点，强制点可直接作为候选端点。当 $H-v\ge H/20$ 时删去一切特殊点、禁用点和强制点及其邻域，至多损失 $O(K(t+K))=o(H)$ 对。两种情形均有 $N\gtrsim H-v$ 个候选对，每对成功概率至少 $(20K)^{-2}(1-1/(20K))^{8K}\gtrsim K^{-2}$，含自配对也成立。计数依赖 $O(NK)$ 个独立位，每位影响 $O(K)$ 对。有界差分给出失败概率 $\le\exp(-cN/K^7)$。因 $\log H=o(t/K^7)$，并集失败概率趋零。固定成功的 $C$。

### 2.2 低位和尾端

取完整低位尺 $R\subset[0,U-1]$，两端都在其中，满足
$$
 c_0 U/j^2\le |R|\le U/(10j^2),\qquad
 \sum_{w=0}^{U-1}1/m_w(R)\lesssim j^4\log d.                       \tag{3}
$$
先放一个 $O(\sqrt U)$ 点的完全尺，例如置 $s=\lceil\sqrt U\rceil$，取 $0,\dots,s-1$、区间内所有 $s$ 的倍数和 $U-1$。每个距离用右侧最近倍数或右端点减去不足 $s$ 的余量即可。再并上每点以概率 $1/(40j^2)$ 选中的独立样本。因 $\sqrt U=o(U/j^2)$，点数集中给出所需区间。每个正差 $w$ 的全部 $U-w$ 对为路径并，可选至少一半互不相交的对。当 $U-w\ge Cj^4\log d$，二项下尾界同时给出 $m_w\gtrsim (U-w)/j^4$。其余差只用完整性，合计得到 (3)。

粗点 $l\in C$ 平移到 $4Ul$，通常附加低位集合 $4R$。作以下替换。

* $x$ 和各 $x+e_i+1$ 仅保留低位零。
* $0$ 和各 $x+e_i$ 使用满格 $0,4,\ldots,4U-4$。
* $H-1$ 从 $4U(H-1)$ 起每隔四点放一个，直到不超过 $d-4$，再把最后一点改到 $d-4$。

记总集合为 $P$。尾块跨度在 $[8U-4,12U-4)$ 内，前 $U$ 个格点全在，最后间隔在 $[4,7]$ 内。$P$ 最小间隔至少四。两把尺取
$$
 A=P\oplus V,\quad B=P\oplus(3-V),\qquad V=\{0,1,3\}.
$$
直和唯一，端点是 $0,d-1$。差多重集由卷积相同。中间区强制的普通粗点给出 $|A|\gtrsim H U/j^2\gtrsim j^6$，上界 $3H U/(10j^2)+O(KU)< j^6$。

### 2.3 重数和所有实现的连续段

记 $E_i=[4Ue_i,4U(e_i+1)]\cap\mathbb Z$，$E=\bigcup_i E_i$。则
$$
 2\le m_h\le3\quad(h\in E),\qquad
 S_0:=\sum_{h\notin E}1/m_h\lesssim K^2 j^4(\log d)^2+\log d
       =o(U/\log d).                                           \tag{4}
$$
对例外带，考虑 $P$ 中可能贡献的差，须距该带至多三。普通长度的块只可能用粗差 $e_i,e_i+1$，因为低位差绝对值至多 $4U-4$。尾块已由禁用点排除。两个强制对合计恰给出带内每个四的倍数一次。$V$ 的差零出现三次，差 $\pm1,\pm2,\pm3$ 各一次。于是四的倍数重数三，其间每点重数二。两尺不相同，因为只有 $A$ 含一。它们也非镜像，因为差 $4Ue_i$ 在两尺的所有左端点都位于 $4Ux+[0,3]$，除以 $d$ 后趋于 $1/4$，反射后则趋于 $1/12$。

对非例外 $h<4HU$，取 $y=\lfloor h/4\rfloor=vU+w$，$0\le w<U$。若 $v\notin\mathcal F$，用普通对和低位正差，$m_h\ge M_v m_w(R)$。若 $v=e_i+1$，改用 $v+1$ 及负差 $w-U$（$w>0$）。$w=0$ 且 $h>4y$ 时改取 $y+1$，用 $v+1$ 和 $1-U$。这一步只多算一次首个负差。$v=e_i$ 时 $h$ 必为例外。故这部分倒数和至多 $C(\sum_{v\notin\mathcal F}1/M_v)(\sum_w1/m_w(R))$。

对 $h\ge4HU$，使用首块及尾块。暂删尾块最后一点，余下最后一点记为 $b$，则 $4\le d-4-b\le7$。对 $4HU\le h\le b+3$，取 $4\lfloor h/4\rfloor$，可用首块中至少 $\min(U,1+\lfloor(b-4\lfloor h/4\rfloor)/4\rfloor)$ 个左端点。最后一点与首块零点再补 $[d-7,d-1]$。两区间相接，倒数和为 $O(\log U)$。这也证明了完整性。

最后复述 v11 的因子论证。取 $0<b_0<1$ 满足 $b_0+b_0^3=1$。每个实现的生成多项式与其倒数变量乘积在 $-b_0$ 为零。反射后可设多项式本身在 $-b_0$ 为零。因 $b_0<1/\sqrt2$ 且 $b_0^5/(1-b_0^2)<b_0^3$，含常数一的此类零一多项式必含一次项及三次项。减去 $1+z+z^3$，若非零则除掉最低幂再迭代。各副本不交，平移量至少相隔四。连续段最长为三，因此所有实现的中心观测矩阵最小特征值至少为 $1-1/\sqrt2$。

## 3. 风险分析

详证见随附 [频带风险证明](review-lift-risk.md)。为便于独立查阅，这里给出一条略简的完整路线。该证明的载波间距记为 $H'=64UK^2$，与本稿粗点数 $H$ 不同。公共平移 $C_0=4UD$，$p_i=C_0+H'b_i$。由构造，所有频带都在 $[7d/12,3d/4]$ 内。

### 3.1 上界

以任意有限先验下两个条件独立后验副本的半差为 $X$。则 $\|T(X)\|_{\rm op}\le r$，贝叶斯风险为 $2\mathbb E\sum_h\omega_h X_h^2$，且对实向量 $c\ne0$，
$$
 \Pr\{|c^\top X|\ge s\}\le2\exp[-ns^2/(72\sum c_h^2/m_h)] . \tag{5}
$$
为说明此处不须独立的滞后误差，令 $w_h=(2-\mathbf1_{h=0})m_h$，以 $\tilde t$ 为样本各滞后的乘积平均。任意固定 $\|T(v)\|_{\rm op}\le r$，条件于参数，$n\langle v,\tilde t-t\rangle_w$ 为 $n$ 个独立中心化高斯二次型之和，白化系数矩阵算子范数至多三，Frobenius 范数至多 $3\|v\|_w$。由 $\chi^2$ 的矩母函数和两副本的柯西不等式，$\log\mathbb E\exp(sn\langle v,X\rangle_w)\le18ns^2\|v\|_w^2$（$|s|\le1/12$）。对正概率事件 $B$ 取固定 $v=\mathbb E[X\mid B]$、$s=1/36$，Jensen 给出 $n\|v\|_w^2\le72\log(1/\Pr(B))$。取 $B$ 为单侧尾事件得 (5)。

中心估计的风险至多 $dr^2$，逐坐标用 (5) 给 $O(d(KU+S_0)/n)$。故以下只需 $u\ge L$。用单位指数向量测试 $T(X)$ 得
$f(\theta)=X_0+2\sum_{h>0}(1-h/d)X_h\cos(h\theta)$，其上确界至多 $r$。记 $F_b$ 为归一化 Fejér 核，$V_b=2F_{2b}-F_b$。移频到 $\lfloor 2d/3\rfloor$ 为零，以 $V_{\lfloor d/8\rfloor}$ 卷积，再将原频率 $h$ 移到 $h-C_0$。所得多项式上确界至多 $3r$，只保留正频率的来源，在 $E$ 上乘子为一。因此
$$
 \left\|\sum_i e^{iH'b_i\theta}P_i(\theta)\right\|_\infty\le3r+\|N\|_\infty=:M,\quad
 P_i(\theta)=\sum_{s=0}^{4U}(1-(p_i+s)/d)X_{p_i+s}e^{is\theta}.
$$
$N$ 只由非例外项构成，系数乘子不超过一。由 (5) 在 $8d$ 点网格取并集并积分，再用 $V_{2d}$ 精确插值，$\mathbb E\|N\|_\infty^2\lesssim S_0\log d/n=o(r^2)$。这里 $N$ 的频率模小于 $d$，核的频率模小于 $4d$，没有混叠，核在任一平移网格上的平均绝对值至多三。

对固定 $\theta$ 置 $z_i=e^{iH'b_i\theta}P_i(\theta)$。在 $\theta+(x+2\pi l)/H'$（$0\le l<H'$）处将上述例外多项式乘 $V_{4U}((x+2\pi l)/H')$ 后平均。因 $H'>12U$，低频 $s$ 只能与核频率 $-s$ 相消，得到
$$
 \left|\sum_i z_i e^{ib_i x}\right|\le 3M .
$$
对 $\pm x$ 取平均即为余弦形式。v11 引理说，对任意实向量 $v$，若 $I$ 为最大的 $q$ 个绝对值所在位置，
$\|v_I\|_1+\sqrt q\|v_{I^c}\|_2\lesssim\max_{0\le k<W}\sum_i v_i\cos(2\pi k b_i/W)$。
分别对实部和虚部使用，得到
$$
 \sum_i|P_i(\theta)|^2\lesssim M\max_i|P_i(\theta)|+M^2/q .
$$
在每个固定角度按 (5) 有 $\mathbb E\max_i|P_i(\theta)|^2\lesssim U L/n$。故取期望再用 Parseval，注意 $1-h/d\ge1/4$ 在 $E$ 上成立，得 $\mathbb E\sum_{h\in E}X_h^2\lesssim r\sqrt{UL/n}+r^2/q$。非例外坐标贡献至多 $C d S_0/n$，可吸收。对有限先验取上确界即得上界，有限先验到极小极大的过渡见 [v11 第四节](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v11/posterior.md)。随附证明另给出直接的可测估计量。

### 3.2 稀疏下界

当 $u\le q^2L$，取 $k=\lceil\sqrt{u/L}\rceil$，分 $k$ 组各含 $\lfloor K/k\rfloor$ 个不同频带。令 $h_i=p_i+2U$，$1\le l\le\lfloor(U-1)/2\rfloor$，定义
$$
 B_l(\theta)=[F_U(\theta-2\pi l/U)+F_U(\theta+2\pi l/U)]/(2U).
$$
它们非负且和至多 $1/2$。每行 $l$ 每组独立等概率选一带，选择矩阵记为 $\gamma_{li}\in\{0,1\}$。取 $\lambda=cr/k$，以
$$
 2\lambda\sum_l B_l(\theta)\sum_i\gamma_{li}\cos(h_i\theta)
$$
的非负频率 Fourier 系数为扰动向量，加入 $T_*=T_0+rI/2$。扰动算子范数不超过多项式上确界 $\le cr$，取 $c\le1/4$。所有参数及删去一个选择后的参考均可行，观测协方差特征值下界 $b_*=1-1/\sqrt2$。

在 $h_i+s$（$|s|<U$）处的系数是
$\lambda(1-|s|/U)\sum_l\gamma_{li}\cos(2\pi l s/U)/U$。
取中央连续 $U$ 个整数 $s$，括号权重至少 $1/2$，各余弦列正交且平方和 $U/2$。任意两张表的完整矩阵平方距离至少 $d\lambda^2\|\gamma-\gamma'\|_F^2/(16U)$。另一方面，删掉一个选择的观测协方差平方距离至多 $12\lambda^2/U$，因为重数至多三。高斯相对熵以该距离乘 $n/(4b_*^2)$ 为上界，由 $-\log\det$ 的二阶展开即得。公开其余所有选择后，每个标签的互信息至多 $C n\lambda^2/U\le Cc^2L$。由于 $\log\lfloor K/k\rfloor\gtrsim L$，小常数 $c$ 使 Fano 错误率至少一半。对任意矩阵输出先按全局最近模板解码，损失至少为模板间平方距离的四分之一，再对 $\asymp Uk$ 个标签的错误率求和，得下界 $c' d k\lambda^2\asymp dr^2/k$。该步没有把不同窗口当成独立的坐标。

### 3.3 密集下界和预算

在 $E$ 的 $N=(4U+1)K$ 个滞后各放独立公平符号乘 $\lambda=c\min(r/\sqrt{Nq},1/\sqrt n)$，仍以 $T_*$ 为基点。$2d$ 阶循环嵌入和 Hoeffding 不等式给出算子范数超过 $r/4$ 的概率至多 $4d\exp[-q/(128c^2)]\le1/16$，因为 $\log d\asymp q$。坏符号改为基点。每一方向至少 $7/8$ 的边两端都好，观测协方差平方距离至多 $24\lambda^2$，相对熵至多 $Cn\lambda^2$。取 $c$ 足够小令总变差至多一半，沿好边两端平均判错至少四分之一。将输出正交投影到对称 Toeplitz 空间后按坐标检验，得下界 $\gtrsim dN\lambda^2$。这与稀疏下界合成 (1)。

若 $u\le K$，在 $E$ 上均分 $r^2$ 即合乎预算，$G\asymp dr^2$。指定点即使因取整有 $u>K$，仍有 $3n\le N$，同一分配可行。由 [v12 的多路径不等式](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v12/degree-log.md)，指定点的原始样本总次数不超过 $D_0$ 的多项式规则满足
$$
 R_{D_0}/\mathcal M_S\gtrsim\max\{1,(\log j)/(1+D_0)\}.
$$
事实上取 $m=\max(1,\lfloor D_0/2\rfloor)$，只需考虑 $m\le q$。在 $E$ 中均分 $1/m$ 即可同时满足单点上限 $1/m^2$ 与 $1/(nm_h)$。该推论仅约束多项式规则。
