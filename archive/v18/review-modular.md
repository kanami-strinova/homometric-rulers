# 循环重排与活动分块的独立复核

2026 年 12 月 18 日。按提议中的参数从两端独立复算。结论成立。需要明确粗球只在 $K$ 个离散角上约束，物理回读只反演困难集，小窗的 $Q_k$ 只需在活动行定义。最后给出一项允许谱退化的条件性推广。

## 1. 约定

设 $M=KU\ge2d-1$，$K$ 奇，$U\ge128$，$\gcd(g,M)=1$。$k$ 遍历 $-(K-1)/2,\ldots,(K-1)/2$。$h(k,s)$ 为 $g(kU+s)$ 模 $M$ 的有符号代表。若 $M$ 偶，半周期点必在物理范围外，权重为零。$a_h=(1-|h|/d)_+$，$y_l=a_h\delta_{|h|}$，$h\equiv gl$，越界直接取零。设 $b=\lceil5U/8\rceil$，$u=\lfloor U/8\rfloor$，$w_L(s)=(1-|s|/L)_+$。真实非负距离分为 $D,E$，$D\subset[0,0.9d]$。可取
$$
 B_k=\sum_{|s|<b,\ |h(k,s)|\in D}
 \frac{w_b(s)^2 a_{h(k,s)}^2}{m_{|h(k,s)|}},\qquad
 Q_k=U^{-1}\sum_{|s|<u}m_{|h(k,s)|}.
$$
在 $D$ 上 $a_h\ge1/10$，故 $B_k$ 省去 $a_h^2$ 等价。$I=\{0\le k\le(K-1)/2:B_k>0\}$。仅对 $k\in I$ 要求小窗全在 $|h|\le0.9d$ 并定义 $Q_k$。用带共轭对称的有向系数 $c_{-k}=\bar c_k$，定义
$$
 f_c(t)=\sum_k c_k e^{2\pi i kt/K},\quad t\in\mathbb Z_K,\qquad
 \|c\|_*=\max_t |f_c(t)|.
$$
两支分别取 $c_k=v_k$ 或 $c_k=\mathrm i v_k$ 于非负 $k$，虚支 $v_0=0$。支撑在 $\pm I$，半径 $r$。每个非负独立坐标的噪声方差 $U/(nQ_k)$，损失 $d\sum_{k\ge0}|\hat v_k-v_k|^2$，两支极小极大风险和记 $G$。假定 active-grid 式 (1) 的两行条件，$n\ge2$，$1-2|a|+r\ge c_*>0$。则有
$$
 L_0+G\lesssim_{C,c_*}\mathcal M_S
 \lesssim_C G+F_E/n+dr^2/n .
$$

## 2. 上界的精确恒等式

记 $R_m=\sum_{l\bmod M}y_l e^{2\pi i ml/M}$。因 $g$ 可逆且 $M\ge2d-1$，有
$$
 R_m=\sum_{|h|<d}a_h\delta_{|h|}e^{2\pi i mg^{-1}h/M}.
$$
右端是用物理矩阵单位指数向量做的 Rayleigh 商，故 $|R_m|\le r$。令 $F_b(x)=\sum_s w_b(s)e^{isx}$，$x_{tj}=2\pi(t+jK)/M$。对 $z_k=\sum_{|s|<b} w_b(s)y_{kU+s}e^{is\theta}$，
$$
 \boxed{\quad f_z(t)=\frac1U\sum_{j=0}^{U-1}R_{t+jK}F_b(\theta-x_{tj}).\quad}
$$
展开平均只留下 $l-s\equiv0\pmod U$，再写 $l=kU+s\bmod M$ 即得。因 $b<U$，权重非负且平均质量为一，故 $\|z\|_*\le r$，常数恰为一。$z_{-k}=\bar z_k$，两支符号为 $f_z(t)$ 与 $f_z(-t)$ 的半和、半差。离散 Parseval 给 $\sum_k|z_k|^2\le r^2$。

每个有向物理差对应唯一 $l\bmod M$。$s\equiv l\bmod U$ 在 $|s|<b$ 内至多取两次，每次唯一决定 $k\bmod K$。折叠正负后每个非负距离在全表 $(k,s)$ 中最多四次，$K=1$ 也成立。按行 Cauchy 后使用总重复度，即得归一化读数范数 $\lesssim_C1$。容易集的误差逐符号角由二次型尾界控制，只需对 $K$ 点取并集。其方差参数可把 $Z_E$ 弱化为 $\sum_{h\in E}a_h^2/m_h$。加权均方误差用 $d a_h^2\le d-|h|$，得到 $O(F_E/n)$。

固定 $\theta$，把 $z$ 拆为困难贡献 $p$ 和容易贡献 $e$。用第一批 $\widehat e$，在支撑 $\pm I$ 的共轭对称子空间取使 $\|p_0+\widehat e\|_*$ 距下确界小于 $r$ 的可测近似极小点。可取有理稠密序列首个符合者。好事件上 $\|p-p_0\|_*=O_C(r)$。在 $H=\{k\in I:r^2Q_k>CU\}$ 上第一批先导的误差消去 $p_0$，其余归一化残差平方和由 Parseval 界为 $O_C(1)$。按 active-grid 第 3 节移心、缩放至收缩后使用小投影引理，取 $\sigma\ge\max(64,16R')$。加回 $p_0+\widehat e$ 后投影到完整循环球，失败损失至多 $4dr^2$。逐角风险为 $O_C(G+F_E/n+dr^2/n)$。

每个 $h\in D$ 取 $l=g^{-1}h\bmod M$，选 $s\equiv l\bmod U$、$|s|\le U/2$，平局固定，$k=(l-s)/U\bmod K$。$2U$ 角反演无混叠，除数 $a_hw_b(s)\ge1/50$。有符号行都可由共轭补齐，平方和最多多一倍。各距离选中不同 $(k,s)$，Parseval 只按角度平均。$E$ 由第一批直接估计。整个循环轴没有未读尾段，故无 $Ur^2$ 项。

## 3. 下界的合成与先导

令 $\ell=1,\ldots,\lfloor(u-1)/2\rfloor$，$\phi_\ell=2\pi\ell/u$。每行独立取同一支的合法 $c^{(\ell)}$。在物理 $M$ 阶循环矩阵上，行 $\ell$ 的有向差系数取
$$
 D_{\ell,h(k,s)}=u^{-1}w_u(s)\Re(c^{(\ell)}_k e^{is\phi_\ell}),\qquad |s|<u ,
$$
其余取零。窄窗不交，矩阵实对称。对物理频率 $m$，写 $x=2\pi gm/M$，$t=gm\bmod K$，该行循环符号为
$$
 \frac{F_u(x+\phi_\ell) f_{c^{(\ell)}}(t)
       +F_u(x-\phi_\ell) f_{c^{(\ell)}}(-t)}{2u}.
$$
两项取相反的粗角，纯虚奇支必须保留此符号差。$\pm\ell$ 在模 $u$ 下互异，全部平移的 Fejér 核和为 $u$，故任何行子集的和范数至多 $r/2$。取前 $d$ 行列即实 Toeplitz 扰动。这里直接使用物理系数，勿再乘或除 Rayleigh 权重。

用每窗中央连续 $u$ 个剩余类，正弦或余弦的行互相正交、能量 $u/2$，三角因子至少一半。所有活动项都在 $d-|h|\ge d/10$ 内，每个有向差在物理矩阵中出现 $d-|h|$ 次，零差只算一次。对任意行参数差得到
$$
 \left\|\sum_\ell\Delta D_\ell\right\|_F^2
 \ge\frac d{80u}\sum_{\ell,k\ge0}|\Delta v_{\ell k}|^2 .
$$
另一方面单行 $\|(D_\ell)_{SS}\|_F^2\le(2U/u^2)\sum_{k\ge0}Q_k v_{\ell k}^2$。故在 $x_k=\sqrt{Q_k/U}v_k$ 坐标中为绝对常数范数的线性映射。矩阵规则可减中心、投影到线性像、取逆后按行投影回粗球。

基点 $T_0+rI/2$，扰动乘 $\alpha\le1/4$。平移拆成两份方差 $2/n$ 的独立读数。第一份在 $H^c$ 置零，投影到归一化支撑球得 $x_0$，误差平方由 $C+2\chi^2_{|H|}/n$ 控制。给定其他行，
$$
 H_0=(T_0)_{SS}+rI/4+\alpha D_\ell(x_0)_{SS}\succeq(c_*/8)I .
$$
其余行与 $rI/4$ 给可添加的已知噪声。第二份减 $x_0$ 除 $\sqrt2$，白化映射为 $\sqrt2\alpha H_0^{-1/2}D_\ell(\cdot)_{SS}H_0^{-1/2}$。先定先导半径再取小 $\alpha(C,c_*)$，逆向引理适用。按支撑粗球裁剪后失败费用每行 $O(dr^2e^{-n})$。每支取近最坏有限先验的独立行复制，结合上式行损失界，行数 $\asymp u$，即得 $G\lesssim_{C,c_*}\mathcal M_S+dr^2e^{-n}$。由 v14 真实模型下界吸收余项。空支略去。

## 4. 可选加强和数值核验

**谱退化时的一个充分条件。** 记 $p=g^{-1}\bmod M$。若 $\operatorname{dist}(p,U\mathbb Z)\ge2u-1$，可取消 $c_*$ 条件。将全部 $Q_k$ 换成
$$
 Q_k^+=U^{-1}\sum_{|s|<u}
 (2m_{|h|}+m_{|h-1|}+m_{|h+1|}),\qquad h=h(k,s)
$$
并用此量检查乘积及先导条件，越界重数记零。上界直接沿用。下界先交替共轭至 $a\le0$，把上面的循环扰动截成 $d+1$ 阶 $F_\ell$，再作 $D_\ell'=\Delta F_\ell\Delta^\top$，$\Delta$ 为前向差分。物理差 $h\pm1$ 对应模 $U$ 的余数 $s\pm p$，按间隔条件均不落在任何窄窗。因此每个原窄窗内 $D_\ell'(h)=2D_\ell(h)$，原中央正交下界保留。差分只令联合算子界放大四倍。扩尺 $S\cup(S+1)$ 的每个有向差重数至多为上式括号，且 $C_0=(T_0)_{SS}\succeq (\Delta\Delta^\top)_{SS}/4$，故单行白化范数平方 $\lesssim\sum Q_k^+v_k^2/U$。只需缩小固定 $\alpha$，先导基准仍支配 $C_0$。这里若 $d+1$ 阶截取涉及有向差 $\pm d$，在 $M=2d-1$ 时对应 $\mp(d-1)$。建议此推广明确附加 $M\ge2d+1$ 或 $d-1>(1-\epsilon)d$，排除该处混叠。

**与实际稿件核对。** modular.md 取物理内区 $|h|\le(1-\epsilon)d$，故上述 $1/50$、$1/80$ 分别改为 $\epsilon/5$、$\epsilon/8$。其较小角度集仍有 $\asymp u$ 行，符号平均与上述双项公式等价。

独立数值检查用 $K=1,3,5,9$，$U=128,129,143,160$，$g=1,3,5,7,M-1$ 中互素者，$d=\lfloor(M+1)/2\rfloor$。189 次上界恒等式、972 行下界循环符号的最大绝对残差分别低于 $5.0\cdot10^{-13}$、$3.2\cdot10^{-14}$。绝对距离最大重复数四，非零支的完整损失除以 $d\sum v^2/u$ 后最小观察值约 $0.18218$。有限检查仅核对主证明的代数。
