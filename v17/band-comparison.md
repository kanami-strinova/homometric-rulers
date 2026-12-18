# 同一粗网格上任意载波的一类无对数比较

2026 年 12 月 18 日。v16 后的研究草案。载波的间距、加法关系和频带数均可变化，各带重数可以相差无界倍。仍需检查下列频带及带外条件，未覆盖任意完整尺。

## 1. 结果

在 [v16 模型](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/sharp.md)下，$d$ 是完整矩阵阶数，$m_h$ 是完整尺 $S$ 的非负距离重数，$m_0=|S|$。中心 $T_0$ 主对角为一、第一副对角为 $a$，$|a|\le1/2$。参数为正定对称 Toeplitz 矩阵 $T=T_0+T(\delta)$，位移算子范数至多 $0<r\le1$。以 $n$ 个独立的 $N(0,T_{SS})$ 估计完整矩阵，允许所有估计器，平方 Frobenius 极小极大风险为 $\mathcal M_S$。

取整数 $U\ge16$ 和整数 $H>12U$，不同整数 $b_1,\dots,b_K$ 及整数 $C$，$K\ge1$。设
$$
 p_i=C+Hb_i,\quad E_i=p_i+[0,4U],\quad
 h_i=p_i+2U,\quad D=\bigcup_i E_i\subset[7d/12,3d/4].
$$
区间只取整数。设有固定 $A\ge1$ 及 $\rho_i>0$ 使
$$
 \sum_{h\in E_i}m_h^{-1}\le A U/\rho_i,\quad
 \sum_{|s|<U}m_{h_i+s}\le A U\rho_i,\quad
 r^2\max_i\rho_i\le A U,                                          \tag{1}
$$
$$
 S_0=\sum_{h\notin D}m_h^{-1},\qquad S_0\log(4d)\le A U/\rho_{\min},
 \quad \rho_{\min}=\min_i\rho_i.                                 \tag{2}
$$

定义只有 $K$ 个实参数的共同实验
$$
 \mathcal C_b(r)=\{v\in\mathbb R^K:
       \sup_x|\sum_i v_i e^{\mathrm i b_i x}|\le r\},\qquad
 Y_i=v_i+\sqrt{\frac{U}{n\rho_i}}\,g_i,\quad g_i\ \text{独立标准正态}.
$$
记其平方欧氏极小极大风险为 $G_b(n,r,\rho,U)$。则
$$
 \boxed{\qquad c_A d\,G_b\le\mathcal M_S\le C_A d\,G_b.\qquad}        \tag{3}
$$
因而表相同的任意两把完整尺对所有 $n\ge1$ 均有常数风险比，常数只依赖 $A$，甚至允许不同中心的一阶系数。若 $\max \rho_i\le AU$，则对所有 $0<r\le1$ 同时成立。无需对载波使用随机选频性质。共同实验内部可能出现真实的对数项，(3) 消除的是两尺比较中的额外损失。

取一条最小 $\rho_i$ 轴上的正负两点且幅度为 $\tfrac14\min(r,\sqrt{U/(n\rho_{\min})})$，由二点检验及 Parseval 有
$$
 c\min\{r^2,U/(n\rho_{\min})\}\le G_b\le r^2 .                       \tag{4}
$$
放大噪声标准差固定倍 $B\ge1$ 使风险至多放大 $B^2$ 倍，因除以 $B$ 后真值仍合法。放大参数半径固定倍也有相同上界。

## 2. 上界的局部化

若 $nr^2\le U/\rho_{\min}$，中心规则和 (4) 已足够。其余情形由 (2) 和 $S_0\ge1$ 知 $n\gtrsim_A\log(4d)$，分为两批大小与 $n$ 同阶的样本。若 $n<4$，由 $U/\rho_{\min}\ge r^2/A$ 和 (4) 直接用中心规则。

第一批以样本二阶矩逐滞后平均估计 $\delta_h$，记为 $\hat\delta_h$。用 $T_{\rm out}$ 表示仅保留 $D^c$ 的原始滞后。则
$$
 \mathbb E\|T_{\rm out}(\hat\delta-\delta)\|_{\rm op}^2
       \lesssim_A S_0\log(4d)/n .                                  \tag{5}
$$
固定角度时，带外符号误差是中心化高斯二次型的样本平均，系数阵在白化后平方 Frobenius 范数至多 $36 S_0$。对角化后由二次型指数矩，在 $8d$ 个等距点取并集并积分，得到 $C S_0(\log(4d)/n+\log^2(4d)/n^2)$。次数小于 $d$ 的三角多项式可用 $2F_{2d}-F_d$ 在该网格精确插值，核的归一化绝对和至多三，得 (5)。这里 $F_m$ 是归一化积分为一的 Fejér 核。

在整个闭位移球中预先取一个有限网，按带外矩阵算子范数误差至多 $r$ 覆盖。选带外部分距 $\hat\delta$ 最近的网点 $\bar\delta$，并固定平局规则。在 (5) 左边的随机范数至多 $r$ 时有
$$
 \|T_{\rm out}(\delta-\bar\delta)\|_{\rm op}\le3r,\quad
 \|T_D(\delta-\bar\delta)\|_{\rm op}\le5r .                           \tag{6}
$$
后者因两完整位移都在球内。始终将最终输出投影到以 $T_0$ 为中心、Frobenius 半径 $\sqrt d r$ 的球，失败时损失至多 $4dr^2$。由 (2)、(4)、(5) 失败对总风险的贡献至多 $C_A d G_b$。带外直接用第一批的结果，未投影的期望损失至多 $C d S_0/n$。以下固定任意成功的第一批读数。


## 3. 每个角度只需估计一个小向量

令 $u$ 为 $\delta-\bar\delta$ 的带内部分。记
$$
 z_i(\theta)=\sum_{h\in E_i}(1-h/d)u_h e^{\mathrm i(h-C)\theta}.
$$
对每个 $\theta$，向量的实部和虚部各属于 $\mathcal C_b(45r)$。证明如下。用归一化指数向量测试 $T(u)$，得到
$2\sum_h(1-h/d)u_h\cos(h\theta)$，模至多 $5r$。按 [v13 精确抽取第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v13/review-lift-risk.md)，调制到以 $\lfloor 2d/3\rfloor$ 为中心的窗口，卷积 $V_B=2F_{2B}-F_B$，$B=\lfloor d/8\rfloor$，再调制回正频率并统一减去 $C$。所得 $\sum_i z_i(\theta)$ 的上确界至多 $15r$，因所有带在乘子为一的区间，负频率全被去掉。对这个函数 $f$ 再施
$$
 R_x f(\theta)=H^{-1}\sum_{\ell=0}^{H-1}
 V_{4U}((x+2\pi\ell)/H)\,f(\theta+(x+2\pi\ell)/H).
$$
其范数至多三。频率 $Hb_i+s,\ 0\le s\le4U$ 恰乘 $e^{\mathrm i b_i x}$，因为核频率的绝对值小于 $8U$，$H>12U$ 排除其他同余解。因而 $\sup_x|\sum_i z_i e^{\mathrm i b_i x}|\le45r$。分别取 $x,-x$ 并对后者共轭，相加或相减即证实部、虚部的结论。

固定 $\theta$，令 $v$ 为两部分之一，$x_i=\sqrt{\rho_i/U}\,v_i$。Parseval 和 (1) 给 $\|x\|_2\le45\sqrt A$。第二批的每个样本向量 $Y$ 提供一个均值为 $x$ 的读数。具体地，把 $Y Y^\top-(T_0+T(\bar\delta))_{SS}$ 每个滞后上的有向条目平均，用它代替 $u_h$。这是矩阵上的线性映射，输出各行互相正交，每行系数的平方和至多
$$
 (\rho_i/U)\sum_{h\in E_i}1/(2m_h)\le A/2.
$$
所以单份读数的协方差至多 $18A I$。由[小投影反演](audit-projection.md)对缩放后的读数应用独立样本的多项式替换，对每个角度可付固定倍风险使用 $x+\sigma_A g/\sqrt n$ 上的任意有界规则。该替换不要求原协方差整体具有小 Frobenius 半径。具体把读数除以 $\sqrt A$，则半径至多 45。取 $n_2=\lceil n/2\rceil$ 和 $\sigma_A=1024\sqrt A$，有 $\sigma_A\sqrt{n_2/(nA)}\ge720$，满足投影引理的两个门槛。还原 $v$，由 (4) 之后的固定倍缩放和 $\mathcal C_b(45r)$ 的近最优规则，得到
$$
          \mathbb E\sum_i|\hat z_i(\theta)-z_i(\theta)|^2\lesssim_A G_b.
$$
取 $8d$ 个等距角。每个 $i$ 分别逆变换，读对应的 $4U+1$ 个系数并取实部，除以 $1-h/d\ge1/4$ 后加回已知网点的系数。即使 $C$ 很大，同一带内的频率模 $8d$ 不重复。离散 Parseval 给带内系数误差平方和的期望至多 $C_A G_b$。所有角度共用第二批数据，误差上界用的是平均，不需任何独立性。全矩阵权重至多 $2d$，结合第 2 节得上界。


## 4. 下界用一簇独立窗口

先对整个实验作交替符号共轭，使 $a\le0$。这是保持 Toeplitz、正定、位移球、目标距离和采样实验的双射。若 $a>0$，下述扰动必须在该归约之后构造，再拉回原坐标。

取 $\mathcal L=\{\lceil U/8\rceil,\dots,\lfloor U/4\rfloor\}$，大小至少 $U/16$，$\phi_\ell=2\pi\ell/U$。令
$$
 B_\ell(\theta)=\frac{F_U(\theta-\phi_\ell)+F_U(\theta+\phi_\ell)}{2U}.
$$
这些实偶非负窗口之和至多 $1/2$，因为全部 $U$ 个平移的 Fejér 核之和是 $U$，使用的正负位置无重复。取独立行 $v_\ell\in\mathcal C_b(r)$，以符号
$$
 P_\ell(\theta)=2 B_\ell(\theta)\sum_i v_{\ell i}\cos(h_i\theta)
$$
生成 Toeplitz 位移 $D_\ell$。因 $h_i=C+2U+Hb_i$，余弦和模至多 $r$。所以任意子集的位移和的范数至多 $r$。取固定小系数 $\alpha\le1/4$。完整协方差
$$
           T=T_0+(r/2)I+\alpha\sum_\ell D_\ell
$$
均合法。正频率系数为
$$
 [D_\ell]_{h_i+s}=\frac{v_{\ell i}}{U}(1-|s|/U)_+\cos(s\phi_\ell),
       \qquad |s|<U.                                                \tag{7}
$$
比较两份矩阵。在每个中心使用连续 $U$ 个剩余类代表 $-\lfloor U/2\rfloor\le s<\lceil U/2\rceil$，三角乘子至少为 $1/2$，余弦行互相正交且平方和 $U/2$。由 $2(d-h)\ge d/2$，
$$
 \|T-T'\|_F^2\ge\frac{d\alpha^2}{16U}\sum_\ell\|v_\ell-v'_\ell\|^2.   \tag{8}
$$
此式对任意实系数差仍成立。任意输出可先减固定基点并投影到所有行的线性像，按 (8) 取唯一逆，故下界可逐行支付。

## 5. 白化时消去谱零点

固定一行，令 $C_0=(T_0)_{SS}$。以下关键估计对任意实 $v=v_\ell$ 线性成立，常数与连续段长度无关，
$$
     \|C_0^{-1/2}(D_\ell)_{SS} C_0^{-1/2}\|_F^2
           \le C A\sum_i (\rho_i/U)v_i^2 .                         \tag{9}
$$
取 $d$ 行 $d+1$ 列的一阶前向差分矩阵 $\Delta$。两个非零元为 $1,-1$。则 $T_0\succeq\Delta\Delta^\top/4$，因为差阵的主对角为 $1/2$、第一副对角为 $a+1/4$，绝对值至多 $1/4$。

记 $P_S$ 为取指定行的矩阵，$L=S\cup(S+1)$。有 $\|C_0^{-1/2}P_S\Delta\|_{\rm op}\le2$，其非零列只在 $L$。另一方面，
$$
 B_\ell(\theta)=|1-e^{\mathrm i\theta}|^2\,B_\ell^\circ(\theta),
$$
其中 $B_\ell^\circ$ 次数至多 $U-2$，每个 Fourier 系数模至多 $C/U$。事实上多项式 $\sum_{k=0}^{U-1} e^{\pm\mathrm i k\phi_\ell}z^k$ 在 $z=1$ 为零，除以 $1-z$ 后各系数为几何部分和，绝对值至多 $2/|1-e^{\mathrm i\phi_\ell}|\le C$。归一化平方模再取平均即得。

用 $B_\ell^\circ$ 替代 $B_\ell$ 生成 $d+1$ 阶矩阵 $D^\circ$，逐项有 $D_\ell=\Delta D^\circ\Delta^\top$。于是 (9) 左侧至多 $16\|D^\circ_{LL}\|_F^2$。在该方块中每个带中心偏移至多 $U-2$，相应重数至多 $2m_h+m_{h-1}+m_{h+1}$。由 (1) 对该区间求和得不超过 $4A U\rho_i$，且每条系数绝对值至多 $C|v_i|/U$，即证 (9)。这个论证只要带中央总重数上界。


## 6. 逆向的小信号规则替换

这里给出初等论证，避免依赖大半径分拆筛选。设 $\|x\|_2\le R$，样本为 $n$ 份独立 $N(0,I+\mathcal A x)$，线性映射的欧氏到 Frobenius 范数 $\|\mathcal A\|\le\eta=2^{-12}/(1+R)$。对任意有界向量规则 $f$，存在只用 $x+g/\sqrt n$ 的规则，其对任意目标 $v$ 的逐点平方风险至多为 $4\mathbb E_x\|f-v\|^2$，维数任意。目标可以随参数改变，规则不使用目标。

令 $F(x)=\mathbb E_x f$，$F_k(x)=D^kF(x)/k!$ 取有序指标对称张量。令 $D^2=\mathbb E_x\|f-v\|^2$。对 $k\ge1$，
$$
 \|F_k(x)\|_{\rm HS}\le D (2\eta)^k
                 \sqrt{(n/2)^{\overline k}/k!}.                      \tag{10}
$$
上横线为上升阶乘。确实，按真协方差白化后，增量 $u$ 对应矩阵 $B_u$，映射范数至多 $2\eta$。两份局部似然比的 $L^2$ 内积由高斯积分为 $\det(I-B_u B_w)^{-n/2}$。在原点附近其对数为 $(n/2)\sum_{l\ge1}\operatorname{tr}((B_uB_w)^l)/l$。迹词等于 $B_u^{\otimes l}$ 与 $B_w^{\otimes l}$ 作指标重排后的内积，因每个行列指标恰各用一次，重排范数为一。指数展开后，任意乘积也是张量重排，按各系数绝对值求和即标量 $(1-z)^{-n/2}$ 的 $k$ 次系数。故似然第 $k$ 阶张量映射的 Gram 算子范数至多 $(2\eta)^{2k}(n/2)^{\overline k}/k!$。这是在纯幂上计算再由极化确定的对称张量界。用该映射的伴随作用于每个 $f_j-v_j$ 再平方求和得 (10)。密度在小邻域内有平方可积的高斯包络，从而允许局部逐阶求导。

为确认可以平移回零点，记似然的 $k$ 次齐次项为 $U_k(u)$。内积核只含双次数 $(k,k)$，所以这些项两两正交。当 $\|B_u\|_{\rm op}<1$ 时，比较 $\langle\Lambda(u),\Lambda(tu)\rangle=\det(I-tB_u^2)^{-n/2}$ 在 $t=0$ 的各阶系数得到 $\langle\Lambda(u),U_k(u)\rangle=\|U_k(u)\|_2^2$。该标量级数在 $t=1$ 的和为 $\|\Lambda(u)\|_2^2$，因此展开在 $L^2$ 中确实等于似然。特别适用于 $u=-x$ 的一个邻域，(10) 的几何控制允许逐项作任意固定阶求导。

以 $P$ 表示 $F$ 在零点总次数 $m=\lfloor n/2\rfloor$ 的 Taylor 多项式。采用在真点 $x$ 的范数
$$
 \|L\|_{x,n}^2=\sum_{j=0}^m j!n^{-j}\|L_j(x)\|_{\rm HS}^2 .
$$
由 (10) 和 $j\le m$ 时 $(n/2)^{\overline j}\le n^j$，$\|F-v\|_{x,n}\le1.1D$。把 $F$ 在 $x$ 展开的各 $k>m$ 项先在零点截至 $m$ 阶，再平移回 $x$。因 $\sqrt{j!/n^j}\le1$，每项贡献至多
$$
 \|F_k(x)\|\sum_{i=0}^m\binom ki R^{k-i}
                 \sum_{j=0}^i\binom ij R^{i-j}
 \le D\,2^{(n+k)/2}\{2\eta(1+2R)\}^k .
$$
用了 $(n/2)^{\overline k}/k!\le\binom{n+k-1}k$。级数绝对收敛且在 $k>n/2$ 上总和小于 $D/2$，故上述重排合法。真点原本前 $m$ 阶不受两次平移影响，得 $\|P-v\|_{x,n}\le2D$。当 $D=0$ 时同理。用平移读数 $Y$ 输出 $\Re\mathbb E_{g'}P(Y+\mathrm i g'/\sqrt n)$，$g'$ 为独立标准高斯。实 Hermite 正交给平方风险恰为 $\|P-v\|_{x,n}^2$。规则只涉及零点处系数，证毕。

## 7. 拼接下界

取 $\mathcal C_b(r)$ 上一个有限先验，使平移 Bayes 风险至少 $G_b/2$，每行独立复制它。有限先验的存在由紧集、输出投影、平移密度的全变差连续性和有限参数极小极大对偶得到。对某一行给予其他行作额外信息。令 $x_i=\sqrt{\rho_i/U}\,v_{\ell i}$，有 $\|x\|\le\sqrt A$。由 (9) 可固定充分小的 $\alpha=\alpha(A)>0$ 令
$$
 \mathcal A x=\alpha C_0^{-1/2}(D_\ell)_{SS}C_0^{-1/2}
$$
满足第 6 节的假设。由协方差 $I+\mathcal A x$ 的样本可左乘 $C_0^{1/2}$，再加入独立的已知中心高斯噪声，协方差为 $(r/2)I+\alpha\sum_{k\ne\ell}(D_k)_{SS}\succeq0$，从而得到原观测。该随机步骤对输出取条件均值即可。逆映射后的行估计可投影至半径 $r$，所以有界。第 6 节说明，即使给出其他行，只估这一行的平均误差也至少为 $G_b/8$。因为 $x+g/\sqrt n$ 就是归一化后的共同实验，且给定其他行时本行先验不变。对同一个乘积先验应用 (8)，行数至少 $U/16$，即得 $\mathcal M_S\ge d\alpha^2 G_b/2048$。

## 8. 范围

本结果将原来依赖特殊选频性质、特定相近重数的计算，改为任意粗网格载波的共同统计实验。它没有算出所有载波向量 $b$ 对应的 $G_b$，但已足以比较两把尺。尤其当 $a$ 在谱边界时，常数也不付额外的谱因子。若难测距离分布过碎，或带内重数严重不均使 (1) 失效，或带外总误差过大，不能由此推断一般风险比。
