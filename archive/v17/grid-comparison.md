# 任意完整尺的分块比较与一个局部重数判据

2026 年 12 月 18 日，研究草案。对未分带的 Toeplitz 矩阵作块压缩，再以短滤波器把粗矩阵放回原矩阵。以下两侧估计适用于任意重数表。两侧是否一致还取决于重数在块内的变化。

## 1. 结论

沿用 [v16 的完整正定算子球模型](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/sharp.md)。$d$ 个位置中选完整尺 $S$，$p=|S|$，$m_h$ 为非负距离重数，$m_0=p$。真实观测为 $n$ 份独立 $N(0,T_{SS})$，$\|T-T_0\|_{\rm op}\le r\le1$，$r>0$，主对角一、相邻对角 $|a|\le1/2$ 的三对角中心。$\mathcal M_S$ 为估计整个 $T$ 的平方 Frobenius 极小极大风险。

取整数 $64\le U\le d$，令 $K=\lfloor d/U\rfloor,\ u=\lfloor U/4\rfloor$，$k=0,\ldots,K-1$。取 $\lceil3U/4\rceil\le b\le U$，$t_s=(1-|s|/b)_+$。定义
$$
 P_k=\frac{U}{\sum_{|s|<b}t_s^2/m_{|kU+s|}},\qquad
 Q_k=\frac1U\sum_{|s|<u} m_{|kU+s|},\qquad
 w_k=(2-\mathbf1_{\{k=0\}})(d-kU).
$$
所有指标合法，包括 $k=0$ 的重复。$P_k\lesssim Q_k$ 由在较小窗口内用 Cauchy 直接得到。

给定正权 $\rho_k$，定义两个实参数平移实验。第一个参数是 $K$ 阶实对称 Toeplitz 矩阵的上对角系数 $v_k$。第二个矩阵为 Hermitian，上对角系数是 $\mathrm i v_k$，$v_0=0$。各自要求矩阵算子范数至多 $r$。观测与损失为
$$
     Y_k=v_k+\sqrt{\frac{U}{n\rho_k}}g_k,\qquad
     \sum_k w_k|\widehat v_k-v_k|^2 ,
$$
其中 $g_k$ 独立标准高斯。记两个实验的极小极大风险之和为 $G(\rho)$。任一参数向量满足 $\sum_k v_k^2\le r^2$，故 $G(\rho)\le4dr^2$。

**定理。** 取固定 $C\ge1$。若 $K\le C n$，则
$$
 \boxed{ \qquad G(Q)\lesssim_C\mathcal M_S
       \lesssim_C G(P)+Ur^2 .\qquad}                              \tag{1}
$$
特别取 $U=\lfloor d/n\rfloor\ge64$ 时，无须对尺或重数附加任何假设。设
$$
             L_0=d\min\{r^2,d^2/(np^2)\}.
$$
由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v14/main.md) 有 $\mathcal M_S\gtrsim L_0\ge dr^2/n$。若 $U r^2\le C L_0$，则对任何有序同差尺对
$$
 \boxed{\displaystyle
 \frac{\mathcal M_A}{\mathcal M_B}
 \lesssim_C \frac{L_0+G(P)}{L_0+G(Q)}
 \le \max\left(1,\max_{0\le k<K}\frac{Q_k}{P_k}\right) .}          \tag{2}
$$
末步由独立补噪及将信号、输出同步缩放得出。于是只要每个窗口的重数和乘以较宽窗口的倒数和是 $O(U^2)$，就没有额外对数。这个判据不要求找特殊载波、稀疏带或带外误差界。常数与 $a$ 的谱退化无关。$n=1$ 可直接用 $L_0$ 以及 $U\gtrsim_C d$，以下先设 $n\ge2$。

## 2. 上界

记完整位移系数 $\delta_h$。取前 $K$ 个连续 $U$ 块，每块用前 $b$ 个位置上的单位向量 $(e^{\mathrm i t\theta}/\sqrt b)_{0\le t<b}$，其余填零。以这 $K$ 个正交向量压缩位移，得到 Hermitian Toeplitz 矩阵，范数至多 $r$，第 $k$ 个上对角系数恰为
$$
 z_k(\theta)=\sum_{|s|<b} t_s\delta_{|kU+s|}e^{\mathrm i s\theta}.    \tag{3}
$$
与逐项共轭矩阵作半和、半差，分别得到上述实、虚两个合法参数。

固定 $\theta$ 及一个分支，令 $v_k$ 为相应实数，$x_k=\sqrt{P_k/U}v_k$。每份样本的二阶矩减中心，按距离作均值，再代入上式，即为均值 $x$ 的二次型读数。每个有向滞后平均的对称系数范数平方不超过 $1/m_h$。同一行中同一滞后至多出现两次，故该行平方范数至多二。每个滞后最多涉及四行，故整体 Frobenius 到欧氏范数至多 $\sqrt8$。缩小固定倍后是收缩，维数 $\le Cn$。

取第一批 $\lfloor n/2\rfloor$ 份平均作先导中心。用[小投影引理](audit-projection.md)及[移心论证](real-multiscale.md)第 1 节，第二批对以此为中心的读数应用多项式替换。这里将输出在目标权重下投影回粗参数球，坏事件只付 $8dr^2$。好事件上逐点风险不超过固定倍的平移规则风险，平移噪声相较 $G(P)$ 只多固定倍。具体地若噪声放大 $\tau\ge1$ 倍，则输入除以 $\tau$ 后真值仍合法，把原规则的输出乘回 $\tau$，风险至多增加 $\tau^2$ 倍。两分支相加，逐角度的加权风险为
$$
                 O_C(G(P)+dr^2 e^{-n}) .
$$
使用 $2U$ 个等距角，逆变换后只读最近的 $kU$ 对应的频率 $s$，平局固定。对 $h\le(K-1)U+\lfloor U/2\rfloor$ 有 $|s|\le U/2,\ t_s\ge1/3$，且 $d-h$ 与 $d-kU$ 相差至多固定倍。离散 Parseval 只要求各角风险的平均，不需独立。每个剩余滞后均有 $d-h\le 2U$，用零位移估计，其总损失不超过 $4Ur^2$，因为首列能量 $\sum\delta_h^2\le r^2$。$d e^{-n}\lesssim_C U$，即得 (1) 上界。

## 3. 下界

详细代数及逐行先验归约见[独立下界复算](review-grid-lower.md)第 2–4 节。该文取 $U=\lfloor d/n\rfloor$，下面说明一般 $K\le Cn$ 的常数以及与 (1) 的衔接。

先对整个模型作交替符号共轭令 $a\le0$。分别处理两个分支，最后取最大值。每行 $\ell$ 取一个合法粗矩阵，记其有向系数 $c_k=v_k$ 或 $c_k=\mathrm i v_k$，$c_{-k}=\overline{c_k}$。在 $d+u-1$ 阶矩阵 $B_\ell$ 中只在有向差 $kU$ 放 $c_k$，$|k|\ge K$ 补零。按模 $U$ 排列后每块至多 $K+2$ 阶，新增行列用首列能量界，得 $\|B_\ell\|\le5r$。

令 $\mathcal L=\{\lceil u/8\rceil,\ldots,\lfloor u/4\rfloor\}$，$\phi_\ell=2\pi\ell/u$。令 $A_\ell$ 有 $d$ 行及 $d+u-1$ 列，第 $i$ 行第 $i+t$ 列为 $e^{\mathrm i t\phi_\ell}/u$，$0\le t<u$，其他为零。取
$$
 D_\ell=\Re(A_\ell B_\ell A_\ell^*),\qquad
 T=T_0+(r/2)I_d+\alpha\sum_{\ell\in\mathcal L}D_\ell .
$$
全部 $u$ 个角度的 $A_\ell A_\ell^*$ 之和恰为 $I_d$，对任意子集有 $\|\sum D_\ell\|\le5r$。对有向差 $kU+s,\ |s|<u$，系数为 $u^{-1}(1-|s|/u)\Re(c_k e^{\mathrm i s\phi_\ell})$。在居中连续 $u$ 个余数上利用余弦或正弦正交性，$k=0$ 计正负有向差但零只计一次，得
$$
 \|T-T'\|_F^2\ge
 \frac{\alpha^2}{16u}\sum_{\ell,k}w_k|v_{\ell k}-v'_{\ell k}|^2.   \tag{4}
$$
白化后每行的平方 Frobenius 范数至多 $C'\sum_k(Q_k/U)v_k^2$。关键是箱形滤波器有因子 $1-z$，约去后只用 $|s|\le u-2$，相邻重数仍在定义 $Q_k$ 的窗口。

每行独立复制一个粗实验的近最坏有限先验，给出其他行。平移读数在归一化坐标 $x_k=\sqrt{Q_k/U}v_k$ 下可拆成两份独立的方差 $2/n$ 读数。用第一份投影到归一化粗球得 $x_0$，有
$$
 \Pr(\|x-x_0\|>R)\le 2^{K/2}\exp(-nR^2/8)\le e^{-n}
$$
只需 $R=R(C)$。白化基准取 $(T_0)_{SS}+(r/4)I+\alpha D_\ell(x_0)_{SS}$，这里用 $x_0$ 指代反归一化后的参数。固定 $\alpha=\alpha(C)>0$ 充分小且至多 $1/20$。其他行与 $(r/4)I$ 一起给可独立添加的已知噪声。对第二份减去先导再除以 $\sqrt2$ 应用[小信号逆向引理](band-comparison.md)第 6 节。按加权粗球剪裁后，失败事件每行至多付 $8dr^2 e^{-n}$ 的平均损失。因此按 (4) 还原的每行估计风险至少为对应粗风险的固定倍减 $O(dr^2 e^{-n})$。先取 $\asymp u$ 行累加再除以 $u$，得到 $G(Q)\lesssim_C\mathcal M_S+dr^2/n$，由 $L_0$ 即得所需。若希望完全避免 v14，只需用复核稿第 4 节的两点法，$U\ge d/(Cn+1)$ 已足以把每个非空分支的风险下界改成 $c_C dr^2/n^2$，并增大 $R$ 使失败项直接吸收。

## 4. 例外与未解部分

[上界复核第 3–5 节](review-grid-upper.md)允许把少量重数特别低的滞后移出 $P_k$ 的倒数和。在 $U=\lfloor d/n\rfloor$ 时，取任意 $E$ 满足
$$
 \log(2n)\sum_{h\in E}1/m_h\lesssim n r^2,\qquad
 \sum_{h\in E}(d-h)/m_h\lesssim n L_0 .
$$
先用样本估计这些滞后的压缩贡献，加回粗参数后再估计。若删去它们后的局部乘积有统一上界，结论仍成立。删空整行时该行的平移噪声取零。这里的 $U/P_k$ 对应复核文中的 $b_k$。

对 $d=j^8,\ p\le j^7,\ n=\lceil j^{5/2}\rceil,\ r=1$，可取 $U\asymp j^{11/2}$。任意总倒数和 $O(j^2)$ 的异常集合都符合两项预算。更一般地，分块长度也可增大，只要 $U r^2\lesssim L_0$。这给出实际可以检验的排除条件。若存在风险比无界的子列，那么每种允许的分块都必须留下局部重数乘积无界的窗口。反过来，某个窗口乘积很大不保证风险比也大。特别是大重数和小重数在相邻位置反复交错时，不能把 (2) 直接换成常数。
