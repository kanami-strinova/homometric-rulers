# 正向比较中按高行内部点对支付相对熵

2026 年 12 月 17 日，v15 后 AI 研究草案。在[噪声相加的正向比较](fwd-info.md)中再保留一组原始样本读取全部低行，令需要额外提供的平移只承担未被读取的点对比例。这样与[截权稿](rev-info-weight.md)第 3 节的逆向条件直接对应。本文只处理分子端，不涉及谱参数 $H$。

## 1. 结论

沿用截权稿记号，$d\le K n^L$，$\Gamma\ge1$ 固定。$A$ 为分子尺，$D(x)=\sum V_hx_h$，$\Sigma=C+D(x)$，$C=(T_0)_{AA}$，$\|D(x)\|\le1$，$\|\Sigma\|\le3$。任取高点集 $R\subseteq A$，其坐标投影为 $P_R$，低点投影为 $P_L=I-P_R$。在高块 $P_R V_h P_R$ 内逐距离任选对称的保留点对，保留部分写成 $F_h$，未保留部分写成 $U_h$，矩阵仍按完整重数归一化。记
$$
   \rho_h=\|U_h\|_F^2,\qquad
   w'_h=\min(w_h,\lambda),\qquad e_h^A=(\rho_h-\Gamma w'_h/\lambda)_+ .
$$
若
$$
 b=\max\left\{1,\left\|\sum_h P_L V_h^2P_L\right\|,
                    \left\|\sum_h F_h^2\right\|\right\}
 \le c_0 n                                                       \tag{1}
$$
且 $c_0=c_0(K,L)>0$ 足够小，则对某个固定 $\sigma=\sigma(K,L,\Gamma)$，
$$
        \boxed{\quad \mathcal M'_A\lesssim_{K,L,\Gamma}
               \mathcal G'_\sigma+\lambda\mathcal B(e^A).\quad}     \tag{2}
$$
因而可把这里的 $e^A$ 直接代入[截权稿](rev-info-weight.md)式 (13)。$R=A$ 且保留的距离每条都是全留或全弃时回到[原噪声相加稿](fwd-info.md)的分割方式。特别地，令 $R$ 为行费用超过 $c_0 n$ 的点集，$k=|R|$。当 $m_h\ge k/(c_0 n)$ 时保留整条高块距离，其余不保留。由非负矩阵行和，(1) 自动成立。若对后者有 $m_h(R)\le\Gamma(d-h)/\lambda$，则所有 $e_h^A$ 都为零。

**预处理。** 对原来 $\rho_h>1/2$ 的距离，不再保留任何高块条目。修改后 $\rho_h$ 不超过原值的两倍，(1) 左侧不会增大，因为原矩阵均非负。证明中若用新 $\rho_h$，其 KL 系数同时取小两倍，最后仍可用原来的 $e_h^A$。下文默认已作修改。

## 2. 非对称先导读数

凡 $F_h\ne0$，取
$$
         T_h=\frac{P_L V_h(P_L+2P_R)+F_h}{1-\rho_h}.
$$
其他 $h$ 令 $T_h=0$。于是对 $F_h\ne0$，$\langle T_h,D(x)\rangle=x_h$。理由是低块内部条目计一次、跨块由低行计两次、已保留的高块条目计一次，分子与 $V_h$ 的内积恰为 $1-\rho_h$。不同距离的支持不交，且 $1-\rho_h\ge1/2$。故有
$$
 \|\sum_h T_h z_h\|_F\le4\|z\|,\qquad
                  \|\sum_h T_h T_h^\top\|\le C_1 b .              \tag{3}
$$
后式只需对两项之和用 $(A+B)(A+B)^\top\preceq2(AA^\top+BB^\top)$。不假设 $\|\sum_h T_h^\top T_h\|$ 很小。

令 $l=\lfloor n/8\rfloor$。先用 $2l$ 份独立原始样本，取二阶矩均值 $\widehat\Sigma$。记 $F(x)=\sum x_h F_h$，$U(x)=\sum x_h U_h$，计算
$$
          Z=\sum_h F_h\langle T_h,\widehat\Sigma-C\rangle .
$$
则存在固定 $K_0$，使
$$
          \Pr_x\{\|Z-F(x)\|>K_0\}\le(4dn)^{-4}.                 \tag{4}
$$
验证如下。记 $\mathcal L_G^T z=(\sum T_h z_h)G$，上标 $T$ 仅指系数族。取 $s=\lceil 10\log(4dn)\rceil$。由[矩形矩界](fwd-rectangular.md)式 (1) 取固定整数幂阶大于 $\max(1,L)$，再用 (3) 和 $d\le Kn^L$，对 $p\times 2l$ 的实标准高斯 $G$ 有 $\|\|\mathcal L_G^T\|\|_{L^{2s}}\lesssim\sqrt n$。对 $\Sigma^{1/2}G$，补独立高斯到 $\sqrt3 G'$ 后用凸性。另由 [v14 乘法矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md) 得对标准实高斯 $g$ 有 $\|\|F(g)\|\|_{L^{2s}}\lesssim\sqrt n$。

对 $\widehat\Sigma-\Sigma$ 以独立副本对称化，旋转高斯后得到 $(G_1G_2^\top+G_2G_1^\top)/(2l)$，这里 $G_i$ 独立且每列为 $N(0,\Sigma)$。两个矩阵分别估计后用三角不等式。第一项给定 $G_2$，系数与 $z$ 的内积是 $\langle G_1,\mathcal L_{G_2}^T z\rangle/(2l)$。因此系数向量的条件协方差至多 $3\|\mathcal L_{G_2}^T\|^2 I/(2l)^2$。补独立高斯到此协方差后用凸性。第二项交换 $G_1,G_2$ 的条件化顺序，仍然只需 (3)。所以 $2s$ 阶矩的根为 $O(\sqrt n\sqrt n/l)=O(1)$，取足够大的 $K_0$ 后由 Markov 得 (4)。

## 3. 在高块加入噪声

将 $Z$、另 $2l$ 份独立原始样本和再 $2l$ 份独立高块样本 $Y_j$ 作为侧信息 $S$。剩余 $m=n-6l\ge n/4$ 份原始样本为 $P$。给定 $x,S$，$Q$ 独立提供下列两部分，且与 $P$ 条件独立。令 $D_\rho=\operatorname{diag}\sqrt{\rho_h}$，$\Pi$ 为高块对称矩阵按 Frobenius 距离投影到算子范数至多 $1+K_0$ 的球。
$$
 D_\rho x+\tau g/\sqrt l,\qquad
 N_j\sim N(0,I_R-\varepsilon\,\Pi(U(x)+Z)),\quad 1\le j\le 2l .
$$
取 $\varepsilon(1+K_0)\le1/4$。因 $\|U(z)\|_F^2=\sum\rho_h z_h^2$，投影不增距和高斯 KL 给
$$
 D_{\rm KL}(Q_{x,S}\|Q_{y,S})\le
     l\big(1/(2\tau^2)+C_2\varepsilon^2\big)\sum_h\rho_h(x_h-y_h)^2.
$$
取 $\tau$ 足够大、$\varepsilon$ 足够小，用[截权稿](rev-info-weight.md)第 2 节，可将实际 $(S,P)$ 试验的 Bayes 风险控制于两倍任一 $(S,Q)$ 规则的风险加 $C\lambda\mathcal B(e^A)$。

在 (4) 的好事件上，$\|U(x)+Z\|\le1+K_0$，因为 $U(x)+F(x)=D(x)_{RR}$。给定 $x,Z$，$N_j+\sqrt\varepsilon Y_j$ 的协方差是
$$
            C_2(Z)+\varepsilon F(x),\qquad
                C_2(Z)=I_R+\varepsilon(C_{RR}-Z).
$$
这里 $C_2(Z)$ 是已知仿射项。真实协方差的谱上界有统一常数，因为 $N_j$ 与 $Y_j$ 独立且各自的协方差有界。给定 $x,Z$ 时，两批 $2l$ 份样本和给出的实平移相互独立。

## 4. 协方差与平移的联合反演

将两批协方差和实平移的均值分别延拓为任意正定矩阵 $M_1,M_2$ 和实向量 $t$。单位协方差及零均值处，两个增量 $X=(X_1,X_2,u)$ 与 $Y=(Y_1,Y_2,v)$ 的似然二阶核为
$$
 \det(I-X_1Y_1)^{-l}\det(I-X_2Y_2)^{-l}
                  \exp\{l\langle u,v\rangle/\tau^2\}.
$$
因此 [v14 全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md)式 (9) 使用下列设计后成为不等式
$$
 \mathcal B_G X=(P_LX_1 G_1,\ X_2G_2,\ \sqrt l\,u/\tau),\qquad
 \mathbb E\|\mathcal B_G^{\otimes j}v_0\|^2
       \le j!\langle v_0,K_jv_0\rangle .                          \tag{5}
$$
$G_i$ 为相互独立的标准圆对称复高斯矩阵，列数均为 $l$。$K_j$ 为联合似然系数的 Gram 算子，$v_0$ 为任意 $j$ 阶实对称张量。不作 $P_L$ 投影时逐次比较幂级数有等式，投影逐槽收缩。

在真值增量上，对第二块乘 $\varepsilon^{-1}$，对第三块乘 $\tau$，得到
$$
  \mathcal L_G z=(P_LD(z)G_1,\ F(z)G_2,\ \sqrt l\,D_\rho z).
$$
每个距离的所有有向点对中，至少一半由低行、$F_h$ 和 $U_h$ 合计保留。最后一项恰计入 $U_h$ 的平方权重。因此 $\mathbb E\mathcal L_G^*\mathcal L_G\succeq l I/2$，不同距离之间无交叉项。取 (1) 的 $c_0$ 足够小，对前两块分别用矩形矩界，得 $\mathcal L_G^*\mathcal L_G\succeq lI/4$ 的概率至少一半。在此事件上令
$$
     R_G=\mathcal L_G^\dagger\operatorname{diag}(1,\varepsilon^{-1},\tau)
$$
对三个直和块施加相应缩放。有 $\|R_G\|\le C_3/\sqrt n$，且对好先导和每个好设计，
$$
       R_G\mathcal B_G(M_1-C,M_2-C_2(Z),t)=x
$$
在对应真值成立。因而反演的是实向量，不含未消除的复干扰。

具体地，对多项式 $P_1$ 用好设计上的条件平均
$$
 \widetilde P(M_1,M_2,t)=
 \mathbb E_+ P_1\!\left(R_G\mathcal B_G(M_1-C,M_2-C_2(Z),t)\right).
$$
在真实点，第 $j$ 阶导数除以 $j!$ 后与任意 $v_0$ 配对，平方由 (5) 及 Cauchy 不等式控制为
$$
 2(C_3^2/n)^j\|(P_1)_j(x)\|^2\,j!\langle v_0,K_jv_0\rangle .
$$
转到真值时，两协方差槽作合同变换，平移槽减去真实均值，故导数对平移槽的线性变换为恒等。前两块变换的张量幂与 $K_j$ 交换，逐槽代价至多固定常数。由全锥反演第 3 节得到无偏统计量，方差至多
$$
               2\sum_{j\ge1}j!(C_4/n)^j\|(P_1)_j(x)\|^2 .
$$
说明此处同一条统计量可同时适用所有真值。联合的两个散布矩阵与实平移是完备充分统计量，自然参数空间为两个负定锥与整个实向量空间的直积，含开集。因而在任意基点作多项式反演后得到的无偏统计量一致。对同一有限维次数上限，统计量可固定为多项式系数的线性函数，对 $Z$ 可测。

剩下按[全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md)对足够大固定 $\sigma$ 的平移规则取高斯平滑、Taylor 截断与极限。对向量输出逐坐标乘 $\sqrt{w'_h}$ 后应用。真实平移中心始终为 $x$，没有要求已知仿射项自己正定。好事件上这给 $(S,Q)$ 的风险至多 $C\mathcal G'_\sigma$ 加任意小误差。坏事件的截断和有界 $n$ 的处理沿用[噪声相加稿](fwd-info.md)末段单滞后两点界。对有限先验取上确界即得 (2)。任一空矩阵块及其独立样本直接省略，平移的零信号坐标只提供独立噪声。
