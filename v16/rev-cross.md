# 跨块的条件回归替换，独立核对

2026 年 12 月 17 日。以下重建本轮提出的条件回归方案。矩形设计的估计是单独的输入，见[一般矩形矩界](fwd-rectangular.md)和[非负系数简化](rev-design.md)。本稿不使用高维积分形变、对未知协方差的直接复代入或未知参数处的估计规则。

## 1. 单独引理

令 $C:\mathbb R^d\to\mathbb R^{l\times k}$ 为实线性映射，按复线性延拓。$U$ 是 $k\times n$ 独立实标准高斯。固定 $\sigma,K>0$，假设
$$
 \mathcal D=\{u:\ \sup_{\|z\|_2\le1}\|C(z)u\|_F\le K\sqrt n\},
 \qquad q=\Pr(U\in\mathcal D)>0 .
$$
取参数 $x$ 满足 $\|C(x)\|_{\rm op}\le A$，并设 $X=\theta C(x)$，其中 $\theta>0$ 固定且
$$
             3\theta^2 A^2+8\theta^2\sigma^2 K^2\le1.             \tag{1}
$$
观察 $n$ 个独立高斯列 $(U,V)$，其单列协方差为
$$
 \begin{pmatrix} I_k&X^\top\\ X&I_l\end{pmatrix}.
$$
对任意有界实欧氏空间值 Borel 规则 $f(U,V)$，存在只依赖 $Y=x+\sigma g/\sqrt n$ 的规则 $Q_f$，对所有真值及任意目标 $a$ 有
$$
 \mathbb E_x\|Q_f(Y)-a\|^2
 \le q^{-2}\mathbb E_X\|f(U,V)-a\|^2 .                           \tag{2}
$$
若 $\mathcal D$ 概率至少一半，则因子不超过四。只用 $U$ 一端的设计上界，没有 $k\le n$ 或 $l\le n$ 的要求。

## 2. 构造

对实 $u$ 定义下列全纯函数，$\phi_I$ 为 $l\times n$ 独立实标准高斯密度，所用配对对两个变量都不取共轭。
$$
 F_u(m)=\int f(u,v)\,\exp\{\langle m,v\rangle-\langle m,m\rangle/2\}
                         \phi_I(v)\,dv .
$$
取 $u,w$ 独立，均为条件于 $\mathcal D$ 的 $k\times n$ 标准实高斯。另取独立实标准高斯 $g'$，使用规则
$$
 Q_f(Y)=\operatorname{Re}\mathbb E_{u,w,g'}
 F_u\!\left(\theta C(Y+i\sigma g'/\sqrt n)(u+iw)\right).
                                                                  \tag{3}
$$
期望只对辅助变量。任何 $\mathcal D$ 中的 $u,w$ 均使 $\|C(z)(u+iw)\|_F\le2K\sqrt n\|z\|$。由 $|F_u(m)|\le \|f\|_\infty \exp(\|\operatorname{Im}m\|_F^2/2)$ 与 (1)，对每个固定实 $Y$ 的该积分绝对收敛。例如用 $\|s+t\|^2\le2\|s\|^2+2\|t\|^2$，虚部中 $g'$ 的指数系数至多 $\theta^2\sigma^2 K^2\le1/8$。由 Borel 积分，所得规则可测。若 $f$ 有界但目标任意，仍可用同一规则，因为 (3) 对常数精确保留。

## 3. 证明

在真值 $X$ 处，条件分布 $V\mid U=u$ 由列均值 $Xu$、单列协方差 $R=I_l-XX^\top$ 给出。写
$$
 H_u(t)=\int \big(f(u,v)-a\big)\phi_R(v-Xu-t)\,dv .
$$
这里只在证明中使用 $H_u$。$\phi_R$ 对平移变量取全纯延拓，且
$$
 \|H_u(t)\|\le(\|f\|_\infty+\|a\|)
 \exp\{\tfrac12\|R^{-1/2}\operatorname{Im}t\|_F^2\}.
$$
取独立标准实 $k\times n$ 高斯 $b$。实变量卷积和上式的局部一致支配给出对每个复 $m$ 成立的恒等式
$$
 F_u(m)-a=\mathbb E_b H_u(Xb+m-Xu).
$$
实卷积对应 $R+XX^\top=I$。故把 $m$ 取为 (3) 的输入，右端的自变量为
$$
 X(b+iw)+e,\qquad
 e=\theta\sigma C(g+ig')(u+iw)/\sqrt n .
$$

对 (3) 的辅助平均及对 $b$ 的平均使用 Jensen。固定 $u,w,b$ 时，$e$ 是圆对称复高斯，协方差按 $\mathbb E ee^*$ 约定，在向量化空间中至多
$t I$，$t=8\theta^2\sigma^2 K^2$。取独立补噪 $\zeta$ 令 $e+\zeta$ 协方差为 $tI$，噪声允许依赖固定 $u,w$ 的设计。给定 $e$，对全纯 $H_u$ 有
$$
 H_u(h+e)=\mathbb E_\zeta H_u(h+e+\zeta).
$$
理由是圆对称噪声可先按共同相位在单位圆上平均，对每个固定复向量用一元全纯函数的圆平均性质。所需绝对可积性由上式的虚部估计和 $tI\preceq R$ 给出。Jensen 后的二阶矩也可先按非负量积分，再由下文得到有限上界。

记 $\xi$ 为协方差 $tI$ 的标准化圆复噪声。补齐后它的分布与 $u,w,b$ 无关。所以
$$
 \begin{aligned}
 \mathbb E_x\|Q_f-a\|^2
 &\le q^{-2}\mathbb E_{u,w,b,\xi}\mathbf 1_{\mathcal D}(u)
                   \mathbf 1_{\mathcal D}(w)
     \|H_u(X(b+iw)+\xi)\|^2\\
 &\le q^{-2}\mathbb E_{u,w,b,\xi}
     \|H_u(X(b+iw)+\xi)\|^2.                                    \tag{4}
 \end{aligned}
$$
这里右端 $u,w$ 均已恢复为无条件的标准高斯。去掉指示符只在补噪之后进行，提前去掉会使设计上界失效。$b+iw$ 是协方差 $2I$ 的圆复高斯，因而 $X(b+iw)+\xi$ 每列的协方差为 $2XX^\top+tI\preceq R$，正是 (1) 的用途。再次按同样的全纯平均补至 $R$。固定 $u$ 时，若 $z$ 是 $\mathbb E zz^*=I$ 的圆复高斯，则
$$
 \mathbb E_z\|H_u(R^{1/2}z)\|^2
 =\mathbb E_{V\mid u,X}\|f(u,V)-a\|^2 .                           \tag{5}
$$
将 $v=Xu+R^{1/2}v_0$ 代回密度，系数是 $f(u,Xu+R^{1/2}v_0)-a$ 的标准实 Hermite 系数。复单项式的平方范数为多重阶乘，与实 Hermite 展开一致。展开可先对实 Hermite 有限和进行，再用 $L^2$ 完备性和固定复点密度的 Cauchy 界取极限。这同样处理 (4) 中可能达到协方差等号的情形。积分 $u$ 即得 (2)。

## 4. 使用范围

若 $C_h=(V_h)_{L,H}$，$L$ 为全部行费用至多 $cn$ 的点，$H$ 为其余点，则 $\sum_h C_h C_h^\top\preceq cn I$ 且系数为 Frobenius 收缩，$C(x)$ 的算子范数至多 $r$。对固定 $K_0$，只要 $d\le n^{K_0}$ 且 $n$ 充分大，矩形矩界给出固定 $K$ 和 $q\ge1/2$。因此上式允许 $|H|$ 明显超过 $n$。若还满足 $d r^2=O(n^3)$，则 $|H|\lesssim d/n=O(n^2/r^2)$。高主块用 [v15 逆向拼接](reverse-review.md) 第 3 节，平方和行界只需把 $p$ 换成 $|H|$，低主块用相同证明中的小负载部分即可。三个块的实验先取固定小倍数，再各自补标准噪声到整体维数，逐列相加除以 $\sqrt3$，已知协方差中心最后一次性加回。每次条件替换对其余固定输入保持同一常数。由此得到这一范围内的逆向比较，未在这里给出正向证明。

本引理是有界规则在平方风险意义下的转移，未构造将平移样本送到跨块真实分布的随机核，也没有声称两种实验在总变差下等价。
