# 复权重与截断积分给出的反向实验比较

2026 年 12 月 17 日。v13 发布后的研究草案。沿用 [似然核稿](kernel.md) 的记号。证明中统计量通常计算成本很高，只用于给出极小极大风险的存在性比较。所有辅助复高斯采用 $\mathbb E|g_j|^2=1$ 的约定。

## 1. 定理

取 $T_0=I_d$，$0<r\le1$。写 $p=|S|$，$m=\lfloor n/2\rfloor$，$a=\min(1,\sqrt{m/p})$（不是中心的相邻相关系数）。设 $2\le n\le 4p$，
$$
 m a^2 \ge C_0\ell\log^6(4d),\qquad
 \ell=\|\textstyle\sum_h V_h^2\|_{\rm op}.                          \tag{1}
$$
对足够大的绝对常数 $\sigma$，
$$
 \boxed{\mathcal M_S\lesssim \mathcal G_\sigma.}                    \tag{2}
$$
反向按 [似然核稿](kernel.md) 成立。因而若两把完整同差尺均满足 (1)，则其风险比双向有界。$n>4p$ 时可直接使用此前的 [满秩结果](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/transfer/full_rank.md)。样本条件在 $p\asymp j^6,n=j^5,d=j^8$ 时允许 $\ell=O(j^{4-\epsilon})$。未证明所有尺都满足该条件。

把相邻两份实观测按 $(Y^{(1)}+iY^{(2)})/\sqrt2$ 合为一个复向量，得到 $m$ 个独立 $Y_i\sim\mathcal{CN}(0,\Sigma)$，$\Sigma=I_p+D(x)\preceq2I_p$。取权重 $w_i$ 满足
$$
 \sum w_i=1,\quad \sum w_i^k=0\quad(2\le k\le m),\quad
 \max |w_i|\le C/m .
$$
定义可观测的复向量 $\widehat x_h=\sum_i w_i\operatorname{tr}[V_h(Y_iY_i^*-I_p)]$，$Z=\widehat x-x$。下文用到 [权重与噪声引理](weights.md)，在 (1) 下任给小常数 $\delta>0$，增大 $C_0$ 可得
$$
 \mathcal E=\{\|D(Z)\|_{\rm op}\le\delta a/\log(4d)\},\qquad
 \Pr(\mathcal E^c)\lesssim1/n.                                    \tag{3}
$$
好事件只用于分析，不供估计器判断。

## 2. 要证的算子不等式

令 $\nu$ 是 $t\sim\mathcal{CN}(0,I_d/m)$ 的分布。以 $P$ 表示给定真值的原数据分布。对绝对小常数 $c>0$ 定义
$$
 (T^*q)(t)=\mathbb E_P[q\,\mathbf1_\mathcal E\exp(cm\,t^* Z)] .
$$
我们要证 $\|T^*\|_{L^2(P)\to L^2(\nu)}\le C$，与 $d,p,n$ 无关。由 [平移截断引理](tilt.md)，只需证输出限制到
$$
 U=\{t:\|D(t)\|_{\rm op}\le\epsilon a\}                              \tag{4}
$$
的范数有界，其中 $\epsilon>0$ 为固定小数，$\delta$ 充分小。该引理用到接近最大范数的函数在高斯平移下的线性尾界，不对所有解析函数强行截断。在 $U$ 上可直接把 $\mathbf1_\mathcal E$ 去掉求上界，因为带指示的算子是无指示算子和输入端正交投影的复合。

记 $L_t=\exp(cm\,t^\top Z)$。因 $U$ 共轭不变，所需的是核 $\mathbb E[L_t\overline{L_s}]$ 在 $L^2(\nu|_U)$ 的算子范数，测度限制不归一化。设
$$
 A_i(t)=cm w_i\,\Sigma^{1/2}D(t)\Sigma^{1/2},\quad
 B_i(t)=A_i(t)(I-A_i(t))^{-1},\qquad
 b(t)=\exp\sum_i\{-\operatorname{tr}A_i(t)-\log\det(I-A_i(t))\}.
$$
使用零点连续的对数分支。$U$ 上 $\|A_i(t)\|\le Cc\epsilon a<1/8$。展开对数，次数 $2,\ldots,m$ 因权重相消，$|\log b(t)|\le mp\sum_{k>m}(Cc\epsilon)^k/k=O(1)$。此处用到 $m\gg\log(4d)$。由标准复高斯积分，
$$
 \mathbb E[L_t\overline{L_s}]
 = b(t)\overline{b(s)}
   \prod_i\det(I-B_i(s)^*B_i(t))^{-1}
 = b(t)\overline{b(s)}\,
    \mathbb E_G e^{\langle\Phi_G(s),\Phi_G(t)\rangle_F},               \tag{5}
$$
其中 $G$ 有 $m$ 个独立标准复高斯列 $g_i$，$\Phi_G(t)$ 的第 $i$ 列为 $B_i(t)g_i$。中间分解来自
$(I-A_i(s)^*)(I-B_i(s)^*B_i(t))(I-A_i(t))=I-A_i(t)-A_i(s)^*$，
无需两矩阵交换。核在固定维数的截断区域有界，且积分可交换。乘子 $b$ 只带来绝对常数。

## 3. 复布朗运动与解析映射

记 $U_2=\{t:\|D(t)\|_{\rm op}\le 2\epsilon a\}$。若 $\Psi$ 是在 $U_2$ 邻域全纯的向量映射，$\Psi(0)=0$ 且在 $U_2$ 上 $\|\Psi'(t)\|_{\rm op}\le\sqrt m$，则
$$
 \int_U |f(\Psi(t))|^2d\nu(t)\le 2\mathbb E |f(g)|^2                 \tag{6}
$$
对任意全纯多项式 $f$ 成立，$g$ 是与 $\Psi$ 输出同维的标准复高斯向量。等价地，核 $\exp\langle\Psi(s),\Psi(t)\rangle$ 在 $L^2(\nu|_U)$ 上的范数至多二。后一断言可将标准正交单项式 $z^\lambda/\sqrt{\lambda!}$ 的核逐阶相加求得。

取复布朗运动 $W_t$（时间变量临时也用 $t$），$W_1\sim\nu$，在首次到达 $U_2$ 边界或时间一停止，记停时为 $\xi$。则 $M_t=\Psi(W_{t\wedge\xi})$ 是连续复鞅。由全纯性，$d[M,M^\top]=0$，且 $d[M,M^*]/dt\preceq I$。以独立标准复布朗运动积分补足后一个括号到 $I$，被积矩阵取缺量的正半定平方根。所得鞅的实、虚坐标括号均为 $I/2$，交叉括号为零，故在时间一为标准复高斯。条件于原布朗路径，补足项是均值零的圆对称复高斯，故 $f(M_1)$ 正是补足后 $f$ 的条件期望。Jensen 给 $\mathbb E|f(M_1)|^2\le\mathbb E|f(g)|^2$。

给定 $W_1=z\in U$，路径是线性线段 $t z$ 加独立布朗桥。桥与 $\widetilde W_t-t\widetilde W_1$ 同分布，其经 $D$ 后的最大范数至多 $2\sup_t\|D(\widetilde W_t)\|$。后者平方期望由 Doob 及末时矩阵高斯界控制为 $O(\ell\log(4d)/m)$。由 (1)，桥留在半径 $\epsilon a$ 内的概率至少一半。因而在 $U$ 内每个末值上，至少一半条件概率可保留 $M_1=\Psi(z)$。这就得到 (6)。

## 4. 对随机映射应用 (6)

设 $\mathcal D$ 为同时满足以下两式的矩阵集合，$C_1$ 为足够大的常数，
$$
 \|G\|_{\rm op}\le C_1(\sqrt p+\sqrt m),\qquad
 \sup_{\|u\|\le1}\|\Sigma^{1/2}D(u)\Sigma^{1/2}G\|_F\le C_1\sqrt m .
$$
由通常的复高斯矩阵范数界及 [似然核稿第 1 节](kernel.md) 的证明，$\Pr(G\in\mathcal D)\ge1/2$。第二式取 $B_h=\Sigma^{1/2}V_h\Sigma^{1/2}/2$，满足该稿两项上界，其失败率可由选取常数压到 $1/4$。令 $G_0$ 为到此闭凸集的投影，$R=G-G_0$。

对 $\|u\|_2=1$，记 $J(u)=\Sigma^{1/2}D(u)\Sigma^{1/2}$，$\|J(u)\|_F\le 2$。在 $U_2$ 上，$Q_i=(I-A_i(t))^{-1}$ 一致有界。微分
$$
 \partial_u B_i(t)=cm w_i\, Q_i J(u)Q_i .
$$
右侧的 $Q_i$ 展成几何级数。对第零项，利用好集合第二式。对 $k\ge1$，将随列变化的标量 $(cm w_i)^k$ 提取为右侧对角矩阵，得到
$$
 \|[J(u) A_i(t)^k (G_0)_i]_i\|_F
 \le (Cc\epsilon a)^k\|J(u)\|_F\|G_0\|_{\rm op}.
$$
这里方括号表示按列拼接，$(G_0)_i$ 为一列。于是
$$
 \|\partial_u\Phi_{G_0}(t)\|_F
 \le C c(\sqrt m+c\epsilon a(\sqrt p+\sqrt m))\le C'c\sqrt m .
$$
取 $c$ 充分小，$\Psi=\sqrt2\Phi_{G_0}$ 满足 (6)。坏的余量满足
$\sup_{t\in U}\|\Phi_R(t)\|_F\le Cc\epsilon\|R\|_F$。
如同似然核稿式 (5)，按正定核的偏序，
$$
 e^{\langle\Phi_G(s),\Phi_G(t)\rangle}
 \preceq e^{2\langle\Phi_{G_0}(s),\Phi_{G_0}(t)\rangle}
          e^{2\langle\Phi_R(s),\Phi_R(t)\rangle}.
$$
第一因子的算子范数至多二。第二因子的对角至多 $\exp(C c^2\epsilon^2\|R\|_F^2)$，由高斯距离集中，其期望有绝对上界。正定核的逐点乘积界及 (5) 得到所需的局部算子界，故 $\|T^*\|\le C$。

## 5. 实际决策规则与风险

取平移试验的有界规则 $f$，可预先按 Frobenius 距离投影到闭参数球，风险至多 $2\mathcal G_\sigma$。令 $F$ 为 $f$ 与方差 $\sigma^2/n$ 实高斯密度卷积的全纯延拓。记 $T_0(x)=I_d+E(x)$。对每个真值定义仅供分析的
$H_x(z)=F(x+z)-T_0(x)$。实高斯平移似然的 Hermite 展开给
$$
 H_x(z)=\sum_\lambda b_\lambda
 \frac{(\sqrt n\,z/\sigma)^\lambda}{\sqrt{\lambda!}},\qquad
 \sum_\lambda\|b_\lambda\|^2\le 2\mathcal G_\sigma.
$$
具体地，$b_\lambda$ 是 $f(x+\sigma g/\sqrt n)-T_0(x)$ 的标准正交 Hermite 系数。因 $\sigma^2\ge n/(m c^2)$ 可通过固定 $\sigma$ 达成，复单项式正交性给
$\int\|H_x(t/c)\|^2d\nu(t)\le2\mathcal G_\sigma$。复高斯空间的再生公式为
$$
 H_x(Z)=\int e^{cm\,t^* Z}H_x(t/c)\,d\nu(t).
$$
由 $T^*$ 的范数界和对偶性，
$\mathbb E[\mathbf1_\mathcal E\|H_x(Z)\|^2]\lesssim\mathcal G_\sigma$。此处若按共轭线性伴随记号，取输入或输出的复共轭即可，范数不变。逐输出坐标求和不支付维数因子。

实际规则只需计算 $F(\widehat x)$ 的实部，再投影回闭参数球。它不依赖真值、不检查 $\mathcal E$。好事件的平方误差已控制，余下贡献至多 $4dr^2\Pr(\mathcal E^c)$。为吸收该项，平移试验有 $\mathcal G_\sigma\gtrsim d\min(r^2,1/n)$。事实上取阶数 $d$ 的离散 Fourier 正交基，在频率 $i,-i$ 的每个共轭类上用共同的独立符号乘 $\lambda=c_3\min(r,1/\sqrt n)$ 作扰动特征值。所得实对称循环矩阵也是 Toeplitz，投影块彼此 Frobenius 正交，秩一或二。单块翻转使平移均值改变的平方范数等于观测子矩阵改变量的 Frobenius 平方，至多 $8\lambda^2$。相邻高斯平移相对熵足够小，沿各块的正交投影分别作符号检验，求和即得下界。由 (3) 和 $r\le1$，余项被吸收，得 (2)。

### 结论的边界

这一证明的关键在于只在真值处分析随机误差 $Z$，最后却用一个不依赖真值的全纯函数。未用到全正定锥上的任意阶无偏性。若重复次数相对某些点的负载过小，(1) 不能保证复扰动集中，也不能直接使用上述两向比较。现有证明不声称全部同差表均满足样本条件。
