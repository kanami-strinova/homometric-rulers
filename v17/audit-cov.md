# v16 混合先验定理的真实协方差上界复核

独立复算对象为 [v16 混合先验稿第 5 节](https://github.com/kanami-strinova/homometric-rulers/blob/2e83a341f5a9d891866bc039aa247043a223ed57/v16/trial-mixture.md)。这是一次独立的 Codex 复核，未做完整形式化验证。

**结论。** 在给定主稿第 2 节重数表和第 4 节的平移上界后，第 5 节能推出所需的真实实验上界。没有发现改变结论的错误。建议补明单位点反演为何在仿射常数不正定时仍可定义。下文给出不用高阶高斯矩界、无穷 Taylor 截断、有限先验逼近的证明。它只证明这个例子所需的逐先验比较，不主张把一般对数缺口消掉。

## 1. 定位审查与两个容易跳过的步骤

核对版本为 Git 提交 2e83a341f5a9d891866bc039aa247043a223ed57，相关文件均在公开版本树中，包括[正向比较稿](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/fwd-info.md)、[后验复制稿](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/rev-info.md)、[复设计与反演](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v14/audit-kernel.md)和[全锥延拓](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v14/universal-A.md)。v14 的后两份与 v15 标签的对应文件相同。没有发现这条证明需要未公开的项目文件。

1. 正向比较第 4 节把已知仿射常数从单位矩阵换成了 $M_0=I+\varepsilon(I-U)$。此时单位点未必是 $x=0$ 的协方差，甚至未必属于仿射模型。不能把原来以 $x=0$ 为参数的说法直接沿用。第 5 节的核空间论证补齐此处，所需代价只在真实协方差上估算。
2. v16 先做有限先验比较、保留坏事件余项，再移到连续先验的顺序正确。对固定的 $j$，把最小特征值小于 $1/k$ 的部分移到中心，再对其余点作有限量化，得到 $X_k\to X$ 几乎处处。中心正定，原先验也几乎处处正定。条件观测律连续，条件全变差积分趋零。若目标向量的范数上界为 $R$，只考虑范数不超过 $R$ 的决策，则风险之差一致地至多
$$
 4R\,\mathbb E\|\tau(X_k)-\tau(X)\|+
 4R^2\mathbb E\,{\rm TV}(P_{X_k},P_X).
$$
这里 $P_x$ 是观测给定 $x$ 的分布。两个实验都适用，所以最优风险也收敛。不需要量化先验保持对数凹。下文还提供可直接适用于非离散先验的论证。

## 2. 一个足够的逐先验引理

用 $I$ 表示主稿的例外带 $D$，$E=I^c$。为避免混淆，下文仅以 $I_p$ 表示单位矩阵。设观测为 $n$ 个独立 $N(0,\Sigma(x))$ 向量，$\Sigma(x)=I_p+A(x)$，其中
$$
 A(x)=\sum_{s=0}^{d-1}x_s V_s,\quad
 V_s=\frac{(\mathbf1_{|u-v|=s})_{u,v\in S}}{\sqrt{c_s}},\quad
 c_s=(2-\mathbf1_{s=0})m_s.
$$
各 $V_s$ 在 Frobenius 内积中正交归一。全矩阵位移的算子范数至多一，所以 $\|A(x)\|\le1$、$\|\Sigma(x)\|\le2$，$\sum_s x_s^2/c_s\le1$。定义对角损失 $W=\operatorname{diag}(w'_s)$，$w'_s=\min((d-s)/m_s,d/\rho)$，$w_*=\|W\|$，于是 $\|x\|_W^2\le 2d$。只用以下两个条件，
$$
 w'_s\ge w_*/12\quad (s\in I),\qquad
 (1+S_0)\log(4dn)=o(n),\qquad S_0=\sum_{s\in E}1/m_s.
$$
主稿中 $\rho=j^3$，带内 $d-s\ge d/4$、$m_s\le 3\rho$，并且 $S_0\lesssim j^2\log^7 j+\log j$，故两个条件成立。这里 $\Gamma=12$ 的下界依赖未将带内权重压至更低水平。

对充分大 $j$、任意合法先验 $\pi$，有
$$
 B_{{\rm cov},W}(\pi)\le 2 B_{{\rm shift}(\sigma),W}(\pi)+16d(4dn)^{-4},
 \qquad \sigma=10^6.                                              \tag{A}
$$
噪声参数取夸大的固定值仅为方便核对，不能用于实际样本量预测。平移观测定义为 $X+\sigma g/\sqrt n$。

## 3. 先导估计与条件比较

取 $m=\lfloor n/4\rfloor$、$k=n-2m$。第一批 $m$ 个样本得到原始二阶矩 $\widehat\Sigma$，令
$$
 \widehat x_s=\langle V_s,\widehat\Sigma-I_p\rangle,\qquad U=A_E(\widehat x).
$$
下标 $I,E$ 表示只取对应坐标。均匀于所有真值，
$$
 \Pr_x\{\|U-A_E(x)\|>1\}\le (4dn)^{-4}.                             \tag{B}
$$
事实上，左边矩阵是 Toeplitz 矩阵的压缩，范数受以下符号的上确界控制，
$$
 p(\theta)=\sum_{s\in E}\frac{\widehat x_s-x_s}{\sqrt{c_s}}
                     (2-\mathbf1_{s=0})\cos(s\theta).
$$
对固定角度，这就是 $m$ 个高斯二次型的中心化均值，对应白化后矩阵 $J$ 的平方 Frobenius 范数至多 $8S_0$。由对角化，$2|u|\|J\|\le1/2$ 时
$$
 \log\mathbb E\exp\{u(g^\top Jg-\operatorname{tr}J)\}\le 2u^2\|J\|_F^2.
$$
取 $u=\pm[128(1+S_0)]^{-1}$ 得 $\Pr(|p(\theta)|>1/2)\le2\exp(-c m/(1+S_0))$。每个 Fourier 系数模至多 $\|p\|_\infty$，故 $\|p'\|_\infty\le d^2\|p\|_\infty$。在 $\lceil4\pi d^2\rceil$ 个等距点取并集即得 (B)。

令侧信息为 $S'=(U,Y_1,\ldots,Y_m)$，其中 $Y_i$ 是第二批观测。最后 $k$ 个样本为 $P$。与之比较的辅助试验 $Q$ 给定 $x,S'$ 后只需提供
$$
 Y_I^{\rm sh}=x_I+\sigma g_I/\sqrt n,\qquad
 Z_i\sim N(0,J_x),\quad J_x=I_p-\varepsilon\Pi(A_I(x)+U),\quad
 \varepsilon=10^{-4},
$$
其间条件独立，$\Pi$ 为到算子范数不超过二的实对称矩阵球的 Frobenius 投影。因 $J_x\succeq3I_p/4$，高斯熵公式和投影不扩张给
$$
 D(Q_{x,S'}\Vert Q_{x',S'})
 \le\left(\frac n{2\sigma^2}+m\varepsilon^2\right)\|x_I-x'_I\|_2^2
 \le\frac{c_0 k}{8w_*}\|x-x'\|_W^2,\qquad c_0=10^{-5}.               \tag{C}
$$
最后一步用 $k\ge n/2$ 和带内权重下界。界对坏先导也成立。

为独立核对换测度，写 $\widehat\Sigma_P$ 为最后 $k$ 个样本的二阶矩。对固定决策 $a,b$ 记 $L_x=\|a-x\|_W^2-\|b-x\|_W^2$，以
$$
 H=A(W(a-b)/w_*),\quad H^\sharp=\operatorname{clip}_{[-128,128]}H,\qquad
 \widehat L=\|a\|_W^2-\|b\|_W^2-2w_*\langle H^\sharp,\widehat\Sigma_P-I_p\rangle
$$
估计 $L_x$，截断作用于特征值。因为 $\|H\|_F^2\le\|a-b\|_W^2/w_*$，截断偏差绝对值至多 $2w_*\|H\|_F^2/128$。前述二次型上界可取 $u=-2c_0$，因为对应的白化矩阵算子范数至多 $256$，Frobenius 范数至多 $2\|H\|_F$。故
$$
 \mathbb E\exp\{(c_0 k/w_*)[\widehat L-L_x-\|a-b\|_W^2/16]\}\le1.
$$

给定 $S',P$ 复制两个独立后验 $X,X'$，从它们各自的 $Q$ 通道独立取样并使用同一有界决策，结果为 $a,b$。令 $B$ 为观察 $S',P$ 的贝叶斯风险，$R_a,R_b$ 为相对 $X$ 的风险。条件交换性给 $\mathbb E\widehat L=0$，条件独立给 $R_b\ge B$。若把 $b$ 的通道也改用 $X$，给定 $X,S'$ 时两决策与 $P$ 独立，因而可用上式。两联合分布的相对熵由 (C) 控制，且 $\mathbb E\|X-X'\|_W^2=2B$。熵变分不等式给
$$
 R_b-R_a\le\frac1{16}\mathbb E\|a-b\|_W^2+\frac14 B
       \le\frac18(R_a+R_b)+\frac14 R_b.
$$
整理得 $B_{{\rm cov},W}\le B\le9R_a/5$。只使用有限维随机变量的正则条件分布，没有要求先验离散。

在 (B) 的好事件上，$\Pi$ 无作用。给定 $X,U$ 后，$R_i=Z_i+\sqrt\varepsilon Y_i$ 为独立同分布高斯，且与 $Y_I^{\rm sh}$ 独立。它们的协方差为
$$
 M=M_0+\varepsilon A_E(X),\qquad
 M_0=I_p+\varepsilon(I_p-U),\qquad
 0\prec M\preceq 2I_p .
$$
此处须把 $Y_i$ 的随机性积分进去，不能再固定第二批数据。$M_0$ 只作为已知仿射常数。

## 4. 带外复设计的初等检验

设 $\ell=\lfloor m/2\rfloor$。用矩阵 $G$ 的 $\ell$ 个标准复高斯列作积分变量，各实、虚部方差 $1/2$。记 $\mathcal L_G z=A_E(z)G$，输入只含带外坐标。则以概率至少 $1/2$ 有
$$
 \mathcal H=\{\mathcal L_G^*\mathcal L_G\succeq \ell I/2\}.
$$
为证此式，在单列情形写 $L_g=\sum_i g_i T_i$，$T_i z=A_E(z)e_i$。由归一化，
$$
 \sum_iT_i^*T_i=I,\qquad
 \Big\|\sum_i T_iT_i^*\Big\|=\Big\|\sum_{s\in E}V_s^2\Big\|\le b=1+4S_0.
$$
记 $Z=L_g^*L_g$，复高斯二次、四次配对给
$$
 \mathbb E Z=I,\qquad
 \mathbb E Z^2=I+\sum_i T_i^*\Big(\sum_j T_jT_j^*\Big)T_i\preceq 2bI.
$$
指数负半轴二次上界给 $\mathbb E e^{-tZ}\preceq e^{-t+t^2b}I$。由 Golden–Thompson 逐列条件化，再取 $t=1/(4b)$，有
$\Pr(\mathcal H^c)\le d e^{-\ell/(16b)}=o(1)$。这里直接用第 2 节的 $S_0$ 条件。空带外集可略去后续反演。

## 5. 仿射常数不正定时的反演

写 $\mathcal B_G C=CG$，在 $\mathcal H$ 上取左逆 $L_G=(\mathcal L_G^*\mathcal L_G)^{-1}\mathcal L_G^*$，$\|L_G\|^2\le2/\ell$。对实系数多项式 $P$ 作全纯代入，定义实对称矩阵空间上的多项式
$$
 \widetilde P(N)=
 \mathbb E_G[P(\varepsilon^{-1} L_G((N-M_0)G))\mid\mathcal H].
$$
各系数可积且因共轭对称为实数。记 $p_r$ 为多项式的 $r$ 阶导数除以 $r!$。在真值 $M$ 上，逐个好 $G$ 的输入都是 $x_E$，因此 $\widetilde P(M)=P(x_E)$。

对 $2\ell$ 份独立标准实高斯，令 $U_r$ 为协方差从单位点增至 $I_p+C$ 时似然比的 $r$ 次齐次展开系数，作用于对称矩阵空间的第 $r$ 个对称张量幂。令 $K_r=U_r^*U_r$。在零点附近，高斯积分给
$$
 \langle \Lambda(C),\Lambda(D)\rangle_{L^2}
  =\det(I_p-CD)^{-\ell}
  =\mathbb E_G\exp\langle CG,DG\rangle_F .
$$
这里复内积第一槽共轭，第二个等号可先对 Hermitian 参数求复高斯积分再解析延拓。似然比在该邻域可在 $L^2$ 中逐阶求导，由有足够小二次指数的高斯包络控制。比较齐次系数再极化，不同次数正交，且对任意实对称张量 $u$，
$$
 \mathbb E_G\|\mathcal B_G^{\otimes r}u\|^2=r!\langle u,K_r u\rangle.
$$

**关键补充。** 对任意基点 $N$，若 $u\in\ker K_r$，则 $\mathcal B_G^{\otimes r}u=0$ 几乎处处。对 $\widetilde P$ 求导后，收缩 $u$ 总会先作用这一张量映射，故 $\widetilde p_r(N)\perp\ker K_r$。这包括 $N=I_p$，即使 $I_p$ 不是仿射模型内的一点。因而在单位点用伪逆反演始终合法。在真实点再由 Cauchy 不等式得
$$
 |\langle\widetilde p_r(M),u\rangle|^2
 \le 2[2/(\ell\varepsilon^2)]^r\|p_r(x_E)\|^2 r!\langle u,K_r u\rangle.
$$
取 $J(C)=M^{1/2}CM^{1/2}$，则 $\|J\|\le2$。由 $\det(I_p-J(C)D)=\det(I_p-CJ(D))$ 逐阶得 $J^{\otimes r}$ 与 $K_r$ 及其伪逆交换。于是 $v_r=J^{\otimes r}\widetilde p_r(M)$ 仍在值域内，
$$
 \langle v_r,K_r^\dagger v_r\rangle
 \le 2[8/(\ell\varepsilon^2)]^r r!\|p_r(x_E)\|^2.
$$

以 $M$ 白化 $2\ell$ 个样本，取 $\widetilde P(M)+\sum_{r\ge1}U_r K_r^\dagger v_r$。和是有限的。对任意邻近协方差，其期望由似然展开等于同一个 $\widetilde P$，两侧均为协方差的多项式，故在整个正定锥相等。在单位点也能用同一程序构造统计量。它们都是散布矩阵的多项式。二者之差对整个正定锥均值为零，因而它乘以单位点散布矩阵分布所得有限符号测度在零附近 Laplace 变换恒为零。由唯一性，两统计量几乎处处相同，即使散布矩阵秩不足。正定高斯样本律互相绝对连续，故实际仅用单位点规则 $\widehat P$。在真实协方差下有
$$
 \mathbb E\widehat P=P(x_E),\qquad
 \operatorname{Var}\widehat P
 \le 2\sum_{r\ge1} [8/(\ell\varepsilon^2)]^r r!\|p_r(x_E)\|^2.          \tag{D}
$$
这里复设计仅用于确定多项式系数。对给定次数，单位点规则关于多项式系数是固定线性映射，因而关于 $U$ 可测。

## 6. 只需多项式的均方稠密性

给定整张表上的任意多项式平移决策 $f$，固定 $Y_I^{\rm sh}=y$，对每个输出坐标令
$$
 P_y(z)=\mathbb E_{g_E}\,f(y,z+\tau g_E),\qquad
 \tau=\sigma/\sqrt n .
$$
这是有限次多项式。正交 Hermite 展开和高斯分部积分给
$$
 \operatorname{Var}_{g_E} f(y,x_E+\tau g_E)
   =\sum_{r\ge1}\tau^{2r}r!\|(p_y)_r(x_E)\|^2.
$$
按多重指标 $\alpha$，右侧次数 $r$ 的每项系数为 $\tau^{2r}/\alpha!$ 乘以 $\partial^\alpha P_y$ 的平方，故归一化无额外维数因子。由于 $\ell\ge n/16$ 且 $16/(\ell\varepsilon^2)\le\tau^2$，式 (D) 对各坐标的方差之和不超过对应平移方差，均值完全相同。选择这条规则后将输出投影到 $\|a\|_W^2\le2d$，不会增加真值处的损失。好事件上给定 $x,U$ 后，对 $y$ 积分即得平移风险上界。坏事件上的投影后损失至多 $8d$。全程不需要知道哪次先导失败。

对固定的原先验，整张平移观测的边际律 $\mu$ 有任意实线性方向的指数矩，因为 $X$ 有界。多项式在 $L^2(\mu)$ 稠密。事实上，若 $a\in L^2(\mu)$ 与所有多项式正交，则 $a\,d\mu$ 的 Laplace 变换由 Cauchy 不等式可整延拓，在零点所有导数为零，故 $a=0$ 几乎处处。取逐坐标多项式逼近平移后验均值，对于每个这样的多项式先执行 (D) 再投影。令平移风险趋于贝叶斯风险，结合第 3 节 $9/5$ 的比较即得 (A)。这里选择多项式只依赖已知先验，适合逐先验结论。它本身没有断言可选择同一个多项式同时逼近所有先验。

## 7. 应用于 v16

带内 $w'_s=w_s$，所以式 (A) 控制全部带内风险。带外直接估计 $\widehat x_s$，每个坐标的方差不超过 $2\|\Sigma\|^2/n\le8/n$，带外损失之和至多 $8dS_0/n$。带内外可以共用数据。于是
$$
 B_{\rm cov}(\pi)\le 2B_{{\rm shift}(10^6)}(\pi)+16d(4dn)^{-4}+8dS_0/n .
$$
因为 $S_0/n=o(1/L)$，两个余项均可吸收于 $d/\sqrt L$。因此主稿第 4 节对给定先验的平移上界足以推出真实实验上界，同样适用于附稿的相对熵推广。强结论的适用对象仍然是特定重数表。这次审查没有重新证明该表的几何构造、选频原理或其创新性。

**建议的文字小修。** v16 主稿开头仍称逐先验比较为本地 v15 后稿，现在已随 v16 公开。第 5 节可将“对任意固定先验有某个固定的噪声”明确写成“存在同一个绝对常数 $\sigma_*$，对所有先验成立”，并补上第 5 节所示的核空间消去理由，避免混淆仿射原点与单位协方差。
