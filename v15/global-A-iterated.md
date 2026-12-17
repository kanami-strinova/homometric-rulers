# 用有限次移动中心进一步降低正向门槛

**新推导，待独立复核。** 设 $K<\infty$、$0<\varepsilon<1$ 固定。若
$$
 d\le K n^{3-\varepsilon},
$$
则 [正向复核稿](audit-global-A.md) (A1) 仍成立，常数可依赖 $K,\varepsilon$。特别是 $d=j^8,n=j^3$ 可取 $\varepsilon=1/3$，从而在这个检验点上正向结论对全部尺成立。这里不证明反向比较。

原复核稿的矩形设计与特殊列分离在这个范围内不变。只需替换其第 4 节的高块转移。关键区别在于，预备样本只负责控制算子范数。一组或多组额外的辅助高斯设计逐次减少中心的 Frobenius 误差。设计由证明中的全锥延拓使用，不作为可观测数据。

## 1. 高块模型和样本

记 $p_0=|H|\le C n^{2-\varepsilon}$，$Z=D(x)_{HH}$，$C=(T_0)_{HH}$，真协方差为 $C+Z\succ0$，$\|C+Z\|\le3$，$\|Z\|\le1$。令
$$
 P=\{h:m_h(H)>n\}.
$$
对 $h\in P$ 取局部 Frobenius 归一化的实对称滞后矩阵 $B_h$，令 $\mathcal E=\operatorname{span}_{\mathbb C}\{B_h:h\in P\}$，$\Pi$ 为从所有复矩阵到 $\mathcal E$ 的复线性正交投影。注意这里的门槛取 $n$，对 $r\le1$ 已经足够。完整位移第一列给
$$
 \|Z-\Pi Z\|_F^2\le 2n,\qquad
 b:=\max(1,\|\textstyle\sum_{h\in P}B_h^2\|)
 \le\max(1,p_0/n)\le C n^{1-\varepsilon}. \tag{1}
$$
第二式用局部重数而非原尺重数。对任意 $S$ 有 $\|\Pi S\|_F\le\|S\|_F$，不假定算子范数收缩。

本稿以 $a=\lceil(1-\varepsilon)/\varepsilon\rceil\ge1$ 表示固定迭代次数，原模型中的相邻对角参数已收入 $C$。保留 $2\lfloor n/5\rfloor$ 份原尺样本给低行设计。高块用 $N_0=\lfloor n/8\rfloor$ 份预备样本、$a$ 组各 $2m$ 份样本以及最后一组 $N_*= \lfloor n/3\rfloor$ 份样本，其中 $m=\lfloor n/(16a)\rfloor$。样本组全部互不相交，总数不超过 $n$。略去剩余样本。若 $P$ 为空，直接以 $W=0$ 在最后一组应用 [matrix-ball.md](matrix-ball.md) (1)。

## 2. 两个高斯估计

设 $G$ 为 $p_0\times m$ 标准复高斯矩阵，$B(z)=\sum z_hB_h$，$\mathcal L_G z=B(z)G$。下文 $m\asymp n$，常数依赖固定 $a$，实高斯和不同固定比例的列数也适用。取 $q=\lceil 8\log(4dn)\rceil$。有
$$
 \big(\mathbb E\|\mathcal L_G\|^{2q}\big)^{1/(2q)}\lesssim\sqrt n,\qquad
 \big(\mathbb E\|B(g)\|^{2q}\big)^{1/(2q)}
 \lesssim \sqrt b+q . \tag{2}
$$
第一条由 [v14 升降估计](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/audit-chaos.md) (1) 及 $\mathcal L_G^*\mathcal L_G=m I+(\mathcal L_G^*\mathcal L_G-m I)$，第二条由其 (8) 的矩界，复情形分实虚部。$q=O(\log n)$，$b+q^2=o(n)$。按该文 (2) 还可令 $\|\mathcal L_G\|\le2\sqrt m$ 的失败率为 $o(1)$。若 $S$ 为固定复矩阵，则 $\|\mathcal L_{S G}\|$ 的同阶矩范数至多乘 $\|S\|$。确实，$S G$ 是圆对称高斯，可补独立高斯到 $\|S\|G'$ 的分布，使用范数幂的凸性即可。

定义
$$
 E_G(S)=\Pi\big[S(GG^*/m-I)\big].
$$
对任意固定复矩阵 $S$，
$$
 \mathbb E\|E_G(S)\|_F^2\le (b/m)\|S\|_F^2,\qquad
 \big(\mathbb E\|E_G(S)\|^{2q}\big)^{1/(2q)}
 \lesssim \|S\|(\sqrt b+q)/\sqrt n. \tag{3}
$$
第一式逐坐标用标准复高斯二次型方差 $\|B_h^*S\|_F^2$，再对 $h$ 求和。第二式先用独立副本 $G'$ 和 Jensen 消去均值。将 $G,G'$ 正交旋转为独立标准复高斯 $U,V$，差 $GG^*-G'G'^*=UV^*+VU^*$。由三角不等式只须控制 $\Pi(SUV^*)/m$。固定 $U$，其投影坐标为 $\operatorname{tr}(V^* B_h S U)/m$，联合圆对称复高斯，协方差范数至多 $\|\mathcal L_{SU}\|^2/m^2$。补高斯后用 (2) 即得第二式。这里允许 $S$ 非实、非对称。

对 $N_0$ 份高块真实样本，记 $Y$ 为样本二阶矩减去 $C$ 后的 $\Pi$ 投影。则
$$
 \Pr\{\|Y-\Pi Z\|>1\}=O(1/n). \tag{4}
$$
同样取独立副本旋转，矩阵差写成 $D(UV^\top+VU^\top)D$，其中 $D=(C+Z)^{1/2}$，$\|D\|\le\sqrt3$，$U,V$ 为独立实标准矩阵。固定 $U$ 后单项 $\Pi(DUV^\top D)/N_0$ 的投影坐标协方差范数至多 $\|D\|^2\|\mathcal L_{D U}\|^2/N_0^2$。其转置项投影相同。于是误差的 $2q$ 阶矩范数为 $O((\sqrt b+q)/\sqrt n)=o(1)$，Markov 即得 (4)。

## 3. 预备修正和辅助中心

记 $Y'$ 为 $Y$ 到对称算子半径二球的 Frobenius 投影，设 $A=Y'-Y$。固定预备样本，在 (4) 的成功事件上，$Y+(Z-\Pi Z)$ 属于投影球，所以
$$
 \|A\|_F\le\sqrt{2n},\qquad W_\circ=A+\Pi Z,\qquad
 \|W_\circ\|\le3,\quad \|Z-W_\circ\|_F^2\le8n . \tag{5}
$$
$A$ 可计算，$W_\circ$ 只用于分析。此处不能擅自删去 $A$ 或把 $A$ 改为 $\Pi A$。遮掉部分滞后后算子范数可能变大。

取 $a$ 个独立辅助矩阵 $G_i$，均如第 2 节。对组间独立变化的任意环境协方差 $M_i$，定义
$$
 \mathcal R_i(U)=\Pi(UG_i^*)/m,\qquad
 W_0=0,\quad
 W_i=A+\Pi W_{i-1}+\mathcal R_i\!\big((M_i-C-W_{i-1})G_i\big).
 \tag{6}
$$
这是对所有 $M_i$ 联合仿射的映射。真实点 $M_i=C+Z$ 处有
$$
 W_i=W_\circ+E_{G_i}(Z-W_{i-1}). \tag{7}
$$
在可预先定义的设计事件
$$
 \mathcal D=\bigcap_{i=1}^a\{\|\mathcal L_{G_i}\|\le2\sqrt m\}
$$
上，$\|\mathcal R_i\|_{F\to F}\le2/\sqrt m$，且 $W_i$ 对更早 $M_j$ 的变分属于 $\mathcal E$。作用于 $\mathcal E$ 的递推变分算子 $T_i:V\mapsto V-\mathcal R_i(VG_i)$ 范数至多 $5$。故在 (6) 最后一步，
$$
 \partial_{M_i}W_a[V]=T_a\cdots T_{i+1}\mathcal R_i(VG_i),\qquad
 \|T_a\cdots T_{i+1}\mathcal R_i\|\le C_a/\sqrt n . \tag{8}
$$
事件 $\mathcal D$ 与真值无关，概率至少 $1/2$。实际延拓只对这个事件取条件平均。

### 3.1 真实点有一个大概率的近邻集合

令 $S_i=Z-W_{i-1}$，它在第 $i$ 步前已固定。存在概率至少 $1/2$ 的集合 $\mathcal B\subseteq\mathcal D$，其上每一步同时有
$$
 \|S_i\|\le5,\quad
 \|\mathcal L_{S_i G_i}\|\le C_a\sqrt m,\quad
 \|E_{G_i}(S_i)\|\le1,\quad
 \|E_{G_i}(S_i)\|_F^2\le C_a (b/m)\|S_i\|_F^2 . \tag{9}
$$
确实，$S_1=Z$，若上一步成功则 (5)、(7) 给 $\|S_i\|\le5$。依次条件于过去，用 (2)、(3) 及 Markov，选择常数使每步失败率至多 $1/(3a)$，再并入 $\mathcal D$。由 (5)、(7) 得
$$
 \|Z-W_i\|_F^2\le16n+C_a n^{-\varepsilon}\|Z-W_{i-1}\|_F^2.
$$
初值 $\|Z\|_F^2\le p_0\lesssim n^{2-\varepsilon}$。因此 $\mathcal B$ 上
$$
 \|Z-W_a\|\le5,\qquad \|Z-W_a\|_F^2\le C_a n ,
$$
因为 $2-(a+1)\varepsilon\le1$。例如 $d=j^8,n=j^3$ 时 $\varepsilon=1/3$，取两步即可。

### 3.2 设计平均不能删去坏点

$\mathcal B$ 依赖真值，不能作为定义统计量的条件。对 $G\in\mathcal D$ 和 $G^0\in\mathcal B$ 比较两个中心。先固定 $G_i$ 改变前一步输入，因 $W_{i-1}(G)-W_{i-1}(G^0)\in\mathcal E$，这部分由 $5\|W_{i-1}(G)-W_{i-1}(G^0)\|_F$ 控制。再令 $S_i^0=Z-W_{i-1}(G^0)$，利用
$$
 S_i^0(G_iG_i^*-G_i^0(G_i^0)^*)
 =S_i^0(G_i-G_i^0)G_i^*+
 S_i^0G_i^0(G_i-G_i^0)^* .
$$
投影并除以 $m$ 后，第一项用 $\mathcal D$ 上的 $\|\mathcal L_{G_i}\|$ 和 $\|S_i^0\|\le5$。第二项用 (9) 的 $\|\mathcal L_{S_i^0G_i^0}\|$，通过对投影坐标与单位 $z$ 的配对取上确界即可。两项合计至多 $C_a\|G_i-G_i^0\|_F/\sqrt n$。迭代得
$$
 \|W_a(G)-W_a(G^0)\|_F\le C_a\|G-G^0\|_F/\sqrt n .
$$
记 $K_0=\{X:\|X\|\le5,\ \|X\|_F^2\le C_a n\}$，$D_G=\operatorname{dist}_F(Z-W_a(G),K_0)$。标准复高斯到一个概率至少 $1/2$ 的集合的距离满足 $\Pr\{\operatorname{dist}(G,\mathcal B)>u\}\le e^{-u^2}$。这是与 [v14 似然核第 2 节](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) 相同的高斯等周不等式，不要求该集合凸。故存在充分小的固定 $\beta>0$ 使
$$
 \mathbb E_{G\mid\mathcal D}\exp(\beta n D_G^2)\le C_a. \tag{10}
$$
式 (10) 控制全部已选设计，含 $\mathcal D\setminus\mathcal B$。

## 4. 混合导数界允许中心偏出

记 $U=L_J/\sqrt2$ 为读取映射的收缩版本。对以 $U(Z)+\sigma g/\sqrt n$ 为输入的有界规则 $f$，设
$$
 F(V)=\mathbb E f(U(\operatorname{sym}V)+\sigma g/\sqrt n)
$$
并取高斯平滑的整延拓。写 $D^2=\mathbb E\|f(U(Z)+\sigma g/\sqrt n)-v\|^2$，则 $\sqrt{k!}\|F_k(Z)\|\le D(\sqrt n/\sigma)^k$，$k\ge1$。以 $P(W,Z)$ 表示 [移动中心稿](shape-mixed.md) (M1) 中行数不超过 $m_*=\lfloor n/64\rfloor$ 的筛选。对任意预设 $L\ge1,\ \beta>0$，取 $\sigma$ 足够大，以下估计对任意复矩阵 $W$ 成立，
$$
 \|P(W,Z)-F(Z)\|_{W,Z;L}\le D e^{-c n}\exp(\beta n\,\operatorname{dist}_F(Z-W,K_0)^2/2). \tag{11}
$$
左边的范数是函数 $(W',Z')\mapsto P(W',Z')-F(Z')$ 在该点的全部混合系数加权范数。

证明只需把移动中心稿 (M6) 中的 $l$ 个固定槽写为 $l_0$ 个 $X_0\in K_0$ 和 $l_1$ 个余量 $R$，其中 $Z-W=X_0+R$，$\|R\|_F=\operatorname{dist}_F(Z-W,K_0)$。多出的组合数至多 $2^l$。只在 $l_0$ 个槽用分枝规则插入 $\mu\subseteq\lambda$ 和该稿的 (M7)，其余 $l_1$ 槽用 Frobenius 收缩。因 $j!/k!\le1/(l_0!l_1!)$，各项的加权范数至多
$$
 D(C/\sigma)^k\,\frac{(\sqrt n\|R\|_F)^{l_1}}{\sqrt{l_1!}}
 \le D\big[C\max(1,\beta^{-1/2})/\sigma\big]^k e^{\beta n\|R\|_F^2/2}.
$$
其中对角钩约束 $n\,r(\lambda)\le64 k$ 仍成立。对 $k\ge m_*+1$ 求和得到 (11)。这一步只用任意复 $W$ 处的展开，全纯函数的导数界始终取在实真值 $Z$。

## 5. 多个正定锥上的共同估计

令 $P^{[N]}$ 表示先把 $F$ 在零点截到总次数 $N$，再按 (M1) 筛选。对 $a+1$ 个可独立变化的完整协方差矩阵取多项式
$$
 Q(M_1,\ldots,M_a,M_*)=
 \mathbb E_{G\mid\mathcal D}
 P^{[N]}(W_a(G;M_1,\ldots,M_a),M_*-C). \tag{12}
$$
这里的平均依赖已知预备输入 $A$，不依赖 $\mathcal B$ 或真值。最后一组在每个 $W$ 下都保留 $Z$ 槽的行数限制，混合微分后仍然如此。复系数可取实虚部分别估计，或用共轭不变性得到实多项式。

下面具体写出多组的方差归一化。固定总的前组次数 $u$ 和末组次数 $v_0$。以前 $a$ 个对称矩阵空间的直和作一个变量，辅助映射为
$$
 \mathcal B_G(V_1,\ldots,V_a)=(V_1G_1,\ldots,V_aG_a).
$$
由各组 $2m$ 个独立实样本的乘积似然核，在单位点的第 $u$ 阶 Gram 算子 $K_u$ 满足
$$
 \mathbb E\|\mathcal B_G^{\otimes u}v_u\|^2=u!\langle v_u,K_uv_u\rangle.
$$
最后 $N_*$ 份样本对应独立的对称核 $K^*_{v_0}$，此处星号仅作组标记。按 (8)，前组的导数映射是 $\mathcal B_G$ 再接算子范数至多 $C_a/\sqrt n$ 的映射。最后一组在全矩阵筛选后限制到对称空间，行数至多 $2m_*$。由 [Schur 核第 4 节](schur-kernel.md) (7)，在允许的最后一组系数子空间上，$K^*_{v_0}$ 的伪逆范数至多 $v_0!(C/n)^{v_0}$，且该子空间在其值域内。

故对 (12) 的真值归一化双次导数 $b_{u,v_0}$ 和任意实测试张量 $z$，先将末组测试槽投影到该允许子空间，再作 Cauchy，得
$$
 |\langle b_{u,v_0},z\rangle|^2
 \le 2u!v_0!(C_a/n)^{u+v_0}
 \mathbb E_{G\mid\mathcal D}
 \|(P^{[N]})_{u,v_0}(W_a,Z)\|^2
 \langle z,(K_u\otimes K^*_{v_0})z\rangle . \tag{13}
$$
这里逐个输出坐标计算；对偶范数界按坐标相加。具体地，末组投影 $P_*$ 满足 $P_*\preceq v_0!(C/n)^{v_0} K^*_{v_0}$，前组出现的测试向量平方期望为 $u!\langle z,(K_u\otimes P_*)z\rangle$。这直接处理前后槽可能纠缠的张量。好事件条件平均只付一次 $\Pr(\mathcal D)^{-1}\le2$。

在完整锥上各组白化算子与各自的 Gram 算子交换，代价每阶至多 $3^2$。因此 (13) 给出伪逆反演的方差。以 [全锥延拓稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) 第 3.2 节的同一理由，分别在真值和单位点的统计量都是独立正定锥直积上同一个多项式的无偏散布矩阵统计量，由联合 Laplace 唯一性可固定单位点构造。双次数不同的似然系数正交。零阶另用 Jensen，得到
$$
 \mathbb E\|\widehat Q-v\|^2
 \le2\mathbb E_{G\mid\mathcal D}
 \|P^{[N]}-v\|_{W_a,Z;L}^2,\qquad L=C_a \tag{14}
$$
其中 $L$ 已吸收白化及各组导数常数。

## 6. 可积性与最终风险

固定预备样本时，(6) 的系数是所有辅助高斯矩阵实虚部的有限次多项式，故 (12) 的每个有限次截断都有可积系数。要得到统一逼近，还需控制截断尾部。由 (10) 对 $\operatorname{dist}(Z-W_a,K_0)$ 的控制，在 (4) 成功时若选 $R_0=\max(\|W_a\|_F,\|Z-W_a\|_F)$ 则
$$
 R_0\le\sqrt{p_0}+C_a\sqrt n+D_G .
$$
在 [移动中心稿](shape-mixed.md) (M8) 中把 $L$ 进一步增大到 $L>4/\beta$，再增大 $\sigma$ 使 $5\sqrt L/\sigma<1$。高斯平滑在零点的各阶界可统一取 $D_0=\|f\|_\infty$。由 (10)，$\exp(nR_0^2/L)$ 在所选设计上可积，积分上界只依赖固定模型和已知常数。因此 (M8) 的余尾在 (14) 右边的平方积分中一致趋零。该上界可随维数增长，它只用于选定统一的有限次数，让余尾小于 $e^{-n}\|f\|_\infty$。主估计不使用这个依赖维数的常数。

最后用 (11)、(10) 以及 $F$ 的平移 Hermite 界，
$$
 \mathbb E_{G\mid\mathcal D}\|P-v\|_{W_a,Z;L}^2
 \le 2\|F-v\|_{Z;L}^2+C D^2 e^{-2cn}\le C D^2 .
$$
选择顺序为先固定 $\varepsilon,K$ 和分割常数，再固定 $a$、(9) 的常数、$\beta$、$L$，最后把 $\sigma$ 取得充分大。条件于成功的预备样本，(14) 因而给替换 $J$ 平移规则所需的风险界。$U=L_J/\sqrt2$ 的缩放只把所需平移噪声乘以 $\sqrt2$。失败时由输出投影付 $O(1/n)$ 的风险余项，规则本身无需识别失败。对 $I$ 的处理以及如何把两份平移合在一起，沿用 [正向复核稿](audit-global-A.md) 第 3、5 节。于是得到开头的单向结论。

**范围。** 这一步用到了一个固定的正指数余量 $\varepsilon$。当 $d$ 接近 $n^3$ 而 $\varepsilon$ 随模型趋零时，组数、核算子范数和最终所需的噪声常数不再统一。这里既没有证明 $d=O(n^3)$ 的一般命题，也没有降低反向转移所需的样本数。
