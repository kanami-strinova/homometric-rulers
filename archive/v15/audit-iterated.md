# 有限次移动中心的独立快审

2026 年 12 月 17 日。核对 [迭代稿](global-A-iterated.md)、[混合导数稿](shape-mixed.md)、[正向复核稿](audit-global-A.md)，SHA256 前 12 位依次为 DB42CF484539、64422D080C07、2AF0925E732F。

**结论。** 在所引 Hermite 矩估计、Schur 支撑和全锥核引理成立的前提下，认可迭代稿的正向推论。没有发现式 (3)、(7)–(14) 的实质漏洞。依赖未知真值的集合始终只出现在证明里。以下给出逐项复算，并列出两处可收紧的常数。

## 1. 单步误差

令 $B:z\mapsto\sum z_h B_h$ 为局部正交归一嵌入，故 $\Pi=BB^*$。对任意固定复矩阵 $S$，式 (3) 的误差坐标是 $m$ 个独立的 $g^*B_h Sg-\operatorname{tr}(B_h S)$ 的均值。标准圆对称复高斯的配对给
$$
 \mathbb E\|E_G(S)\|_F^2
 =\frac1m\sum_h\|B_h S\|_F^2
 =\frac1m\operatorname{tr}\!\left[S^*(\sum_h B_h^2)S\right]
 \le \frac b m\|S\|_F^2.
$$
此处按模平方取矩，不要求 $B_hS$ 为 Hermitian。

对算子范数，用独立副本作差再正交旋转，需控制 $\Pi(SUV^*)/m$ 和交换 $U,V$ 的一项。条件于 $U$，前者的坐标向量 $c$ 满足
$$
 \mathbb E_V|z^*c|^2=m^{-2}\|B(\bar z)S U\|_F^2 .
$$
该向量是圆对称复高斯。补独立噪声到方差 $\|\mathcal L_{SU}\|^2/m^2$，对范数的 $2q$ 次幂用 Jensen。$SU$ 又可补噪声到 $\|S\|G'$，得矩范数至多
$$
 \frac{2\|S\|}{m}
 \|\|\mathcal L_G\|\|_{L^{2q}}\,
 \|\|B(g)\|\|_{L^{2q}}
 \lesssim_a\|S\|(\sqrt b+q)/\sqrt n .
$$
两个乘子分开来自条件高斯的独立标准副本，未假定原设计中的两个随机因子独立。实预备样本同理，左右各多一次 $\|(C+Z)^{1/2}\|\le\sqrt3$。由 $b=O(n^{1-\varepsilon})$ 和 $q=O(\log n)$，最后一项为 $o(1)$，Markov 可给式 (4)。[Hermite 矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/audit-chaos.md) 在局部列数少于矩阵边长时也可补零系数到原维数 $d$。

## 2. 中心递推及未知量的使用

固定预备输入。可计算量只有 $Y,Y',A=Y'-Y$。好预备事件中 $Y+(Z-\Pi Z)$ 已落入半径二的算子球，所以由投影不增距，式 (5) 可加强为
$$
 \|Z-W_\circ\|_F
 =\|Y+(Z-\Pi Z)-Y'\|_F\le\|Z-\Pi Z\|_F\le\sqrt{2n}.
$$
$\|W_\circ\|\le3$ 来自 $W_\circ=Y'+(\Pi Z-Y)$。这里没有将 $\Pi$ 当作算子范数收缩。

在 $M_i=C+Z$ 代入 (6)，$\Pi W_{i-1}$ 与 $\Pi(Z-W_{i-1})$ 恰合成 $\Pi Z$，得到 (7)。$W_{i-1}$ 本身可含 $A$ 在 $\mathcal E$ 外的部分，但同一预备输入下两套设计的中心之差以及对任何 $M_j$ 的变分都在 $\mathcal E$。在 $\mathcal E$ 的正交坐标中，
$$
 T_i=I-\mathcal L_{G_i}^*\mathcal L_{G_i}/m .
$$
故 $\mathcal D$ 上实际有 $\|T_i\|\le3$，原稿的五足够。$\mathcal R_i=B\mathcal L_{G_i}^*/m$，所以式 (8) 成立。把各组导数拼成直和后映射范数至多各项范数平方和开根，额外因子 $\sqrt a$ 吸收到固定常数即可。

在原始的独立设计律下依次暴露 $G_i$，每步开始时 $S_i=Z-W_{i-1}$ 对过去已知。先前成功给 $\|S_i\|\le5$，故可以条件使用 (3)。选常数使 (9) 每步条件失败率至多 $1/(3a)$，再扣 $\Pr(\mathcal D^c)=o(1)$，得 $\Pr(\mathcal B)\ge1/2$。这里应先用未条件化的设计律，不能先把设计改为以真值决定的成功条件律。若 $S_i=0$，对应误差为零。递推 $e_i=\|Z-W_i\|_F^2$ 给
$$
 e_a\le C n\sum_{j=0}^{a-1}(C_a n^{-\varepsilon})^j
     +(C_a n^{-\varepsilon})^a O(n^{2-\varepsilon})=O_{K,\varepsilon}(n).
$$
末项指数 $2-(a+1)\varepsilon\le1$，在 $\varepsilon=1/3$ 时两步恰达到一。

## 3. 近邻估计、指数矩和 Fock 范数

固定 $G\in\mathcal D,G^0\in\mathcal B$，记 $\Delta_i=G_i-G_i^0$。两项差异分别满足
$$
 \begin{aligned}
 \|\Pi(S_i^0\Delta_iG_i^*)\|_F
 &\le\|\mathcal L_{G_i}\|\,\|S_i^0\|\,\|\Delta_i\|_F,\\
 \|\Pi(S_i^0G_i^0\Delta_i^*)\|_F
 &\le\|\mathcal L_{S_i^0G_i^0}\|\,\|\Delta_i\|_F .
 \end{aligned}
$$
第二项通过对单位 $z$ 配对得到，所需设计界在参考点 $G_i^0$ 上，未把它移到任意 $G_i$ 上。再除以 $m$ 并沿前述 $T_i$ 递推，得到
$$
 D_G\le C_*\operatorname{dist}(G,\mathcal B)/\sqrt n,\qquad G\in\mathcal D .
$$
$\mathcal B$ 可取为有限个连续不等式的交。固定预备值和真值后它是普通高斯空间中的确定集合，不要求凸。用该空间复坐标方差一的距离尾界，任取 $\beta C_*^2<1$ 就有
$$
 \mathbb E_{G\mid\mathcal D}e^{\beta n D_G^2}
 \le 2\,\mathbb E_G e^{\beta C_*^2\operatorname{dist}(G,\mathcal B)^2}
 \le \frac{2}{1-\beta C_*^2}.
$$
这核对了 (10)，特别没有删去 $\mathcal D\setminus\mathcal B$。

对 (11)，把 $Z-W=X_0+R$ 的分解只用于固定槽的估计。先按 [混合导数稿](shape-mixed.md) 式 (M6) 取全部微分，再拆 $l_0+l_1=l$ 个固定槽，故无需对最近点映射求导。将 $l_0$ 个 $X_0$ 槽排到最前面，分枝仍只允许 $\mu\subseteq\lambda$。$l_1$ 个余量槽不作投影估计。用 $j!/k!\le1/(l_0!l_1!)$、(M7) 和 $nr(\lambda)\le64k$ 后，额外因子至多
$$
 \frac{(\sqrt n\|R\|_F)^{l_1}}{\sqrt{l_1!}}
 \le \max(1,\beta^{-1/2})^k e^{\beta n\|R\|_F^2/2}.
$$
新增的组合数至多 $2^l$。取 $\sigma$ 充分大后仍可从 $k>m_*$ 作几何求和。真正的导数界仅用在实真值 $Z$，复 $W$ 任意。平方后指数恰为 $\beta nD_G^2$，已由 (10) 控制。

(M8) 的统一截断要另算。写 $B_0=\sqrt{p_0}+C_a\sqrt n$，则
$$
 \mathbb E_{\mathcal D}e^{nR_0^2/L}
 \le e^{2nB_0^2/L}\mathbb E_{\mathcal D}e^{2nD_G^2/L}<\infty
$$
只需 $L>2/\beta$，稿中的 $4/\beta$ 足够。这里 $\mathbb E_{\mathcal D}$ 表示条件平均。$5\sqrt L/\sigma<1$ 时尾部按混合范数再取设计 $L^2$ 仍几何可和。固定模型的指数常数可影响截断次数，但不进入最终风险常数。

## 4. 多组核的反演

式 (12) 对完整环境变量独立延拓，实际系数只使用预备修正 $A$、设计事件 $\mathcal D$ 及已知模型。未读取 $Z,W_\circ,\mathcal B,D_G$。固定总前组次数 $u$、末组次数 $v_0$，设 $P_*$ 为末组对称限制后行数至多 $2m_*$ 的投影。混合微分保持末组行数限制，且 $N_*\ge2m_*$，所以
$$
 P_*\preceq v_0!(C/n)^{v_0}K^*_{v_0}.
$$
对任意测试张量 $z$，前后组无需为纯张量。由直和上的乘积核和极化，
$$
 \mathbb E_{G\mid\mathcal D}
 \|(\mathcal B_G^{\otimes u}\otimes P_*)z\|^2
 \le 2u!\langle z,(K_u\otimes P_*)z\rangle .
$$
在双次系数配对中先把其余的前组映射界为 $(C_a/\sqrt n)^u$，对设计积分用 Cauchy–Schwarz，代入上式和末组投影界即得 (13)。$u!$ 是前组所有次数合并后的直和权重，末组另付 $v_0!$，无需再乘二项系数。式 (13) 同时说明系数消去核的零空间，给出伪逆范数界。各协方差变量独立变化，合同白化与各自的核交换，每阶平方代价至多九。单位点反演与真值反演都是同一全锥多项式的无偏散布矩阵统计量，联合 Laplace 唯一性保证可使用固定的单位点规则。零阶由 Jensen 控制，故 (14) 成立。

## 5. 接回原判据

总样本数至多 $(2/5+1/8+1/8+1/3)n=59n/60$。低行所需特殊列数 $O(n^{1-\varepsilon}\log^2(4d))=o(n)$，不改变旧设计。若 $P$ 为空，直接 $\|Z\|_F^2\le2n$。若 $J$ 为空可略去高块。$U=L_J/\sqrt2$ 的输出平移乘回 $\sqrt2$ 后取 $\sigma_J=\sqrt2\sigma$，再按正向复核稿 §5 取最终更大的固定噪声。对不预知目标上界的一般规则，投影到半径 $2\|f\|_\infty$ 的球即可，目标超过这一半径时沿用正向复核稿末段的直接比较。

综上，参数次序和未知点均未造成阻断。这是 $d\le K n^{3-\varepsilon}$ 的正向结果。不能把 $\varepsilon$ 取零，也未在此得到全部尺的逆向比较。
