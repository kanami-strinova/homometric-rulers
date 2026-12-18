# 缩小分块，只在需要的粗坐标上做比较

2026 年 12 月 18 日。v17 发布后的新推导。本页把分块长度的下限从 $d/O(n)$ 放宽到由实际使用的重数决定的尺度。先给出通用判据，再处理[旧粗实验之间的反例](audit-grid.md)。还不能推出所有表的最坏风险比有界。

## 1. 定理

沿用 [v17 分块稿](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/grid-comparison.md) 模型，以下允许 $K$ 远大于 $n$。$n\ge2$，$0<r\le1$，$|a|\le1/2$。取任意整数 $128\le U\le d$，$K=\lfloor d/U\rfloor$，$b=\lceil5U/8\rceil$，$u=\lfloor U/8\rfloor$。$t_s=(1-|s|/b)_+$。将全部非负距离分成 $D,E$。定义
$$
 B_k=\sum_{\substack{|s|<b\\|kU+s|\in D}}\frac{t_s^2}{m_{|kU+s|}},\quad
 I=\{0\le k<K:B_k>0\},\quad
 Q_k=\frac1U\sum_{|s|<u}m_{|kU+s|},\quad
 w_k=(2-\mathbf1_{k=0})(d-kU).
$$
注意 $Q_k$ 仍在全部距离上计数，不得把属于 $E$ 的项自动去掉。记
$$
 Z_E=\sum_{h\in E}1/m_h,\qquad F_E=\sum_{h\in E}(d-h)/m_h,\qquad
 L_0=d\min(r^2,d^2/(np^2)).
$$
对固定 $C\ge1$ 要求
$$
 \begin{split}
 &\log(2Kn)\le Cn,\qquad Z_E\log(2Kn)\le C n r^2,\\
 &B_k Q_k\le C U\quad(k\in I),\qquad
 |\{k\in I:r^2Q_k>CU\}|\le Cn.                                  \tag{1}
 \end{split}
$$
当 $E$ 为空时第一行可整个删去。

定义 $G_I(Q)$ 为两个 $K$ 阶 Hermitian Toeplitz 粗球的极小极大风险之和。一支上对角为 $v_k$，一支为 $\mathrm i v_k$ 且 $v_0=0$，分别限制算子范数至多 $r$。两支都要求 $v_k=0$ 于 $I^c$。观测为 $k\in I$ 上的独立 $v_k+\sqrt{U/(nQ_k)}g_k$，损失为 $\sum_k w_k(\hat v_k-v_k)^2$。则每个实现该表的尺 $S$ 都满足
$$
 \boxed{\quad L_0+G_I(Q)\lesssim_C\mathcal M_S
 \lesssim_C G_I(Q)+Ur^2+F_E/n+dr^2/n.\quad}                       \tag{2}
$$
若 $Ur^2+F_E/n\lesssim L_0+G_I(Q)$，两尺的风险比即有统一上界。特别地，不要求 $G_I(Q)$ 只由低维向量定义，也不用把所有容易估计的滞后强行纳入用于下界的粗球。

## 2. 去掉已单独估计的坐标时怎样保留合法性

每个固定角度用 v17 的正交块压缩得到
$$
 z_k(\theta)=\sum_{|s|<b}t_s\delta_{|kU+s|} e^{\mathrm i s\theta}
               =g_k+e_k ,
$$
$g$ 用 $D$，$e$ 用 $E$。整个 $z$ 对应 Hermitian Toeplitz 范数至多 $r$，$g$ 支撑在 $I$，但 $g$ 自身范数未必有界。

第一批 $\lfloor n/2\rfloor$ 个样本按二阶矩逐距离直接估计 $E$，风险 $\lesssim F_E/n$，代入上式得 $\hat e$。按 [v17 上界复核第 3 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/review-grid-upper.md) 的二次型估计，固定符号角时误差超过 $t$ 的概率至多 $2\exp[-cn\min(t^2/Z_E,t/\sqrt{Z_E})]$。每个距离的重复度不超过四，与 $K$ 无关。在 $O(K^2)$ 个符号角上取并集，(1) 第一行给
$$
              \Pr\{\|T_K(e-\hat e)\|_{\rm op}>C_1 r\}\le n^{-2}.
$$
这里 $T_K$ 以复上对角系数生成 Hermitian Toeplitz 矩阵。第一行中关于 $\log(2Kn)$ 的单独条件控制线性尾部。$E$ 空时误差恒为零。

只靠给 $\hat e$ 的支持置零，不能保证得到合法的 $g$。在 $I$ 上取一个向量 $g_0$，使 $\|T_K(g_0+\hat e)\|$ 距所有支撑于 $I$ 的候选的下确界至多 $r$。零阶要求实数。按一个固定有理稠密序列选首个达到该开容差的候选即可。真 $g$ 是候选，故在上述好事件上
$$
        \|T_K(g-g_0)\|\le(3+2C_1)r .
$$
于是两支残差各在放大固定倍的**支撑受限**粗球内。该步不要求参数预先给出 $g$ 的支撑外读数。它仅用 $g$ 在 $I^c$ 上恒为零。

## 3. 只对少量坐标使用先导中心

固定实部或虚部，令 $v$ 表示 $g-g_0$ 的相应部分，$x_k=\sqrt{Q_k/U}\,v_k$。归一化读数由样本二阶矩减去原中心、按滞后平均、压缩保留项和减去已知 $g_0$ 给出。由重叠至多四及 $B_kQ_k/U\le C$，映射 Frobenius 到欧氏范数 $\lesssim_C1$。设 $H=\{k\in I:r^2Q_k>CU\}$。在好事件上
$$
 \sum_{k\notin H} x_k^2\le (C/r^2)\sum_k v_k^2\lesssim_C 1 .
$$
在 $H$ 上用第一批样本的相同读数均值作先导 $x_0$，其他坐标置零。尽管 $g_0$ 用同一批数据，差 $x_0-x$ 在 $H$ 上完全消去了 $g_0$。因 $|H|\le Cn$，单位球网和二次型尾界给固定半径 $R(C)$，使两个好事件以外的总概率至多 $n^{-2}+e^{-n}$，在其内 $\|x-x_0\|\le R(C)$。两件事不需独立。

第二批用 [小投影引理第 1 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/audit-projection.md) 估计平移规则，先将读数缩为收缩，再按缩放后的半径 $R'$ 取 $\sigma\ge\max(64,16R')$。加回已知先导，反归一化后噪声是共同平移的固定倍。球半径与噪声同时放大固定倍只增加固定倍风险。好事件上得到 $v$ 的加权误差 $\lesssim_C G_I(Q)$。

关键是加回 $g_0+\hat e$ 后把**整个**估计投影到加权距离下的原始完整粗球，真 $z$ 属于它。好事件中补回 $\hat e-e$ 的平均代价 $\lesssim F_E/n$，因为 $(d-kU)t_s\le d-|kU+s|$。坏事件中损失至多 $Cdr^2$。切勿用 $g$ 在坏事件上仍有统一半径。用 $2U$ 个角逆变换后只读最近中心，$|s|\le U/2$ 时 $t_s\ge1/5$，尾部未读项用零位移，代价 $\lesssim Ur^2$。按角度取平均，无需对 $U$ 次估计取并集。这就给出上界。

## 4. 下界

对实、虚分支各取贝叶斯风险至少相应极小极大风险一半的有限先验，分开证明。[v17 提升与白化第 2–3 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/review-grid-lower.md)并不要求 $K\lesssim n$。改用 $u=\lfloor U/8\rfloor\ge16$，只改变数值常数。只在 $I$ 上放系数。每个窗口行 $v$ 的归一化变量为 $x_k=\sqrt{Q_k/U}v_k$，令 $D_\ell(x)$ 是该行提升后的真实采样子矩阵位移。任何行子集的完整位移和算子范数至多 $5r$，白化后的单行映射欧氏到 Frobenius 范数有绝对上界。完整损失支配 $\alpha^2/U$ 乘逐行加权损失之和的固定倍。

把粗平移拆成两份独立的方差 $2/n$ 归一化读数。第一份仅保留 $H$，其余置零，再欧氏投影到整个归一化支撑粗球得 $x_0$。投影前在 $H^c$ 上的平方误差至多 $C$，在 $H$ 上的误差分布为 $2\chi^2_{|H|}/n$，因此以 $1-e^{-n}$ 以上的概率 $\|x-x_0\|\le R_1(C)$。投影后不会增大。固定其他行，用 $(T_0)_{SS}+rI/4+\alpha D_\ell(x_0)$ 白化。第二份减去 $x_0$ 再除以 $\sqrt2$，用 [v17 逆向引理第 6 节](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/band-comparison.md) 替换原估计，加回其他行与 $rI/4$ 的已知独立噪声。取 $\alpha=\alpha(C)$ 充分小，所需的协方差序与半径界均成立。失败时投影回支撑粗球付 $O(dr^2)$。行数与 $U$ 同阶，故
$$
              G_I(Q)\lesssim_C \mathcal M_S+dr^2e^{-n}.
$$
这里不能对稀疏支撑照搬全粗球第零轴的下界。直接用 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v14/main.md) 给出的 $\mathcal M_S\gtrsim L_0\ge dr^2/n$ 吸收即可。

## 5. 绕开 v17 的粗实验反例

沿用 [v17 重数异质实例](https://github.com/kanami-strinova/homometric-rulers/blob/v17/v17/heterogeneous-example.md)，为防混淆把该文的 $U$ 改记 $V=j^5$，频带数改记 $N$。取 $d=j^8,\ p\asymp j^7,\ n=\lceil j^{5/2}\rceil,\ r=1$。以困难带全集为 $D$，其余为 $E$。带中心为
$$
 h_i=4V(D_0+16N^2 b_i)+2V,\qquad D_0\sim j^3/6.
$$
取 $k_0=\lfloor D_0/2\rfloor$，选最接近 $(4VD_0+2V)/k_0$ 的整数为新步长 $U$，令 $k_i=k_0+8N^2 b_i$。则 $U=8V+O(V/D_0+1)$，且
$$
 \max_i|h_i-k_iU|\le k_0/2+8N^2\max_i b_i\,|8V-U|=o(V).
$$
这少量调整不可随意省掉，否则中心可能落在两块交界处。$K\asymp j^3\gg n$，但每条带的半长 $2V$ 约为新步长的四分之一，$b/U\to5/8$，故只有 $k_i$ 一行能看到第 $i$ 条带。每个半宽 $u\sim V$ 的小窗口都在该带内。于是 $I=\{k_i\}$，$B_{k_i}\asymp U/\rho_i,\ Q_{k_i}\asymp\rho_i$，且 $H$ 为空。其余 $Z_E\lesssim j^2(\log j)^7$，满足 (1)。

仅用第一带所在的实轴比较两个等概率符号，幅度为 $c\min(1,\sqrt{U/(nQ_{k_1})})$，得到 $G_I(Q)\gtrsim d/q$，$q=\lfloor\log(j)/20\rfloor$。这已经吸收 $U+F_E/n+d/n$，因为 $F_E\le d Z_E$。因此对每个实现都有 $\mathcal M_S\asymp G_I(Q)$。这个比较**不依赖 v11 的选频性质**。原例使用该性质时，结合已知真实风险可再推得 $G_I(Q)\asymp d q^{-2/3}$。相比之下，[原来粗实验的分离](audit-grid.md)对所有 $K\le Cn$ 的旧分块同时成立。

## 6. 限制

若每个可选步长都有很多高精度坐标，而且放弃它们所需的 $Z_E$ 又太大，则 (1) 仍可能失败。即使解决了维数限制，窗口内部重数乘积仍可能无界。上面没有证明这些困难必须引发真实两尺的风险分离。
