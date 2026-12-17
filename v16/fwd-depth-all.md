# 全行设计中的可预测干扰与无迭代对数的局部比较

2026 年 12 月 17 日。v15 后新推导，尚需独立复核。沿用 [按端点深度定向](fwd-depth.md) 的模型及对象。新增证明将局部费用稿中的任意固定层数迭代对数删去。结论仍含分母风险的对数，未得到任意参数的常数相图。

## 1. 定理及证明安排

记 $R=\mathcal M_B$ 为分母尺估计完整矩阵的平方 Frobenius 极小极大风险。两把完整尺 $A,B$ 有完全相同的距离重数 $m_h$。以 $\beta,H,F,U$ 及 $D$ 表示[定向稿](fwd-depth.md)第 1 节中的量，特别是
$$
              D=\beta+\log(1+R/n^3),\qquad
              \beta=((1+r)/(1-2|a|+r))^{3/2}.
$$
则有
$$
                    \boxed{\quad \mathcal M_A\lesssim D R .\quad}          \tag{1}
$$
在 (1) 中的 $D$ 里可用任一已证风险上界代替 $R$，例如用 [v7 式 (2)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md) 的 $18G$。因此 $G=O(n^3)$ 时，得到有序风险比 $O(\beta)$。

按定向稿只需考虑 $n$ 充分大、$nr^2>1,\ 1<F=dr^2/n^3<n^2,\ D<(\log n)/100$。取充分大的绝对常数 $a_0$，令
$$
 t=\lceil a_0 D R/r^2\rceil,\qquad U=\max(1,tr^2/n^3),\qquad
                   2^9t<d .
$$
后一条件不成立时用中心估计。此处 $tr^2\lesssim a_0 D R$，$U\lesssim a_0e^{2D}$，$F/n\lesssim e^D$，$d\le n^6$。取 [窗口稿](windows.md) 第 2 节中宽度 $2t$ 的乘子 $\chi$，支持于 $J_{2t}=\{h:s_h=d-h\ge2t\}$，$\|E(\chi x)\|\le7r$，$\|E(x)-E(\chi x)\|_F^2\le8tr^2$。令 $\mathcal H_\sigma$ 为观察 $\chi x+\sigma g/\sqrt n$ 后估计 $E(\chi x)$ 的风险。只须证明对某个固定 $\sigma$，
$$
          \mathcal M_A\lesssim \mathcal H_\sigma+tr^2+dr^2/n.       \tag{2}
$$
再由定向稿式 (2) 的逆向比较和 [v14 样本下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md) 即得 (1)。这里 $t$ 可以依赖模型最优风险，因为后者由已知模型决定，取极小极大值时不要求有高效算法。

记 $c_h=(2-\mathbf1_{\{h=0\}})m_h$，$x_h=\sqrt{c_h}\delta_h$，$\delta_h$ 是完整位移 $E(x)$ 的系数，$V=E(x)_{AA}$。用 $R_0=7r\sqrt d$ 限制所有规则的输出和目标。正向先从一批完整样本替换坐标集 $I$ 的平移规则，再处理余集 $J=I^c$。第 2 节给出处理多个局部平移的常数细节。第 3–5 节定义 $I,J$ 并得到 $x_I$ 的规则替换。第 6、7 节使用 $x_I$ 解决其余坐标。

## 2. 多次使用的局部粗平移

考虑分子尺的任一子尺 $S$，实际出现的非负距离数为 $d_S$，局部有向重数为 $c_h(S)$。只有 $c_h(S)>0$ 的距离参与。取 $N$ 份独立样本，$d\le K N^{L_0}$。当 $d_S r_1^2\le K N^3$ 且真实完整位移半径为 $r_1\le1$ 时，[一步中心稿](fwd-cubic.md) 第 6、7 节的证明允许把
$$
    y_S=(\sqrt{c_h(S)}\delta_h)_h+\gamma g_S/\sqrt N
$$
上的有界规则改为用这批协方差样本的规则。对固定的 $K,L_0$，可把固定噪声系数 $\gamma$ 选得足够大，使改后关于同一目标的逐真值风险至多
$$
              \text{原风险}+C R_0^2(4dN)^{-4}.                     \tag{3}
$$
若 $S$ 为空，直接略去。要点是系数为一，因而可连续使用 $O(\log d)$ 次。下面给出理由。

先回顾一步中心稿中的两次替换。

* 在低行步骤中，保留已有的独立高块平移输入，使用 [v15 总体稿](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/global.md) 第 2.3 节的全锥反演。一次反演前的有界高斯规则记为 $f$，以 $\mu$ 表示该规则在真值处的均值。对截断多项式的反演在取输出球投影前给出一个随机变量 $Q$，其期望是该平滑多项式在真实均值的取值。确实，高块平移输入补虚部后其误差为圆对称复高斯，在每个辅助设计下代入全纯多项式再积分恰保留常数项。故统一截断可使 $\|EQ-\mu\|\le\epsilon R_0$。同一反演的二阶界对目标取 $\mu$ 得 $E\|Q-\mu\|^2\le C E\|f-\mu\|^2+\epsilon R_0^2$。截断度可统一选到任意给定的 $\epsilon>0$。
* 在单独的高块替换中，先固定成功预备输入。取高块理想平移规则为 $f$，均值仍记为 $\mu$。一步中心稿第 6 节反演的未投影统计量满足相同两式，$\epsilon$ 可取 $C(4dN)^{-8}$。理由是 [移动中心筛选](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/shape-mixed.md) 式 (M7) 的零次导数也在其误差中，结合一步中心稿式 (18) 的指数矩界后，筛选多项式的设计平均在真值处与平滑规则均值相差至多 $C e^{-cN}R_0$，余下 Taylor 截断用式 (M8)。二阶反演仍取目标为 $\mu$。预备失败概率可取 $(4dN)^{-8}$，因为一步中心稿式 (8) 的证明用 $2q$ 阶矩且 $q=\lceil10^4\log(4dN)\rceil$，选该处的 $\alpha$ 充分小即可。预备失败只在最终投影后计费。

对上述任一步，把待替换的输入噪声标准差先放大固定倍数 $b$。给较小噪声的输入补独立实高斯到放大后的方差，并对补噪取条件期望。因此新规则仍有原均值 $\mu$，方差至多原方差的 $b^{-2}$ 倍。这个断言对各坐标同一倍率的等方差平移成立，因为两个白化噪声的相关系数是 $1/b$，实 Hermite 展开在第 $j$ 阶乘 $b^{-j}$。取 $b^2\ge C$，对任意目标 $v$，
$$
 E\|Q-v\|^2\le \|\mu-v\|^2+E\|Q-\mu\|^2+4\epsilon R_0^2
          \le E\|f_{\rm 原}-v\|^2+5\epsilon R_0^2 .
$$
随后才投影，关于 $v$ 的平方误差只会下降。高块的初始噪声先选到满足第二步，低行步骤合并它与低行输入后再放大最终噪声一次，两个倍率固定。每一步均在其所有独立输入上比较风险。尤其低行步骤先对高块理想输入积分，再作上述投影，不要求给定该输入后低行反演的均值等于整个规则均值。

在子尺应用时，低行的总有向费用至多 $2d_S$，故高块大小至多 $C d_S/N$，乘 $r_1^2$ 为 $O_K(N^2)$。高块内部按局部重数处理，位移第一列的能量仍用完整 Toeplitz 矩阵控制。于是一步中心稿所需的大小条件和分割均成立，得 (3)。若还带有独立侧信息，可按 [粗平移复核](fwd-logF-review.md) 第 2 节在任意有限先验上用可测矩形分割逼近，再逐个截面替换，费用不会乘以格子数。最后采用该稿的有限先验过渡。下文同样使用这一约定。

## 3. 按深度处理每层的局部代表

把深度写成 $u_i=\min(i+1,d-i)$，取 $b_0$ 为满足 $2t\le b_0<4t$ 的二次幂。对 $k\ge0$ 令
$$
 b_k=2^k b_0,\qquad S_k=\{i\in A:u_i<b_k\},\qquad
 T_k=S_k\setminus S_{k-1},\quad S_{-1}=\varnothing .
$$
只做到第一个 $b_k>\lceil d/2\rceil$，故层数 $O(\log d)$。令
$$
 F_k=64\cdot2^k U(k+1)^8,\qquad
 N_k=\left\lfloor n/[64(k+1)^2]\right\rfloor .
$$
取互相独立的各 $N_k$ 份样本，分别用在子尺 $S_k$。$N_k\gtrsim n/\log^2(4d)$，且 $d\le K N_k^8$。局部非负距离落在 $[0,b_k]$ 或 $[d-2b_k,d-1]$，总数为 $O(b_k)$。取
$$
        \alpha_k=\sqrt{n/(N_k F_k)}\wedge1,\qquad
        Y\longmapsto \sqrt{\alpha_k}Y+\sqrt{1-\alpha_k}\,G
$$
其中 $G$ 为独立标准实高斯。中心仍为允许的三对角类，位移半径改为 $\alpha_k r$。有
$$
   d_{S_k}(\alpha_k r)^2
       \lesssim b_k r^2 n/(N_k F_k)\lesssim N_k^3 .
$$
因此可按 (3) 替换以下互相独立的局部粗平移输入上的规则，
$$
   y_{h,k}^\circ=\sqrt{c_{h,k}^\circ}\delta_h+
             \gamma_0\sqrt{F_k/n}\,g_{h,k},\qquad c_{h,k}^\circ=c_h(S_k).
                                                                    \tag{4}
$$
$\gamma_0$ 是充分大的绝对常数，吸收取整及 $\alpha_k=1$ 时的固定因子。除以 $\alpha_k$ 只改变平移输入，不改变目标或输出球半径。

在每层 $k$ 从 $L=T_k$ 开始。对当前行集 $L$ 定义
$$
 a_h(L)=\#\{(i,j)\in L\times S_k:|i-j|=h\},\qquad
 d_h(L)=a_h(L)\vee(c_{h,k}^\circ/F_k).
$$
固定充分小的绝对常数 $\epsilon_0>0$。只要有一行 $i\in L$ 满足
$$
               \sum_{j\in S_k} 1/d_{|i-j|}(L)>\epsilon_0 n ,
$$
就在 $L$ 中删掉这样一行并重新计算全部 $a_h(L)$。可固定按点序打破并列。列集 $S_k$ 不变。最终行集记为 $L_k$，写 $a_{h,k}=a_h(L_k), d_{h,k}=d_h(L_k)$，并令
$$
                   H_1=A\setminus\bigcup_k L_k .
$$
只对 $c_{h,k}^\circ>0$ 使用分母。每次点对费用都用当前有向重数，不能用未删除前的重数代替。

对固定 $h$，若一次删除令 $a_h$ 从 $v$ 变成 $v-b$，其费用 $b/(v\vee(c_{h,k}^\circ/F_k))$ 至多
$\int_{v-b}^{v}(y\vee(c_{h,k}^\circ/F_k))^{-1}dy$。故同一层同一距离的累计费用不超过 $1+\log F_k$。由距离总数得
$$
          |T_k\setminus L_k|\le C_{\epsilon_0} b_k(1+\log F_k)/n.
$$
对所有涉及深度 $\le s$ 的层求和，得 $s\ge t$ 时
$$
 \frac{r^2}{n^2}|\{i\in H_1:u_i\le s\}|
 \lesssim_{\epsilon_0}
 \frac{s r^2}{n^3}\left[1+\log U+\log(2+s/t)\right].
                                                                    \tag{5}
$$
确实这些层的最大 $b_k\le4s$，总和不超过两倍最大者，且 $\log F_k\lesssim1+\log U+k$。特别地 $X_1=|H_1|r^2/n^2\lesssim_{\epsilon_0}F\log n$。

记 $\mathcal C_k$ 为第 $k$ 层满足 $c_{h,k}^\circ>0,\ a_{h,k}\ge c_{h,k}^\circ/F_k$ 的距离集合。令
$$
 q_h=\sum_{k:h\in \mathcal C_k} a_{h,k}/c_h,\qquad
            I=\{h:q_h\ge1/4\},\quad J=I^c .
$$
各层的输出行互不重叠，故 $0\le q_h\le1$。若在各层用完整行 $T_k$，每个无向点对至少有一个方向被读取，对角亦然。未达层阈值的有向数总和至多 $\sum_k c_h/F_k\le c_h/8$。所以
$$
        \#\{(i,j)\in H_1\times A: |i-j|=h\}\ge c_h/8,\qquad h\in J .
                                                                    \tag{6}
$$
这里没有要求短滞后只落在有限个层上。

## 4. 共用完整样本的各层设计

另取 $2m$ 份完整 $A$ 样本，$m=\lfloor n/16\rfloor$。用一个 $|A|\times m$ 标准圆对称复高斯辅助矩阵 $G$。$P_L$ 表示按行选取集合 $L$ 的坐标。对每层定义矩形设计
$$
 B_k(z)_{ij}= z_{|i-j|}/\sqrt{d_{|i-j|,k}},\quad
               i\in L_k,\ j\in S_k,\qquad
    \mathcal L_k z=m^{-1/2}B_k(z)P_{S_k}G .
$$
$B_k$ 的 Frobenius 映射范数至多一，输出平方和范数至多 $2\epsilon_0 n$，因为每行、每列同一距离至多两项。输入平方和范数由总迹控制在 $d$ 内。期望 Gram 为对角阵，对角为 $a_{h,k}/d_{h,k}$，在 $\mathcal C_k$ 上为一。

用 [矩形矩界](fwd-rectangular.md) 取固定幂阶 $16$ 和矩阶 $\lceil20\log(4dn)\rceil$，先选 $\epsilon_0$ 充分小，再取 $n$ 充分大。每层事件 $\mathcal D_k$ 要求 Gram 与期望算子距离至多 $1/4$，则由 Markov 和并集界，
$$
                   \Pr(\mathcal D)\ge1/2,\quad
                      \mathcal D=\bigcap_k\mathcal D_k .
$$
不要求各事件独立。在本层事件上，记 $R_k$ 为 $\mathcal L_k$ 限制到 $\mathcal C_k$ 的左伪逆，其余坐标按零补齐。并记 $D_k$ 为 $\mathcal C_k$ 的对角坐标投影。置
$$
         K_k=R_k\mathcal L_k(I-D_k),\qquad
                 \|R_k\|\le2,\quad\|K_k\|\le4 .
$$
本层事件外把二者都置零，所以这些矩阵总只依赖 $P_{S_k}G$。空输出或空目标同样按零理解。

从各层直和到 $I$ 取确定映射
$$
  (\mathscr L z)_h=q_h^{-1}\sum_{k:h\in\mathcal C_k}
                      \sqrt{a_{h,k}/c_h}\, z_{h,k},\qquad h\in I .
$$
其范数至多二，因每个目标行的系数平方和恰为 $1/q_h$，不同目标行所用坐标不交。

用任意环境协方差增量 $X$ 和各局部粗平移均值 $y_k$ 作变量，定义
$$
 B_G(X,y)=\left(XG,\quad
                   (\sqrt{n/F_k}\, y_k/\gamma_0)_k\right).
$$
这里 $XG$ 使用整行整列，没有对任意环境协方差作三角遮罩。对设计输出 $(w,(w_k)_k)$，使用
$$
 Q_G(w,(w_k)_k)=
       \mathscr L\left(\left(
         R_k P_{L_k} w/\sqrt m-
            (\gamma_0/\sqrt n) K_k w_k\right)_k\right),\qquad
                        \|Q_G\|\le C/\sqrt n .                     \tag{7}
$$
$w_k$ 只含本层实际出现的距离。第一项由各 $L_k$ 互不重叠控制，第二项用直和范数及 $K_k$ 一致界。这里没有乘以层数。

记 $y_k^0=(\sqrt{c_{h,k}^\circ}\delta_h)_h$。在交事件 $\mathcal D$ 上，把 $P_{L_k} V G$ 分成列在 $S_k$ 内与外的两部分。内侧除以 $\sqrt m$ 后正是 $\mathcal L_k((\sqrt{d_{h,k}}\delta_h)_h)$。在 $\mathcal C_k$ 外，$\sqrt{d_{h,k}}\delta_h=(y_k^0)_h/\sqrt{F_k}$，所以 (7) 的第二项精确去掉内侧的非目标干扰。内侧目标部分在 $\mathscr L$ 后为 $x_I$。故有
$$
 Q_G B_G(V,y^0)=x_I+\mathcal N_G,\qquad
 \mathcal N_G=
       \mathscr L\big((m^{-1/2} R_k P_{L_k} V
                           \mathbf P_{A\setminus S_k}G)_k\big).     \tag{8}
$$
$\mathbf P$ 表示保留相应坐标的方阵投影。这一步不能在 (8) 中直接删除 $\mathcal N_G$。

**可预测干扰。** 用 (8) 右端的公式把 $\mathcal N_G$ 定义在全部设计上，采用前面的失败置零约定。按行块 $P_{T_j}G$ 从小层到大层依次揭示。对固定 $j$，其系数仅涉及 $k<j$ 的 $R_k$，已由此前行块决定。因此 $\mathcal N_G$ 是可预测复高斯增量之和。若 $M_{il}=V_{il}\mathbf1_{\{i\in T_k,\ l\in T_j,\ k<j\}}$，则全部随机系数并排后的线性算子为
$$
        W\longmapsto
          m^{-1/2}\mathscr L\big(( R_k P_{L_k} M W)_k\big).
$$
由定向稿式 (3)，$\|M\|\lesssim r$。具体地，以单个二次幂带为层时，在定向的转置中扣去同层的一半即得严格上层部分，同层块对角的算子范数至多 $r$。把最浅的若干层合并成 $T_0$（这里指点层，不是中心矩阵）只须再扣去该严格上层部分在 $T_0$ 上的主压缩。于是上述并排算子的范数不超过 $C/\sqrt n$，这就证明了各增量条件协方差之和逐路径满足
$$
                        V_G\preceq C^2 I/n .                       \tag{9}
$$
用独立标准圆对称复高斯 $\xi$ 补上 $(C^2I/n-V_G)^{1/2}\xi$ 后，总和具有精确圆对称复高斯分布，协方差 $C^2 I/n$。证明对任意固定实线性泛函，若累积投影为 $M_j$、条件方差累计为 $v_j$，则 $\exp(i M_j+v_j/2)$ 是有界鞅。加最后一次补噪后累计方差确定，取期望即得标准特征函数。此论证均在未条件于 $\mathcal D$ 的概率空间进行，不能把给定全部系数后的鞅和当成高斯。

## 5. 只在分析中补噪

任取 $x_I+\sigma_I g_I/\sqrt n$ 上的有界规则，目标 $v$ 可随真值变化，$\|v\|\le R_0$。取其高斯平滑均值在零点的 Taylor 截断 $P$。实际用 (7) 构造
$$
                   \widetilde P(X,y)=E_{G\mid\mathcal D}
                                    P(Q_G B_G(X,y)).
$$
对环境正定锥取协方差减中心作为 $X$，各局部平移均值可独立变化。事件与伪逆均由已知数据模型定义，且共轭不变，所得为实多项式。没有读取真值或使用式 (9) 的补噪。

按 [两窗稿](fwd-no-loglog.md) 第 4 节，在单位协方差和零平移处第 $j$ 阶联合似然 Gram 算子记为 $\mathscr K_j$。对任一相应系数张量 $w$，
$$
 E_G\|B_G^{\otimes j}w\|^2
             =j!\langle w,\mathscr K_j w\rangle.
$$
平移的精度是 $n/(\gamma_0^2 F_k)$，每个输入只计一次。记 $(P-v)_j$ 为第 $j$ 阶导数除以 $j!$，零阶也扣去目标。在真值处用 (7)、(8)，对导数的两个因子分别作 Cauchy，得到
$$
 \|\langle(\widetilde P-v)_j(V,y^0),w\rangle\|^2
 \le 4(C^2/n)^j E_G\|(P-v)_j(x_I+\mathcal N_G)\|^2\,
                      j!\langle w,\mathscr K_j w\rangle.            \tag{10}
$$
因子四来自 $\Pr(\mathcal D)^{-2}$，把两个非负积分都放回全部设计。两个因子不需要独立。由 (9) 及全纯多项式对附加圆对称复高斯的平均不改函数值，条件 Jensen 给
$$
 E_G\|(P-v)_j(x_I+\mathcal N_G)\|^2
   \le E_\xi\|(P-v)_j(x_I+C\xi/\sqrt n)\|^2 .
$$
这对 $j=0$ 也成立。按两窗稿或其[独立复核](fwd-logF-review.md)第 3 节的合同变换、全锥对偶范数反演和直积完备性，存在同一个无偏反演统计量，关于 $v$ 的风险至多
$$
 4\sum_{j\ge0} j!(9C^2/n)^j E_\xi\|(P-v)_j(x_I+C\xi/\sqrt n)\|^2
    =4 E\|P(x_I+C\xi/\sqrt n+3C\xi'/\sqrt n)-v\|^2 .             \tag{11}
$$
这里 $\xi,\xi'$ 相互独立，等号为复单项式正交。由 (10) 到 (11) 时，先对每个标量输出使用该坐标自己的导数范数，做完对偶反演再对坐标求和，因此不会多付输出维数。环境协方差算子上界三用于 $9$。用 $\sigma_I^2>10C^2$，由实 Hermite 与复单项式等距、[v14 统一截断](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md)取极限，(11) 不超过原平移风险的四倍。取投影后按第 2 节逐份替换 (4)，共 $O(\log d)$ 次，其附加风险和至多 $O(R_0^2/n)$。于是本节得到 $x_I$ 的有界规则替换，费用为固定常数及 $O(R_0^2/n)$，也允许其他独立输入。

## 6. 剩余的普通矩形

记 $\ell=n/r^2$，$W_s=\sum_{h:s_h\ge s}(m_h\vee\ell)^{-1}$。引用定向稿式 (1)，
$$
              W_{jt}/n^2\le r^2/n+C_1 j U e^{-c_1 a_0 D j}.         \tag{12}
$$
这里还需要一次小于 $nr^2$ 时的改进。设 $j_0=\lceil(\log n)^3\rceil$。则
$$
              W_{j_0t}/n^2\lesssim r^2/(n\log^2 n).               \tag{13}
$$
若 $W_{j_0t}\ge nr^2$，用 [局部费用稿](local-log.md) 式 (2) 得 $j_0 t r^2\lesssim R(\beta+\log n)$，因为若集合非空则 $j_0t\le d\le n^6$ 且 $\ell W_{j_0t}\ge n^2$。这与 $j_0 t r^2\ge a_0 D j_0 R$ 矛盾。故 $W_{j_0t}< nr^2$。非空时取
$$
           u_h=\mathbf1_{\{s_h\ge j_0t\}}/[n(m_h\vee\ell)] .
$$
总和小于 $r^2$，逐坐标 $nm_hu_h\le1$，且 $d\max_hu_h/r^2\le d/n^2\le n^4$。代入 [v7 式 (7)](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md)，得到 $R\gtrsim j_0t W_{j_0t}/[n(\beta+\log n)]$，即 (13)。

现在从 $H_1\times A$ 的全部位置出发，不再分深度定向。只在 $s_h\ge t$ 的位置按真实重数 $1/m_h$ 收费。令 $\kappa=U/c$，$c>0$ 为固定小常数。先按列收费，保留超过 $n/\kappa$ 的列 $H_2$，再在 $H_1\times H_2$ 内照此保留高行 $H_3$，最后在 $H_3\times H_2$ 内保留高列 $H_4$。设 $X_i=|H_i|r^2/n^2$。下面核对
$$
                        X_3+X_4\lesssim1.                         \tag{14}
$$
与定向稿第 3 节相同，大重数按 $jt\le s_h<(j+1)t,\ 1\le j<j_0$ 及最后的 $s_h\ge j_0t$ 分层。每个位置都满足 $u_i,u_l\le s_h$，故这些层中可用行数仍有 (5) 的局部上界。逐列 Cauchy 后，记大重数的各层列费向量为 $v_j$，有
$$
 \begin{aligned}
 \frac r{n^2}\sum_{j<j_0}\|v_j\|_2
 &\lesssim_{\epsilon_0}\sum_{j<j_0}
  \sqrt{(j+1) U(1+\log U+\log(j+3))\, W_{jt}/n^2}
     \lesssim_c 1/\kappa,\\
 \frac{r^2}{n^4}\|v_{j_0}\|_2^2
 &\le 2X_1 W_{j_0t}/n^2\lesssim_{\epsilon_0}F/n .
 \end{aligned}
$$
第一行中 (12) 的 $r^2/n$ 产生至多 $C\sqrt{U\log n/n}\,j_0^{3/2}$，乘 $\kappa$ 后仍趋零，因为 $U\lesssim a_0 e^{2D}$ 且 $D<(\log n)/100$。剩余指数和先取足够大的 $a_0$ 即可。第二行用了 (13) 和 $X_1\lesssim F\log n$。小重数总费用至多 $2\ell W_t$，故
$$
 X_2\lesssim 1+\kappa W_t/n^2+\kappa^2 F/n
                       \lesssim_c (1+a_0)^2 e^{5D}.
$$
最后两步不再分层，各有 $X_{i+1}\le(4\kappa+8\kappa^2 X_i)W_t/n^2$，$i=2,3$。由 (12) 和 $D<(\log n)/100$，固定充分大的 $a_0$ 后取充分大的 $n$，即得 (14)。选 $c$ 在 $a_0$ 之前，常数允许依赖已固定的 $\epsilon_0$。

## 7. 两窗与最终风险

考虑三个普通矩形，均将低费端放在输出行，
$$
       (A\setminus H_2)\times H_1,\quad
       (H_1\setminus H_3)\times H_2,\quad
       (H_2\setminus H_4)\times H_3 .
$$
它们分别对应先删列、再删行、最后删列三个步骤。另有末块 $H_3\times H_4$。对前三个矩形的行列都限制在同一窗口，两扇窗取 $[0,d-t]$、$[t-1,d-1]$。所有窗口内距离均在 $J_t$，$J_{2t}$ 上每个点对至少在一窗完整出现。

预留两批各 $N=\lfloor n/8\rfloor$ 份独立样本。第一批用于整个 $H_*=H_3\cup H_4$ 上的矩阵平移规则，均值 $E(x)_{H_*H_*}$，对称矩阵正交坐标的噪声系数为 $\sigma_*/\sqrt n$。由 (14) 及 [两窗稿](fwd-no-loglog.md) 第 2 节高块推论成立。第二批用于
$$
          (P_0-P_1)x+\sigma_\circ\sqrt{U/n}\,g ,
$$
其中 $P_0,P_1$ 是 $J_t,J_{2t}$ 的距离投影。此处用深度至多 $2t$ 的子尺，该范围包含 $t\le s_h<2t$ 的所有代表，且总距离数为 $O(t)$。位移缩小 $1/\sqrt U$ 后由第 2 节成立，最后把平移输入还原。三个矩形各两窗，每窗分配 $2m_1$ 份独立样本，其中 $m_1=\lfloor n/32\rfloor$。总共使用
$$
            \sum_k N_k+2m+2N+12m_1
       \le n\Big(\frac{2}{64}+\frac{2}{16}+\frac{2}{8}+
                           \frac{12}{32}\Big)\le n .
$$

构造联合设计 $\mathcal L z$。前三个矩形在两窗内各用原表标准化位移 $V(z)$ 的对应矩形右乘独立标准圆复高斯再除以 $\sqrt{m_1}$。另有两个确定输入，即 $E(z)_{H_3,H_4}$ 只保留 $J_t$ 的位置，以及 $P_0 z$ 只保留 $I$ 的坐标。于是 $\mathcal L(I-P_0)=0$，期望 Gram 对角，在 $P_1$ 上的对角元至少 $1/8$。确实，$I$ 坐标由最后一项直接读取，$J$ 坐标由 (6) 和各矩形的覆盖读取，转置不改变位移真值。即使两个矩形在转置后读取同一个位置，二者仍分别在不同槽中计数。

前三个矩形各自的输出平方和范数至多 $n/\kappa=cn/U$，输入平方和范数至多 $d$，Frobenius 映射范数至多一。仍取矩形矩界的幂阶十六，因 $\log(4dn)d^{1/16}=o(n/U)$，先选 $c$ 充分小再取 $n$ 充分大，在概率至少一半的共轭不变事件上有
$$
       \|\mathcal L^*\mathcal L-E\mathcal L^*\mathcal L\|
                   \le 1/(32\sqrt U).
$$
令 $R'$ 为 $\mathcal L$ 限于 $P_1$ 的左伪逆，按零延拓，$H'=R'\mathcal L(P_0-P_1)$，可取 $\|R'\|\le4$，$\|H'\|\le 1/(2\sqrt U)$。于是
$$
          \chi\{R'\mathcal L x-H'(P_0-P_1)x\}=\chi x .
$$

应用 [两窗稿](fwd-no-loglog.md) 第 4 节的联合全锥反演。这里把 $x_I$ 的理想平移作为第三份独立平移输入，其系数为第 5 节的 $\sigma_I/\sqrt n$。将六个独立协方差槽、整个 $H_*$ 的矩阵平移、$I$ 坐标平移分别按 $m_1^{-1/2}$、$\sigma_*/\sqrt n$、$\sigma_I/\sqrt n$ 还原，再作上述选择和 $R'$。粗平移的系数为 $\sigma_\circ\sqrt{U/n}\,H'$，所以整体仍为 $O(1/\sqrt n)$。矩形的列选择也合法。具体地，在任一槽中用 $P_{\rm row} X\mathbf P_{\rm col} G$ 代替 $XG$，先给定 $\mathbf P_{\rm col}G$ 将独立的其余复高斯行积分掉。任一张量幂对 $G$ 是全纯多项式，故条件期望正是列限制后的张量幂。Jensen 给出其二次范数不增，再对输出逐槽取行投影。此处每个矩形有独立的辅助矩阵，与第 4 节同一个矩阵重复用在多层的情形有别。

由此按两窗稿可取一个固定的 $\sigma$，使联合反演的平方风险至多原 $\chi x$ 平移规则风险的固定倍数。投影到目标球，依次替换三份理想输入。独立批次保证每一次都可固定其他输入，按第 2 节说明的有限先验法完成。总附加风险 $O(R_0^2/n)$。最后加回中心并使用截尾误差得 (2)，故 (1) 成立。

**常数次序。** 先固定每层 $\epsilon_0$ 和后三块的 $c$ 以保证矩形好事件，再取定向稿和本稿所需的 $a_0$，最后令 $n$ 充分大。各子尺的粗平移常数、第一步 $\sigma_I$、末步 $\sigma_*,\sigma_\circ$ 和总 $\sigma$ 依此选取，逆向信号缩放在它们之后选取。各处都只用固定常数。式 (1) 的含义取决于 $R/n^3$，当这个量发散时仍可能有未消除的对数。
