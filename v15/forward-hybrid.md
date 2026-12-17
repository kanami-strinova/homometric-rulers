# 低样本的一条补充判据｜单独处理能量有界的滞后

这是 v14 之后的推导，尚待独立复核。记号沿用 [合并稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md)。下文允许 $n=o(\sqrt d)$，不用跨块积分形变。没有证明所有完整尺都满足这里的条件。

## 1. 命题

取 $a=0,r=1$，同差有序对 $(A,B)$。将滞后分为 $I,J$，固定 $K\ge1$ 和 $0<\gamma\le1$。假设

1. 全参数集上 $\|x_J\|\le K$。例如 $m_h\le M$ 在 $J$ 上成立时，第一列平方和给 $K=\max(1,\sqrt{2M})$，无论 $J$ 有多少项。
2. 在 A 中存在预先选好的子尺 $S\subseteq A$，每个 $h\in I$ 满足 $m_h(S)\ge\gamma m_h$。写 $W_h=(V_{A,h})_{SS}$，仍用原重数归一化，允许 $W_h=0$。
3. 令
$$
 b_A=\left\|\sum_{h\in I\cup J}W_h^2\right\|,\qquad
 b_B=\left\|\sum_{h\in I}V_{B,h}^2\right\| .
$$
若 $n\ge C_{\gamma,K}(1+b_A+b_B+\log^2(4d))$，则
$$
 \boxed{\mathcal M_A(n)\le C'_{\gamma,K}\mathcal M_B(n).} \tag{H}
$$

若两尺均有这样的子尺且去掉 $J$ 的整尺负载都足够低，则互换后也成立。一个容易核对的情形是 $J$ 中各距离在子尺上都消失，且 $\sum_{h\in I}1/m_h=o(n)$。此时 $b_A,b_B\le2\sum_I1/m_h=o(n)$。下文允许 $J$ 仍在子尺上出现。特别注意 $b_A$ 计算中这些残余项没有删去。

## 2. 一个有界均值的有限阶替换

设 $y$ 为实向量，$\|y\|\le K$，有 $N\ge n/3$ 份独立均值为 $y$ 的向量，取 $N\le n$，每份协方差至多 $v I$，$v$ 固定。目标为有界向量 $b$，给定任一有界规则 $f$，记 $D=\|f\|_\infty+\|b\|$。可将以下任一种实验中的规则转为上述独立向量的规则，逐参数平方风险至多
$$
 C\,\mathbb E\|f-b\|^2+C e^{-cn}D^2. \tag{8}
$$

* 观察 $y+\sigma g/\sqrt n$，$\sigma$ 充分大。
* 观察 $n$ 份协方差 $I+\theta L(y)$ 的独立实高斯向量，$L$ 是到实对称矩阵的 Frobenius 收缩，$|\theta|$ 充分小。

常数只需依赖 $K,v$。证明如下。令 $F(y)$ 为原规则的均值，$F_q$ 表示归一化导数。两种实验在 $\|y\|\le K$ 时均满足
$$
 \|F_q(y)\|_{\rm HS}^2\le \mathbb E\|f-b\|^2\,\frac{(n)_q}{q!}\,t^{2q},\qquad q\ge1 ,
$$
其中 $(n)_q$ 是上升阶乘，$t$ 分别取 $1/\sigma$、$2|\theta|$。平移实验用 Hermite 正交即可。协方差实验先取 $|\theta| K\le 1/2$，白化后线性映射范数至多 $2|\theta|$。似然核 $\det(I-UV)^{-n/2}$ 的 $q$ 阶系数在全对称张量上的范数至多 $(n/2)_q/q!$。展开对数再取指数，每个置换 $\pi$ 的系数为 $(n/2)^{\#\mathrm{cycles}(\pi)}/q!$，迹的每个循环只置换底层矩阵下标，算子范数至多一，求和即得。对中心化规则作用系数映射的伴随即可给导数界。

以 $m=\lfloor N/2\rfloor$，取 $F$ 在零处的 $m$ 阶 Taylor 多项式 $P$。每个次数的幂用互异样本张量积的平均估计，均值 $P(y)$。在真值处重展开，含 $k$ 个中心化因子的贡献按 $k$ 元子集平均，不同子集因单独出现的中心化因子而正交。故方差至多
$$
 \sum_{k=1}^m \frac{v^k}{\binom Nk}\|P_k(y)\|_{\rm HS}^2
 \le \sum_{k=1}^m k!(6v/n)^k\|P_k(y)\|_{\rm HS}^2.
$$
代入 $F_k(y)$ 的对应部分由几何级数控制，因 $(n)_k\le(2n)^k$。对余项，$q>m$ 时 $(n)_q/q!=\binom{n+q-1}q\le(7e)^q$，故对 $0\le k\le m$
$$
 \|(F-P)_k(y)\|_{\rm HS}
 \le D\sum_{q>m}\left[2\sqrt{7e}(1+K)t\right]^q .
$$
这里用到 $\binom qk\le2^q$，零点解析展开在稍大球上收敛，协方差情形也可由白化似然核的平方可积级数得到。选定足够小的 $t$，尾项平方乘 $\sum_{k=0}^m k!(6v/n)^k\le(m+1)\max(1,6v)^m$ 仍为 $O(e^{-cn})$。计入零阶偏差即得 (8)。这一证明只用实际向量的均值与协方差上界，允许其分布依赖其他未知参数。

## 3. 从 A 得到带固定噪声的平移风险

前 $2m$ 份 A 数据只留 $S$ 坐标，$m=\lfloor n/4\rfloor$，其余 $N=n-2m$ 份完整数据留给 $J$。令
$$
 D_S(x)=\sum_h x_h W_h,\qquad
 L_G z=D_S(z)G
$$
其中 $G$ 为辅助标准复高斯矩阵，列数 $m$。$W_h$ 彼此正交，平方范数为 $m_h(S)/m_h\le1$。由 [Hermite 估计](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 式 (1)，在概率 $\pi\ge1/2$ 的共轭不变好事件上 $L_{G,I}$ 的最小奇异值至少 $\sqrt{\gamma m/2}$ 且 $\|L_G\|\le\sqrt{2m}$。令 $R_G$ 为 $L_{G,I}$ 的左伪逆，
$$
 H_G=R_GL_{G,J},\qquad
 \|H_G\|\le 2/\sqrt\gamma,\qquad
 R_GL_G x=x_I+H_Gx_J .
$$
$H_G$ 通常是复矩阵。以下用圆对称复高斯处理这个问题。

### 3.1 允许随辅助设计而变的多项式

固定外部实向量 $y$ 和独立辅助随机量。设 $P_G$ 为次数一致有限、系数对好设计有界的全纯向量多项式，允许依赖 $G$。记 $\mathbb E_+$ 为条件于好设计的期望。对前组协方差定义
$$
 \widetilde P(M)=\mathbb E_+ P_G(R_G((M-I)G)).
$$
跟随 [全锥延拓](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) 第 3 节，分别处理实部虚部，或将全锥张量复化。真值处设 $w_G=x_I+H_G x_J$。导数收缩于任意实对称张量 $v$ 后，Cauchy 不等式给
$$
 |\langle\widetilde P_q,v\rangle|^2
 \le\pi^{-1}(2/(\gamma m))^q
  \mathbb E_+\|(P_G)_q(w_G)\|^2\,q!\langle v,K_qv\rangle .
$$
对向量输出逐坐标使用标量式。复系数也可直接对复张量作双线性收缩再取模，核恒等式以 Hermitian 范数成立。故伪逆、白化和散布矩阵唯一性仍适用。存在固定基点的统计量 $\widehat P$，其均值为 $\mathbb E_+P_G(w_G)$，其方差至多
$$
 2\sum_{q\ge1}q!\left(\frac8{\gamma m}\right)^q \mathbb E_+\|(P_G)_q(w_G)\|^2 .
$$
零阶对目标 $b$ 用 Jensen，正阶用圆对称复高斯单项式的正交，得到
$$
 \mathbb E\|\widehat P-b\|^2
 \le2\mathbb E_+\mathbb E_{\xi}\|P_G(w_G+\xi)-b\|^2,\qquad
 \xi\sim {\rm CN}(0,8I/(\gamma m)). \tag{9}
$$
这里复协方差指 $\mathbb E\xi\xi^*$。该步骤没有把 $G$ 当成可从实际数据观测的随机设计。

### 3.2 消去 $J$ 的影响

先假设有独立实平移 $Y_J=x_J+\sigma_J g/\sqrt n$，$\sigma_J$ 足够大供第 2 节使用。另加独立虚部，置 $\widetilde Y_J=Y_J+i\sigma_J g'/\sqrt n$。给定任一实平移规则 $f$，观察噪声为 $\sigma/\sqrt n$，令 $F$ 为其高斯平滑整延拓，$P$ 为其零点 Taylor 截断。条件于这两个实向量，取
$$
 P_G(w)=P(w-H_G\widetilde Y_J,\widetilde Y_J).
$$
代入 (9) 后的输入等于 $x+(\xi-H_G e,e)$，其中 $e=\widetilde Y_J-x_J$。固定好设计，括号内为中心圆对称复高斯，协方差至多 $C_{\gamma,\sigma_J}I/n$。取固定 $\sigma^2\ge 4 C_{\gamma,\sigma_J}$。由复高斯各阶正交及实平移的 Hermite 公式，$P$ 换成 $F$ 后有
$$
 \mathbb E\|F(x+(\xi-H_G e,e))-b\|^2
 \le \mathbb E\|f(x+\sigma g/\sqrt n)-b\|^2.
$$
确实每阶导数范数平方的系数至多 $q!(\sigma^2/n)^q$，零阶是相同偏差。截断可一致取极限，因 $\|x\|\le\sqrt p$，全锥延拓稿第 4 节的导数界给尾部公比至多 $2C_{\gamma,\sigma_J}/\sigma^2\le1/2$。故 (9) 的右边可以统一逼近。用实部并投影回含目标的球即可使规则有界。

最后，后组每份完整样本 $Z$ 给出向量 $(\langle V_{A,h},ZZ^\top-I\rangle)_{h\in J}$，其均值 $x_J$，协方差至多 $8I$，因真协方差范数至多二。固定前组输入和虚部，对以 $Y_J$ 为输入的已投影规则用第 2 节第一种替换，再积分。以 $E(x)$ 为目标并投影到半径 $\sqrt d$ 的球，得到
$$
 \mathcal M_A\le C\mathcal G_{\sigma}+C d e^{-cn}. \tag{10}
$$
辅助随机性可用条件期望消除。空组直接略去。

## 4. 从平移观测达到 B 的风险

设 $D_I,D_J$ 为 B 上的分块映射。$\|D_J(x_J)\|\le K$ 且 $\|D_I(x_I)\|\le1+K$。固定充分小的 $\alpha>0$。生成两组各 $n$ 列的独立协方差数据，协方差分别为
$$
 I+2\alpha D_I(x_I),\qquad I+2\alpha D_J(x_J).
$$
两组相加除以 $\sqrt 2$，即为 B 在 $I_d+\alpha E(x)$ 下的数据，对应原参数集内一点。用 B 的近最优规则减去 $I_d$，投影到半径 $\sqrt d$ 的球，估计 $\alpha E(x)$。分开的两组协方差只用作辅助观测，无需把各自的完整 Toeplitz 矩阵也置于参数集内。

对 $I$ 组用 [似然核](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/kernel.md) 第 2 节和合并稿第 2.1 节。实际检查 $\|2\alpha D_I(Y_I+i\sigma g'/\sqrt n)\|\le1/8$，取 $2\alpha(1+K)\le1/16$，失败概率至多 $1/n$。真值白化后增量至多 $(1/8+1/16)/(1-1/16)<1/4$。白化系数再除以二仍是 Frobenius 收缩，平方和受 $b_B$ 控制，核中噪声系数 $4\alpha\sigma$ 可任意小。于是条件于其余输入的风险至多原风险常数倍加 $Cd/n$。替换后投影回球。

对 $J$ 组用第 2 节第二种替换，取 $\theta=2\alpha$。从 $Y_J=x_J+\sigma g/\sqrt n$ 复制 $n$ 份再在和为零的子空间加独立高斯噪声，该子空间方差为 $\sigma^2$，恰得到 $n$ 份独立的 $N(x_J,\sigma^2I)$ 向量，可取 $v=\sigma^2$。先定第 3 节的 $\sigma$，再选 $\alpha$，没有循环常数依赖。两组平移坐标本来独立。最后除以 $\alpha$，得到
$$
 \mathcal G_\sigma\le C(\mathcal M_B+d/n).
$$
合并稿定理 2 给 $\mathcal M_B\gtrsim d/n$，与 (10) 合即证 (H)。

## 5. 能解决什么

若 $d=j^8,\ n=j^3,\ p\le j^7$，取固定重数上限的 $J$，只需 $b_A,b_B=o(j^3)$ 及固定保留比例，即使 $|J|\gg j^6$ 也可得到常数比较。相比直接对整个设计用谱门槛，本判据允许删去 $J$ 的高负载位置，同时以另一批样本承担有界均值的估计。若 $J$ 的真值能量随 $j$ 无界，或删点同时摧毁某些 $I$ 滞后的大部分代表，论证无法直接应用。

## 6. 一族通过新条件且整尺谱门槛过高的非镜像例子

只为检验适用范围，取 $j=(2t)^4$ 趋于无穷，置
$$
 d=j^8,\quad n=j^3,\quad k=j^{13/4},\quad U=k^2,\quad
 H=j^{3/2}/4,\quad 4UH=d,\quad e=\lfloor 2H/3\rfloor,\quad w=\lfloor H/1000\rfloor .
$$
下面整数区间均含端点。粗位置为 $0,\ldots,H-1$，令
$$
 l=H-6w,\qquad
 C=\big([0,e-1]\setminus[l-e-1,H-1-e]\big)
    \cup[l,l+w-1]\cup[H-w,H-1].
$$
在 $C$ 中，差 $e,e+1$ 均不出现。低段内部差不足 $e$，两端高段的内部差及彼此差也不足 $e$，高段减去 $e,e+1$ 落在被挖去的区间。其他粗差的计数 $M_v$ 皆正，且
$$
 \sum_{0\le v<H,\ v\ne e,e+1}1/M_v=O(\log H).
$$
对 $v<e$，低段至少给 $e-v-2(6w+1)$ 个代表，当 $e-v\le 4(6w+1)$ 时两头均未受缺口影响，给足 $e-v$ 个。对 $e+2\le v\le l$，用 $[l,l+w-1]$ 减去 $[0,l-e-2]$，至少给 $\min(w,v-e-1)$ 个。对 $v>l$，用 $[H-w,H-1]$ 减去低段起点附近，至少给 $\min(w,H-v)$ 个。因 $H/w$ 有界，倒数和如上。

选 $R\subseteq[0,U-1]$，大小至多 $U/(10j)$，对 $1\le s\le U$ 满足
$$
 m_{U-s}(R)\ge \min(s,k),\qquad m_{U-s}(R)\gtrsim s/j^2 .
$$
取充分大绝对常数 $C_0$，保留首尾各 $\lceil C_0 j^2 k\rceil$ 点，再并入以概率 $1/(40j)$ 独立抽取的点。首尾总数为 $o(U/j)$。当 $s\le C_0 j^2 k$ 时全有 $s$ 对。其余正差在全部 $s$ 对中可取至少一半互不相交者，二项下尾及并集界给所需结论。零差由点数下尾给出。

粗位置 $c\in C$ 放 $cU+R$。另置 $y=H-1-3w,\ x=y-e$，添加三块
$$
 xU+[0,k-1],\qquad
 yU+\{k-1+ik:0\le i<k\},\qquad (y+1)U+\{0\}.
$$
三位置均在 $C$ 外。三块和普通块的并记为 $P$。全部粗差 $e,e+1$ 恰为 $(x,y),(x,y+1)$，因 $x-1,x,x+1$ 都在低段缺口，$y,y+1$ 都在高段缺口。故在整段 $E=[eU,(e+1)U]$ 上，$P$ 的差重数为一或二。第一对特殊块用 $k-1+ik-a$（$0\le a<k$）无重叠地覆盖 $0,\dots,U-1$，第二对多给 $U-k+1,\dots,U$。这两对都不向段外贡献。

删去三个特殊块得到 $P_0$。在 $E$ 外 $P_0$ 保留 $P$ 各差的固定正比例。确实，对任一细差 $z$、$|z|<U$，置 $s=U-|z|$。若所用粗差 $v$ 不为 $e,e+1$，则普通贡献至少 $M_v m_{|z|}(R)$。带特殊块的有向粗对至多六个，每对细差贡献至多 $\min(k,s)$，可由普通贡献的六倍控制。对每个距离把所有表示相加即可。段外总倒数和也满足
$$
 \sum_{h\notin E,\ 0\le h<HU}\frac1{m_h(P)}
 \le 2\sum_{v\ne e,e+1}M_v^{-1}\sum_{s=1}^U m_{U-s}(R)^{-1}
 =O(j^2\log^2 j)=o(n).
$$
段外每个非负距离有普通表示。具体地，写为 $qU+z$，$0\le z<U$，若 $q=e+1$ 且 $z>0$，用 $q+1$ 和 $z-U$，其余段外情形直接用 $q,z$。

最后取 $V=\{0,1,3\}$，
$$
 A=4P+V,\qquad B=4P+(3-V).
$$
两尺同差，因表示唯一且低位有向差重数相同。点数 $3|P|\le3HU/(10j)+O(k)\le j^7$，包含 $0,d-1$。它们不同，因为低位 1 只在 A 出现。若它们镜像，则 $P$ 自反射，而 $P$ 在差 $eU$ 的唯一代表从 $xU+k-1$ 出发，反射后左端从 $(H-1-y)U+U-k$ 出发，两者不同。故这对尺非镜像。

取 $J=[4eU,4(e+1)U]$。四的倍数的重数为对应 $P$ 重数的三倍，其他距离为相邻两项的和，约定最末端越界项为零。故 $J$ 上重数至多六，$I$ 上的倒数和仍是 $O(j^2\log^2j)$。两尺各用 $P_0$ 替换 $P$ 作为子尺，$J$ 全部消失；$I$ 中若距离紧邻 $J$，恰有一个相邻项来自 $E$，它至多二，段外项至少一，故仍保留至少 $1/21$ 的比例。于是两方向都满足 (H)。

反过来，对 $J$ 中四的倍数，滞后大于 $d/2$，指示阵平方是点对端点上的对角阵。固定任一低位副本，左边特殊块的 $k$ 个点与右边中间特殊块的 $k$ 个点两两相连，每条边对端点至少贡献 $1/12$。因此 $N_S$ 在半正定序下支配一个至少 $k$ 个对角元为 $k/12$ 的对角阵，$u_S\ge k/12\gg n$。这说明新判据能处理整尺谱门槛不适用的真实同差对。这里的大段稀有距离本身还可能允许直接下界，此例只展示条件的差别，不能作为所有旧方法都失效的例证。
