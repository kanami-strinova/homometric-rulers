# 频带版四段风险的独立核查

2026 年 12 月 17 日，研究草案。本文假定重数表和标记构造已给定，独立核查统计分析。频率性质取自 [v11 中文稿](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v11/four-regimes.tex) 第 2 节。没有在这里验证新重数表的组合构造，也没有作查新或形式化证明。

**结论。** 给出的四段公式在所述假设下成立。上界既可用后验半差，也可直接给出一个不依赖先验的可测估计量。把频带搬回低频时可以精确插值，省掉冻结误差。下界中的窗口共用观测。需要先控制整个编码表对应的距离，再对逐个标签的检验错误率求和。下文用同一组窗口完成两种下界，密集段也不用对全部窗口取并集。

## 1. 条件与放宽

沿用 v11 模型，$T_0$ 主对角为 1，第一副对角为 $a$，$|a|\le1/2$。真值为实对称正定 Toeplitz 矩阵 $T(t)$，$\|T(t)-T_0\|_{\rm op}\le r$，$0<r\le1$。观察 $n$ 个独立中心高斯向量在完整尺 $S$ 上的坐标。滞后重数 $m_h\ge1$。损失为全矩阵平方 Frobenius 误差，滞后权重 $\omega_h=(2-\mathbf1_{h=0})(d-h)$，最坏风险对所有可测规则取下确界记为 $\mathcal M_S$。

取充分大的整数 $q$，$K=\lceil q^{5/2}\rceil$，$L=\log(2K)$，$W=\lceil e^{12q}\rceil$。整数 $b_j\in[1,W]$ 互异，且对所有实向量 $z\in\mathbb R^K$，
$$
 A_q(z)=\sum_{i\le q} z_i^*+\sqrt q\left(\sum_{i>q}(z_i^*)^2\right)^{1/2}
 \lesssim \max_{0\le k<W}\sum_j z_j\cos(2\pi kb_j/W).                  \tag{1}
$$
其中 $z_i^*$ 是绝对值降序重排。这里只用 v11 的 (F1)，不用新概率事件。

设 $U\ge3$ 为整数，载波间隔单位 $H>12U$ 为整数，$C$ 是公共整数平移。以
$$
 p_j=C+Hb_j,\quad E_j=\{p_j,p_j+1,\ldots,p_j+4U\},\quad
 E=\bigcup_{j=1}^K E_j,\qquad h_j=p_j+2U
$$
为例外频带和中心。原提议中 $C=4UD$，$H=64UK^2$，$p_j=4Ue_j$。端点都包含在内，$|E|=(4U+1)K$。只须满足下列条件。

* 所有例外频带包含在 $[7d/12,3d/4]$ 内。原来的 $2d/3+o(d)$ 只需对各带一致成立。
* 在 $|h-h_j|\le U-1$ 的带内中央部分，$1\le m_h\le 3$。整条带上都满足此式当然足够。常数 3 可换成任意固定常数。
* $A=\sum_{h\notin E}1/m_h\lesssim UL/q$。原假设 $A=o(U/\log d)$ 且 $\log d\asymp q$ 足够。
* 中心的观测子矩阵有固定正谱下界 $b_0$。若连续段最长三点，则 $b_0=1-1/\sqrt2$，因为三点路径的邻接矩阵最大特征值为 $\sqrt2$。

则对所有 $n,r,a$，置 $u=nr^2/U$，
$$
 \boxed{\displaystyle
 \frac{\mathcal M_S}{dr^2}
 \asymp \min\left\{1,\sqrt{L/u}+1/q,\ K/u\right\}.}                   \tag{2}
$$
常数只依赖上述固定界。下文放宽版不需另设 $\log d\asymp q$。所有满足条件的同差实现适用同一证明。统计结论本身不保证存在所需重数表。

## 2. 上界的确定性部分

圆周积分以下统一用归一化测度 $d\theta/(2\pi)$。记
$$
 F_B(v)=\frac1B\left|\sum_{j=0}^{B-1}e^{ijv}\right|^2,\qquad
 V_B=2F_{2B}-F_B .
$$
$V_B$ 的乘子在 $|s|\le B$ 上为一，在 $|s|\ge2B$ 上为零，其余介于零与一之间。$\|V_B\|_1\le3$。

### 2.1 取出整个正频带

以单位向量 $(e^{il\theta}/\sqrt d)_{0\le l<d}$ 测试 $T(y)$，得到
$$
 f_y(\theta)=y_0+2\sum_{h=1}^{d-1}(1-h/d)y_h\cos(h\theta),
 \qquad \|f_y\|_\infty\le\|T(y)\|_{\rm op}.
$$
取 $c_d=\lfloor2d/3\rfloor$，$B=\lfloor d/8\rfloor$，令
$$
 G_y(\theta)=e^{i(c_d-C)\theta}
 \left[V_B*(e^{-ic_d(\cdot)}f_y)\right](\theta).
$$
因 $d$ 充分大，$[c_d-B,c_d+B]$ 包含 $E$，且 $c_d-2B>0$。所以负频率和零频率均被除去，
$$
 G_y(\theta)=\sum_j e^{iHb_j\theta}P_{j,y}(\theta)+N_y(\theta),
 \qquad \|G_y\|_\infty\le3\|T(y)\|_{\rm op},                          \tag{3}
$$
$$
 P_{j,y}(\theta)=\sum_{s=0}^{4U}(1-(p_j+s)/d)y_{p_j+s}e^{is\theta}.
$$
余项 $N_y$ 仅含非例外正滞后 $h$ 移到 $h-C$ 的频率，系数为模不超过一的常数乘 $y_h$。没有漏掉两端的 $s=0$ 和 $4U$。系数中不应再乘二，因为取的是余弦的正频率一半。

### 2.2 精确处理复系数和变化的包络

对任意实数 $x$，置
$$
 R_x g(\theta)=\frac1H\sum_{\ell=0}^{H-1}
 V_{4U}\left(\frac{x+2\pi\ell}{H}\right)
 g\left(\theta+\frac{x+2\pi\ell}{H}\right).
$$
该算子关于 $x$ 有周期 $2\pi$。两个 Fejér 核在任意平移的 $H$ 点等距网格上平均均为一，因为最大频率小于 $H$。因此 $\|R_x\|_{\infty\to\infty}\le3$。对于 $0\le s\le4U$，
$$
 R_x(e^{i(Hb_j+s)\cdot})(\theta)=e^{i(Hb_j+s)\theta}e^{ib_jx}.         \tag{4}
$$
事实上展开 $V_{4U}$ 后，只留下 $H\mid (s+t)$ 的核频率 $|t|<8U$。由 $|s+t|<12U<H$，唯一可能是 $t=-s$，而其乘子为一。这里的精确作用避免了对 $P_{j,y}$ 求导。

固定 $\theta$，写
$$
 z_j=e^{iHb_j\theta}P_{j,y}(\theta),\quad x_k=2\pi k/W,\quad
 R_y(\theta)=\max_{0\le k<W}|R_{x_k}N_y(\theta)|,\quad
 M_y(\theta)=\max_j|P_{j,y}(\theta)|.
$$
由 (3)、(4)，$\sum_j z_j\cos(b_jx_k)$ 是 $(R_{x_k}+R_{-x_k})(G_y-N_y)(\theta)/2$。因负角仍落在同一网格上，
$$
 \max_k\left|\sum_j z_j\cos(b_jx_k)\right|
 \le 9\|T(y)\|_{\rm op}+R_y(\theta).
$$
此处相加的是两个复数值，无须对其中一个取共轭。对 $\Re z$ 和 $\Im z$ 各用 (1)，各自的 $A_q$ 均至多为上式右侧的常数倍。对任意实向量 $w$，
$\|w\|_2^2\le\|w\|_\infty A_q(w)+A_q(w)^2/q$。因而
$$
 \sum_j |P_{j,y}(\theta)|^2
 \lesssim M_y(\theta)(\|T(y)\|_{\rm op}+R_y(\theta))
       +q^{-1}(\|T(y)\|_{\rm op}+R_y(\theta))^2 .                    \tag{5}
$$
实部、虚部可用不同的前 $q$ 项，不必比较两种排序。

### 2.3 只积分，不对全部角度取最大

定义平方范数
$$
 J(y)=\sum_{h\notin E}\frac{\omega_h}{d}y_h^2+
           \int M_y(\theta)^2\,\frac{d\theta}{2\pi}+
           \int R_y(\theta)^2\,\frac{d\theta}{2\pi}.
$$
严格说 $\sqrt J$ 为范数。其非退化性来自第一项和各带系数中的 $1-h/d\ge1/4$。由 Parseval 等式、(5) 和柯西不等式，若 $\|T(y)\|_{\rm op}\le2r$，则
$$
 \frac{\|T(y)\|_F^2}d
 \lesssim J(y)+r\sqrt{J(y)}+r^2/q.                                   \tag{6}
$$
上式中 $J$ 仅要求先对固定角度取有限最大值、再积分。若误将 $\int \max_j|P_{j,y}(\theta)|^2$ 换为 $\max_j\|P_{j,y}\|_\infty^2$，一般会额外付出随 $U$ 增长的对数代价。

## 3. 上界的统计部分

### 3.1 直接估计量

记 $\tilde t_h$ 为 $n$ 个样本、$m_h$ 个标记对的乘积平均，$h=0$ 取平方平均。对任意实系数 $c$，令 $v_c=\sum c_h^2/m_h$。观测协方差的算子范数至多为三。单次加权平均是对称二次型，系数在滞后 $h$ 的矩阵元上为 $c_h/[(2-\mathbf1_{h=0})m_h]$，故其 Frobenius 范数平方不超过 $v_c$。白化后特征值平方和至多 $9v_c$。高斯积分和 $-\log(1-x)-x\le x^2$ 对 $|x|\le1/2$ 成立，给出单次中心化二次型的对数矩母函数在 $|s|\le1/(12\sqrt{v_c})$ 上至多为 $18s^2v_c$。对独立平均作指数估计，再把尾界按并集积分，可得对至多 $m$ 个满足 $v_c\le V$ 的实线性形式，
$$
 \mathbb E\max_c |c^\top(\tilde t-t)|^2
 \lesssim V\left[\frac{\log(2m)}n+\frac{\log^2(2m)}{n^2}\right].
                                                                    \tag{7}
$$
事实上单个尾概率至多 $2\exp[-c_0 n\min(x^2/V,x/\sqrt V)]$。复线性形式拆为两项即可。这里没有要求同一样本中不同标记对相互独立。

粗上界直接输出 $T_0$ 或 $T(\tilde t)$。前者风险至多 $dr^2$，后者风险至多 $C d(KU+A)/n\lesssim dKU/n$。以下只须考虑 $u\ge L$。完整性给出 $m_{d-1}=1$，且 $d-1\notin E$，故 $1\le A\lesssim UL/q$。于是 $n\ge UL\gtrsim q$，式 (7) 中至多 $2W$ 个形式时第二项均由第一项的常数倍控制。

在固定 $\theta$，$P_{j,\tilde t-t}$ 的实部、虚部各有 $v_c\le4U+1$，$R_{x_k}N_{\tilde t-t}$ 的实部、虚部各有 $v_c\le9A$。后一项利用 $R_x$ 平移平均的总绝对权重至多为三。分别按 $2K$ 和 $2W$ 个形式应用 (7)，再积分，得到
$$
 \mathbb E J(\tilde t-t)\lesssim (A+UL+Aq)/n\lesssim UL/n.               \tag{8}
$$

在紧凸集 $\{v:\|T(v)-T_0\|_{\rm op}\le r\}$ 上最小化 $J(v-\tilde t)$，令 $\hat t$ 为极小点中欧氏范数最小者。加上 $\epsilon\|v\|_2^2$ 后的目标严格凸且连续，唯一解依数据连续，令 $\epsilon\downarrow0$ 得到上述可测选择。因真值可行，$J(\hat t-t)\le4J(\tilde t-t)$，且 $\|T(\hat t-t)\|_{\rm op}\le2r$。代入 (6) 取期望，
$$
 \mathbb E\|T(\hat t-t)\|_F^2/d
 \lesssim UL/n+r\sqrt{UL/n}+r^2/q
 \lesssim r\sqrt{UL/n}+r^2/q .
$$
最后一步用了 $u\ge L$。与两个粗界合并即为 (2) 的上界。

### 3.2 原提议中后验半差的核查

后验方法也成立。给任意有限先验，条件于数据独立抽取两个后验副本 $t,t'$，置 $X=(t-t')/2$。则 $\|T(X)\|_{\rm op}\le r$，贝叶斯风险为 $2\mathbb E\|T(X)\|_F^2$。记 $a_h=(2-\mathbf1_{h=0})m_h$，下标 $a$ 表示该加权内积。对 $\|T(v)\|_{\rm op}\le r$，$n\langle v,\tilde t-t\rangle_a$ 对应的单次白化矩阵算子范数至多三，Frobenius 范数至多 $3\|v\|_a$。上面的矩母函数计算和对两个后验副本用柯西不等式，给出
$$
 \mathbb E \exp[s n\langle v,X\rangle_a]
 \le \exp(18ns^2\|v\|_a^2),\qquad |s|\le1/12 .
$$
给定正概率事件 $B$，代入固定向量 $v=\mathbb E[X\mid B]$ 和 $s=1/36$，条件 Jensen 不等式给出 $n\|v\|_a^2\le72\log(1/\Pr(B))$。以 $c^\top X$ 的单侧尾事件为 $B$，再对另一侧重复，有
$$
 \Pr(|c^\top X|\ge x)\le 2\exp[-nx^2/(72\sum c_h^2/a_h)] .
$$
因而同样有 $\mathbb EJ(X)\lesssim UL/n$，不出现 (7) 的第二项。用 (6) 和 [v11 后验稿第 4 节](https://github.com/kanami-strinova/homometric-rulers/blob/v12/v11/posterior.md) 的有限先验过渡即可。直接估计量的证明不依赖该过渡。

**进一步放宽。** 由后验方法，只要 $\sum_{h\notin E}\omega_h/(dm_h)\lesssim UL$，并且在 $|h-c_d|<2B$ 且 $\operatorname{dist}(h-C,H\mathbb Z)<8U$ 的非例外滞后上有 $\sum 1/m_h\lesssim UL/q$，结论不变。因为第一项只需要加权和，$R_xN_y$ 在上述区域之外的乘子严格为零，见 (4) 的推导。这样允许余下滞后的未加权倒数和更大。

## 4. 下界共用的频带编码

设 $J_0=\lfloor(U-1)/2\rfloor$。当 $U\ge3$ 时 $J_0\asymp U$。对 $1\le\ell\le J_0$ 定义
$$
 B_\ell(\theta)=\frac{F_U(\theta-2\pi\ell/U)+F_U(\theta+2\pi\ell/U)}{2U}.
$$
每个窗口实偶、非负。由 $\sum_{a=0}^{U-1} F_U(\theta-2\pi a/U)=U$，且 $\pm\ell$ 在所选范围中互不重复，
$$
 \sum_\ell B_\ell(\theta)\le1/2,\qquad
 [e^{is\theta}]B_\ell(\theta)=
 \frac1U(1-|s|/U)_+\cos(2\pi\ell s/U).                              \tag{9}
$$
这里 $[e^{is\theta}]$ 表示 Fourier 系数。上界用一也足够。

取实表 $\gamma=(\gamma_{\ell j})$ 和 $\lambda>0$，令扰动滞后向量 $z(\gamma)$ 对应三角多项式
$$
 f_\gamma(\theta)=2\lambda\sum_{\ell=1}^{J_0}B_\ell(\theta)
                              \sum_{j=1}^K\gamma_{\ell j}\cos(h_j\theta).
$$
$z_h$ 是该多项式的第 $h$ 个 Fourier 系数，$h\ge0$。正频率只有 $h_j+s$、$|s|\le U-1$，这些频率位于各带内部且互不重叠。负频率不混入正频率。因此
$$
 z_{h_j+s}(\gamma)=
 \frac{\lambda}U(1-|s|/U)
       \sum_\ell \gamma_{\ell j}\cos(2\pi\ell s/U),\qquad |s|\le U-1.    \tag{10}
$$
由对任意向量积分其相应多项式的模平方，可知 $\|T(z(\gamma))\|_{\rm op}\le\|f_\gamma\|_\infty$。以下总令 $\|f_\gamma\|_\infty\le r/4$，以 $T_*+T(z(\gamma))$ 为真值，其中 $T_*=T_0+rI/2$。此时相对中心距离至多 $3r/4$，全矩阵支配 $T_0+rI/4$，观测矩阵支配 $b_0 I$。

### 4.1 先比较完整编码表的距离

取连续 $U$ 个整数
$$
 I_U=\{-\lfloor U/2\rfloor,\ldots,\lceil U/2\rceil-1\}.
$$
它们恰好遍历模 $U$ 的各个剩余类，且 $1-|s|/U\ge1/2$，包括 $U$ 为偶数时的 $-U/2$。由 $\ell$ 的取值排除了零频和偶数时的 Nyquist 频率，
$$
 \sum_{s\in I_U}\cos(2\pi\ell s/U)\cos(2\pi\ell' s/U)
 =\frac U2\mathbf1_{\ell=\ell'} .
$$
记 $\Delta\gamma=\gamma-\gamma'$，则由 (10) 得
$$
 \|z(\gamma)-z(\gamma')\|_2^2\ge\frac{\lambda^2}{8U}\|\Delta\gamma\|_F^2,\qquad
 \|T(z(\gamma))-T(z(\gamma'))\|_F^2
 \ge\frac{d\lambda^2}{16U}\|\Delta\gamma\|_F^2.                       \tag{11}
$$
第二式用 $\omega_h\ge d/2$。对于任意矩阵估计量，在整个有限模板集合中选 Frobenius 距离最近者 $\widehat\gamma$，平局预定顺序。三角不等式给出样本逐点损失至少为 $d\lambda^2\|\widehat\gamma-\gamma\|_F^2/(64U)$。这个步骤避免了把重叠的窗口误当成各占独立坐标。

### 4.2 再比较一个标签引起的相对熵

若两表只在一个格子相差 $\Delta$，则由 (10) 和中央频带的 $m_h\le3$，
$$
 \|(T(z(\gamma))-T(z(\gamma')))_{SS}\|_F^2
 \le 6(2U-1)\lambda^2 \Delta^2/U^2\le12\lambda^2\Delta^2/U.
$$
对观测协方差 $V,V'\succeq b_0 I$，沿两者间线段对 $-\log\det$ 作二阶展开，
$$
 D(P_V\Vert P_{V'})\le\frac{n}{4b_0^2}\|V-V'\|_F^2.
$$
其中 $P_V$ 是 $n$ 样本联合分布。因而每个单格改变的相对熵至多
$$
 C n\lambda^2\Delta^2/U.                                               \tag{12}
$$
所用两个端点都必须可行。以下两种下界的比较只在可行端点之间进行。

## 5. 前两段的稀疏下界

若 $u\le q^2L$，置 $k=\lceil\sqrt{u/L}\rceil$，则 $1\le k\le q$。从 $K$ 个频带划出 $k$ 个互不相交、各含 $m=\lfloor K/k\rfloor$ 个频带的组。每一行 $\ell$、每一组独立均匀选一个频带，把对应格子置一，其余置零。取 $\lambda=cr/k$，固定足够小的 $c>0$。每行内余弦和的绝对值不超过 $k$，由 (9) 可行，删去任意一个选中的格子仍可行。

固定一个行组标签，把所有其他标签的真值提供给解码者。该标签仍在 $m$ 个位置中均匀。在其他标签固定时，把该组对应的一个格子删去作为全部 $m$ 个候选共同的参考分布。由 (12) 和相对熵分解，条件互信息至多
$$
 C n\lambda^2/U=C c^2u/k^2\le C c^2L .
$$
因为 $k\le q$，$\log m\gtrsim L$，取 $c$ 充分小，Fano 不等式给出该标签平均判错率至少 $1/2$。不看额外信息的全局最近模板解码也满足这一错误率下界。每个错误标签令 $\|\widehat\gamma-\gamma\|_F^2$ 增加二，所有标签总计 $J_0 k$ 个。用 (11) 的解码推论，在同一个先验下求和得
$$
 \mathcal M_S\gtrsim (d\lambda^2/U)J_0 k
 \asymp dr^2/k
 \asymp dr^2\min(1,\sqrt{L/u}).                                      \tag{13}
$$
即使同一组内不同窗口重复选择同一频带，上述步骤仍然成立。

## 6. 后两段的密集下界

原提议的所有滞后独立符号方案在 $\log d\asymp q$ 时成立，只需按 $|E|=(4U+1)K$ 取幅度 $c\min(r/\sqrt{|E|q},1/\sqrt n)$，对 $2d$ 个循环特征值用 Hoeffding 不等式。下面给出同样简短的另一证明，只需 $\log W=O(q)$，并放宽为仅中央频带重数有常数上界。

每一行独立取 $K$ 个独立公平符号 $\epsilon_{\ell j}$。先逐行检验
$$
 \left\|\sum_j\epsilon_{\ell j} e^{ib_jx}\right\|_{\infty,x}
       \le C_1\sqrt{Kq}.                                              \tag{14}
$$
单行失败概率至多 $1/16$。事实上频率至多为 $W$，在 $8W$ 个等距点用 $V_W$ 精确插值，连续上确界至多为网格最大值三倍。在任一网格点，对实部和虚部分别用 Hoeffding 不等式，故失败概率至多 $32W\exp(-C_1^2q/36)$，取固定 $C_1$ 足够大即可。即便 $b_j=W$ 也在插值核的平顶上。

通过的行保留符号，未通过的行全部改为零，得到 $\gamma$。不把整张表按所有行都通过的事件重新归一化。因 $h_j=C+2U+Hb_j$，通过行的余弦和绝对值至多为 (14) 左端。由 $\sum B_\ell\le1/2$，取
$$
 \lambda=c\min\{r/\sqrt{Kq},\sqrt{U/n}\}
$$
即可使全部修改后的模板可行。固定一格 $(\ell,j)$，把原符号立方按只翻转该格的边配对。至少 $7/8$ 的边在该行的两端都通过 (14)，不需要其余行都通过。每条这样的边在修改后仅一格相差二，(12) 给出相对熵至多 $C n\lambda^2/U\le Cc^2$。取 $c$ 足够小，Pinsker 不等式给出总变差至多 $1/2$，沿边两端平均判错率至少 $1/4$。

以最近模板中对应格子的正负号检验，若该格为零则约定任一符号。对上述好边，判错一定使该格的平方误差至少为一。将原立方各边平均，再对 $J_0K$ 个格子求和，(11) 给出
$$
 \mathcal M_S\gtrsim (d\lambda^2/U)J_0K
 \asymp d\min\{r^2/q,KU/n\}.                                        \tag{15}
$$
这一步允许不同原始符号表映到同一模板，因为在每个坐标方向只对两端通过的边作检验。没有随 $U$ 增长的并集代价。

## 7. 合并与检查

由 $q^2 L=o(K)$，(13)、(15) 和第 3 节的上界给出
$$
 \frac{\mathcal M_S}{dr^2}\asymp
 \begin{cases}
 1,&u\le L,\\
 \sqrt{L/u},&L\le u\le q^2L,\\
 1/q,&q^2L\le u\le Kq,\\
 K/u,&u\ge Kq.
 \end{cases}
$$
即 (2)。在 $q^2L\le u\le K$，只向每带中 $|h-h_j|<U$ 的坐标均分 $r^2/3$，则单项不超过 $1/(3n)$。故坐标预算 $G\asymp dr^2$，高估 $\asymp q$ 倍。结合 v12 的单路径下界，观测谱有统一正下界时，这个损失也适用于最优仿射样本协方差规则。它不意味着两把同差尺真实风险比增长。

### 对接给定的点数预算

采用[另稿的整数构造](review-lift-mask.md)时，须区分记号。该稿粗长度 $H_{\rm coarse}=\lfloor d/(4U)\rfloor-1$，在本稿取 $C=4U\lfloor 2H_{\rm coarse}/3\rfloor$，$H=64UK^2$。按该稿的计数，所有频带满足所需的重数和位置。其掩码为 $\{0,1,3\}$，故 v11 第 3 节的生成多项式证明仍能保证整张同差表的每个实现连续段至多三点。具体地，令 $\beta+\beta^3=1$，$0<\beta<1/\sqrt2$。同差多项式乘积在 $-\beta$ 处为零，故必要时反射后 $p_S(-\beta)=0$。常数项为一，缺一次或三次项均无法抵消它，因为高奇次幂和 $\beta^5/(1-\beta^2)<\beta^3$。逐次减去最小幂乘 $1+z+z^3$ 即把尺分解成不交平移。平移量间距至少四，连续段长至多三。

特别取 $d=j^8$、$q=\lfloor\log j/20\rfloor$、$U=\lfloor j^5/K\rfloor$、$n=j^5$、$r=1$，则
$$
 u=\frac{j^5}{\lfloor j^5/K\rfloor}=K(1+o(1)),\qquad
 \mathcal M_S\asymp d/q,\qquad G\asymp d .
$$
这里 $u$ 可能略大于 $K$，不应机械代入 $u\le K$。对充分大的 $j$，$u\le(2-1/U)K$，所以中央 $(2U-1)K$ 个坐标仍足以均分 $r^2/3$。因此该点的最优仿射样本协方差规则相对最优可测规则损失 $\asymp\log j$，同一重数表中任意两把尺的真实极小极大风险比却是常数量级。

**代数抽查。** 在 $U=3,4,5,8,11,16,31,32$ 上，取 $H=12U+1$，用频率 $b=1,2,5,11,17$，偏移 $s=0,1,2U,4U-1,4U$，角度 $2\pi k/17$ 的十七个网格点，直接计算 (4) 的复乘子，最大绝对误差小于 $1.2\times10^{-11}$。同一组 $U$ 上，按 $2/U$ 归一化后的中央余弦 Gram 矩阵与单位阵最大元误差小于 $4.2\times10^{-15}$。另在圆周 $2\pi p/263$、$0\le p\le263$ 核查 (9) 所用的等距平均恒等式，归一化误差小于 $5.0\times10^{-14}$。这些是插值、窗口和端点的有限抽查，未模拟极小极大风险，也未检验重数表存在性。

## 8. 附加结论，频带模型中的多项式次数

[单频版本的新下界](review-degree.md) 可以推广到这里，尽管每个频带都包括许多滞后。下文证明需要的是沿每个窗口方向的多项式条件，只在单个滞后方向成立的假设不应直接套用。

固定 $A_0\ge1$。假设原始观测数据的总次数至多为 $D$ 的多项式估计量有最坏风险 $R\le A_0 d r^2/s$，其中
$$
 s_0(A_0)\le s\le q,\qquad s^2L\le u=nr^2/U\le 2K.
$$
则
$$
 \boxed{\displaystyle D\gtrsim_{A_0}
 \frac{sL}{\log(e+u/(s^2L))}.}                                      \tag{16}
$$
因此，取 $s=q$ 时，平台左端 $u\asymp q^2L$ 的近最优多项式须有 $\Omega(\log j\,\log\log j)$ 次数，而第 7 节的 $n=j^5,r=1$ 检验点须有 $\Omega(\log j)$ 次数。这里指第 7 节所列 $d=j^8$ 等具体参数。没有给出任意算法运行时间下界或全模型下的匹配充分次数。

### 8.1 把矩阵估计转成窗口系数估计

取 (10) 中 $\lambda=1$，用任意实表 $\vartheta$ 代替 $\gamma$，记线性映射 $\mathcal T\vartheta=T(z(\vartheta))$。在每一行都满足 $\|\vartheta_{\ell,\cdot}\|_1\le r/8$ 时，由 (9) 知 $\|\mathcal T\vartheta\|_{\rm op}\le r/8$，故 $T_*+\mathcal T\vartheta$ 可行。由 (11)，$\mathcal T$ 对 Frobenius 范数的最小奇异值至少为 $\sqrt{d/(16U)}$。将估计矩阵减 $T_*$，再用最小二乘左逆，所得估计表 $\widehat\vartheta$ 满足
$$
 \sup_\vartheta\mathbb E_\vartheta\|\widehat\vartheta-\vartheta\|_F^2
 \le16UR/d\le16 A_0 U r^2/s                                      \tag{17}
$$
其中上确界限于上述逐行约束。每一格的估计仍是总次数不超过 $D$ 的数据多项式，因此沿任一格的真实系数变化，其均值为次数不超过 $m=\max(1,\lfloor D/2\rfloor)$ 的实多项式。这由高斯配对公式直接得到。

### 8.2 每一行单独处理越界

置 $\tau=r/s$、$H_0=s/16$、$a_1=10^6 A_0$，令 $s_0(A_0)$ 足够大使 $H_0\ge16a_1$。每一格 $i=(\ell,j)$ 独立抽取标记 $\xi_i\sim\operatorname{Bernoulli}(p)$，$p=s/(256 a_1 K)$，另独立抽取 $Z_i$，其分布 $\nu$ 由等质量两部分组成。一部分是 $a_1$ 处的点质量，另一部分在 $[-H_0,H_0]$ 上密度正比于 $(1+z^2)^{-2}$。生成原始表 $w_i=\tau\xi_i Z_i$。每行绝对值和超过 $r/8$ 时只将该行置零，得到始终可行的 $\vartheta$。

令 $B_i$ 表示第 $\ell$ 行除 $i$ 外的原始绝对值和至多 $r/16$。因为原始每行绝对值和的期望至多 $r/64$，有 $\Pr(B_i)\ge3/4$。此事件不看 $\xi_i,Z_i$。在 $B_i$ 上，令第 $i$ 格改为任意 $\tau z$、$|z|\le H_0$，该行都不会被置零，且其他行的处理不变。这是无需对 $U$ 行取并集的原因。

按 $M_0^{-1}\sum_i\mathbf1_{B_i}\,d\Pr$ 对格子和其余原始表项取平均，记为 $\mu$，其中 $M_0=\sum_i\Pr(B_i)\ge3KU/16$。定义
$$
 F(z)=\mathbb E_\mu\mathbb E_z[\widehat\vartheta_i/\tau],
$$
内层期望对应第 $i$ 格为 $\tau z$ 的可行真值。此为次数至多 $m$ 的多项式。分别使用 $\xi_i=1$ 和 $\xi_i=0$ 时的共同真值表，按 (17) 求和并用 Jensen 不等式，
$$
 \begin{aligned}
 \int |F(z)-z|^2\,d\nu(z)
 &\le\frac{16 A_0 U r^2}{s\tau^2pM_0}\le 22000 A_0 a_1,\\
 \mathbb E_\mu\mathbb E_0|\widehat\vartheta_i/\tau|^2
 &\le\frac{16 A_0 U r^2}{s\tau^2(1-p)M_0}\le 120 A_0 s/K .
 \end{aligned}                                                      \tag{18}
$$
具体地，第一式的分子用 $\sum_i\mathbf1_{B_i}\xi_i\mathbb E_\vartheta|\widehat\vartheta_i-\vartheta_i|^2$ 控制，第二式用 $1-\xi_i$ 替换 $\xi_i$。二者对同一张处理后的表计一次总风险。点质量和连续部分分别蕴含
$$
 F(a_1)\ge a_1/2,\qquad
 \int_{-H_0}^{H_0}\frac{|F(z)|^2}{(1+z^2)^2}\,dz\le C_{A_0}.          \tag{19}
$$

### 8.3 高阶系数中的有效样本数

固定 $\mu$ 所选中心，以 $V$ 表示 $z=0$ 的观测协方差，以 $D_i$ 表示该格系数每改变一单位的观测协方差变化量。由第 4.2 节的平方距离计算，$\|D_i\|_F^2\le12/U$。设 $\lambda_b$ 为 $V^{-1/2}D_iV^{-1/2}$ 的特征值，则 $\sum_b\lambda_b^2\le12/(b_0^2 U)$。这里无需方向的秩有常数上界。记 $L_z$ 为 $n$ 个样本相对 $z=0$ 的似然比。白化后逐个特征方向积分，在零附近有
$$
 \mathbb E_0 L_zL_w
 =\prod_b(1-\tau^2 zw\lambda_b^2)^{-n/2}
 \preceq (1-12\tau^2 zw/(b_0^2 U))^{-n/2}.
$$
符号 $\preceq$ 仅在这一式中表示关于 $zw$ 的幂级数逐项比较。取对数后用 $\sum_b\lambda_b^{2j}\le(\sum_b\lambda_b^2)^j$，再对非负系数幂级数取指数即得。似然比任意固定阶导数在足够小的邻域可用多项式乘 $\exp(\epsilon\|X\|^2)$ 控制，白化后取 $\epsilon<1/4$，故允许在二阶矩中取系数。用 (18) 和柯西不等式，
$$
 |[z^j]F|
 \le\sqrt{120 A_0 s/K}\,\binom{n+j-1}{j}^{1/2}
 \left(\frac{\sqrt{12}\,\tau}{b_0\sqrt U}\right)^j.                \tag{20}
$$
此处只把负二项展开的指数 $n/2$ 放宽到 $n$。因此有效尺度是 $v=n\tau^2/U=u/s^2$。

取 $D_0=\log(e+v/L)$，$J=\lfloor\delta L/D_0\rfloor$。由 $v\ge L$，$1\le j\le J$ 时均有 $j\le n$。将 (20) 乘 $a_1^j$，用 $\binom{n+j-1}j\le(2en/j)^j$、$x\log(C_{A_0}v/x)$ 在 $0<x\le L$ 上递增以及 $\sqrt{s/K}\lesssim e^{-3L/10}$，可得
$$
 \sum_{j=0}^{J}|[z^j]F|a_1^j
 \le C_{A_0}\sqrt{s/K}(J+1)
 \exp\left\{\frac{\delta L}{2}[\log(C_{A_0}/\delta)+2]\right\}=o(1).
                                                                    \tag{21}
$$
这里 $\delta>0$ 取仅依赖 $A_0$ 的足够小常数。

### 8.4 从解析界到次数

对奇数 $M$ 定义
$$
 B_M(z)=\bigl(1-(z/H_0)^2\bigr)
 \left(\frac{\sin(M\arcsin(z/H_0))}{M z/H_0}\right)^2,\qquad
 G_M(z)=B_M(z)F(z).
$$
在零处取连续延拓。$B_M$ 为次数至多 $2M$ 的偶多项式。记 $N=m+2M$。由 (19) 和变量代换 $z=H_0\sin x$，
$$
 \frac1{2\pi}\int_0^{2\pi}|G_M(H_0\sin x)|^2dx
 \le\frac{C_{A_0}}{H_0}\max\left(1,(H_0/M)^4\right).
$$
因为平方窗中正弦比的四次幂在实区间上至多 $\min(1,(H_0/(M|z|))^4)$，额外因子 $(1-(z/H_0)^2)^2$ 吸收换元奇性。对次数不超过 $N$ 的三角多项式用 Parseval 等式和柯西不等式，再代 $x=\arcsin(z/H_0)$，有
$$
 \sup_{|z|\le R_0}|G_M(z)|
 \le C_{A_0}\sqrt{(2N+1)/H_0}\max(1,(H_0/M)^2)
       \exp(2N R_0/H_0),\qquad R_0\le H_0/2 .                       \tag{22}
$$

先取 $M$ 为不小于 $H_0/(4a_1)$ 的最小奇数。$B_M(a_1)\ge1/2$，且在复盘 $|z|\le2a_1$ 上 $|B_M(z)|\le C$，因为 $M\le3H_0/(8a_1)$ 且 $|\arcsin(z/H_0)|\le2|z|/H_0$。故 $B_M$ 的系数按 $a_1^j$ 加权的绝对值和有常数上界。用 (21) 控制 $G_M$ 的零至 $J$ 阶，用 (22) 在 $R_0=2a_1$ 的柯西系数界控制后续各项，
$$
 a_1/4\le |G_M(a_1)|
 \le o(1)+2^{-J}C_{A_0}\sqrt{1+m/s}\exp(C_{A_0}m/s).
$$
若 $J$ 大于只依赖 $A_0$ 的常数，便有 $m\gtrsim_{A_0}sJ$。

最后即使 $J$ 很小，也有 $m\gtrsim_{A_0}s$。由 (20) 和 $u\le2K$，
$$
 |F(0)|\lesssim_{A_0}\sqrt{s/K}=o(1),\qquad
 |F'(0)|\lesssim_{A_0}\sqrt{u/(Ks)}\lesssim_{A_0}s^{-1/2}.
$$
若 $m>H_0/(16a_1)$ 已足够。否则改取 $M$ 为不小于 $m$ 的最小奇数，$M\le2m\le H_0/(8a_1)$。此时仍有 $B_M(a_1)\ge1/2$，且 $G_M(0)=F(0)$、$G_M'(0)=F'(0)$。在 (22) 取 $R_0=H_0/(4M)\ge2a_1$，因 $N\le3M$ 得上界 $C_{A_0}(H_0/M)^{3/2}$。由柯西系数界，二次及以上项在 $a_1$ 的绝对贡献之和至多
$$
 2 C_{A_0}(H_0/M)^{3/2}(4M a_1/H_0)^2
 \le C'_{A_0}\sqrt{M/H_0}.
$$
取 $s_0(A_0)$ 足够大，常数项和一次项之和的绝对值不足 $a_1/8$。结合 $G_M(a_1)\ge a_1/4$，得 $M/H_0\gtrsim_{A_0}1$，故 $m\gtrsim_{A_0}s$。两种情形合并即得 (16)。这一步只用同一个分析窗，不需要把单滞后条件当作窗口方向的多项式条件。
