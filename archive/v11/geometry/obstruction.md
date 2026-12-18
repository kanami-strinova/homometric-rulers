# 一般线性差分的结构障碍

2026-12-17，独立研究札记。沿用 v10 主文记号。以下是关于一类证明方法的反例。**没有证明风险比猜想为假。** 以下推导未形式化。

## 1. 结论

令 $T(z)$ 为 $d$ 阶实对称 Toeplitz 矩阵，$a_h=(2-\mathbf1_{h=0})m_h$，$D_a=\operatorname{diag}(\sqrt{a_h})$，$C=(T_0+3rI/4)_{BB}$。对任意实线性滞后变换 $F\colon\mathbb R^d\to\mathbb R^d$，令
$$
 \kappa_F=\sup_{z\ne0}\frac{\|T(Fz)\|_{\rm op}}{\|T(z)\|_{\rm op}},\qquad
 \Lambda_F=\sup_{z\ne0}\frac{\|C^{-1/2}T(Fz)_{BB}C^{-1/2}\|_F^2}{\|D_a z\|^2}.
$$
只对 $\Lambda_F$ 使用平方，对 $\kappa_F$ 暂不平方。

**命题。** 取充分大整数 $H$，$b=2^{H^8}$，$q=b^{12}$，$D=6q$，$d=4D$，$n=d$，$nr^2=H^4$，$a=-(1+r)(1-H^{-2})/2$，则 $|a|\le1/2$，$\beta=H^3$。存在完全、不全等的同差尺 $A,B$ 和同一个滞后集 $E_0$，$|E_0|\ge b/4$，使得对所有 $F$ 同时有
$$
 \boxed{\displaystyle
 \frac1b\sum_{h\in E_0} F_{hh}^2
 \lesssim \frac{\Lambda_F}{H^4}
 + H\sqrt{\frac{\log b}{b}}\,\kappa_F^2.}
 \tag{1}
$$
常数绝对。交换两尺仍成立。若 $|F_{hh}|\ge c>0$，则 $\max(\kappa_F^2,\Lambda_F)\gtrsim_c H^4$。恒等变换在这里已达同阶。因此通过固定线性 $F$、两侧余弦调制、按对角元素重构并以这两项付费，不能普遍做到 $O(H^3)$。不要求 $F$ 局部、对称、非负或具有差分形式。

同一结论适用于多路调制估计以有界代价作线性平均的情形。具体地，若 $|\sum_j w_{jh}F^{(j)}_{hh}|\ge c$ 对所有 $h\in E_0$ 成立，且存在概率权 $p_j>0$ 使 $\sup_h\sum_j w_{jh}^2/p_j\le C$，则对每个 $h$ 有 $\sum_j p_j(F^{(j)}_{hh})^2\ge c^2/C$。平均式 (1) 即得 $\sum_j p_j(\kappa_{F^{(j)}}^2+\Lambda_{F^{(j)}})\gtrsim_{c,C}H^4$。这个陈述只限制所列付费项，未排除其他重构或非线性比较。

## 2. 一对尺及一个同时有效的随机集合

写 $h_0=3D+4q$，$J=h_0+[1,b]$，先在 $J$ 中按公平独立比特 $\xi_h$ 取 $E$，即 $\xi_h=\mathbf1_{h\in E}$。设 $J_0=h_0+[2H+1,b-2H]$，$E_0=J_0\cap E$。对 $1\le s\le2H-2$，定义
$$
 z^{(s)}_h=\mathbf1_{h\in J_0}\xi_h
 \left(\mathbf1_{\{\xi_{h-s}+\xi_{h+s}\ge1\}}-\frac34\right)
$$
在 $J_0$ 外置零。可以固定一次 $E$，使 $|E_0|\ge b/4$ 且
$$
 \max_{1\le s\le2H-2}\|T(z^{(s)})\|_{\rm op}
 \lesssim\sqrt{b\log b}.\tag{2}
$$
确实，每个分量均值为零。在 $2d$ 阶实对称循环嵌入的每个特征值 $2\sum_h z_h^{(s)}\cos(\pi jh/d)$ 中，改动一个比特最多影响三项，改变不超过 6。逐个揭示 $b$ 个比特，对条件期望鞅使用有界差分不等式，尾概率至多 $2\exp(-c t^2/b)$。对 $2d(2H-2)$ 个量取并集，利用 $\log d\asymp\log b$ 即得 (2)。集合大小的下界也以趋于一的概率成立。这里的随机选择先于 $F$。

仿照主文第 8 节，令 $M=b^5$，
$$
 U=[0,q-4b)\cup[2q+4b,4q-4b)\cup[5q+4b,6q),
 \quad V=[3q/2,3q/2+4b),\quad x_i=3q/2+100bi\quad(1\le i\le M).
$$
取 $U\cup V\cup\{x_1,\ldots,x_M\}$，从中删去所有 $x_i+h-3D$，$h\in E$，所得记为 $R$。区间均为整数区间。因 $bM=o(q)$，插入点在第一缺口，删除点均在最后一段的内部。定义
$$
 A=R+D\{0,1,3\},\qquad B=R+D\{0,2,3\}.
$$
两个外层互为反射，直和表示唯一，故两尺同差。外层支撑不同，反射后又因 $D-1-3q/2$ 落在第二缺口而不能重合。

核对完全性如下。$0\le u\le3q/2$ 由中段内部给出。$3q/2\le u\le4q-32b$ 由第一段与中段给出。$|u-4q|\le32b$ 时，$V+u$ 都在末段并避开全部删除点。$4q+32b\le u\le6q-1$ 时，第一段与末段原有 $\min(u-4q-8b,6q-u)$ 个代表，可能受删除影响时 $u\in[4.5q,5.5q+100bM+b]$，代表有 $q$ 阶，删除点数至多 $bM=o(q)$。故 $R$ 完全，外层取差 $0,1,2,3$ 从而整尺完全。

对 $h\in J$ 只能用外层差 3。低层 $u=h-3D$ 在 $[4q+1,4q+b]$，$U$ 内部无代表，$V$ 的每个起点均有代表，不同 $x_i$ 的删除互不影响。于是
$$
 m_h=4b+M\mathbf1_{h\notin E}\qquad(h\in J).\tag{3}
$$
两尺均含起点整段 $V$，也含对所有 $\ell\in h_0+[1,b]$ 都完整的 $V+\ell$。两处距删除点都有余量。

## 3. 长段迫使对角抵消

令 $u$ 是长度 $H$ 的首个归一化离散正弦向量，$u_j=\sqrt{2/(H+1)}\sin(\pi(j+1)/(H+1))$，$0\le j<H$，其余处延零。设
$$
 w(t)=\sum_j u_j u_{j+t},\qquad w_\ell(k)=w(k-\ell).
$$
其中 $w(t)$ 支持于 $|t|<H$，$0\le w(t)\le1$，且 $\sum_t w(t)^2\asymp H$。最后一点可由 $\sum_t w(t)=(\sum_j u_j)^2\asymp H$ 和柯西不等式得到。

对任意 $x$ 支持在 $E_0$ 内，以及任意 $\ell$ 使 $w_\ell$ 在 $E_0$ 上不恒为零，有
$$
 |\langle w_\ell,Fx\rangle|^2
 \lesssim (\Lambda_F/H^3)\|x\|^2.\tag{4}
$$
每个这样的 $\ell$ 属于 $J$。把正弦窗放在 $V$ 内互相间隔至少一个空位的 $R_*\asymp b/H$ 个位置，记为 $u^{(j)}$，再将其平移 $\ell$ 得到 $v^{(j)}$。两组支撑均落在 $B$ 中。各组中 $C^{1/2}u^{(j)}$ 两两正交，$C^{1/2}v^{(j)}$ 也如此，且其范数平方均为
$$
 1+3r/4-2|a|\cos(\pi/(H+1))\lesssim H^{-2}.
$$
每个 $u^{(j)\top} T(Fx)_{BB} v^{(j)}$ 均精确等于 $\langle w_\ell,Fx\rangle$。在两侧把 $C^{1/2}$ 窗归一化，由这些正交秩一测试和 (3)，
$$
 R_* H^4 |\langle w_\ell,Fx\rangle|^2
 \lesssim\|C^{-1/2}T(Fx)_{BB}C^{-1/2}\|_F^2
 \le 8b\Lambda_F\|x\|^2,
$$
从而 (4) 成立。

令 $D_F=\operatorname{diag}(F_{hh})$，$x_\ell=P_{E_0} D_F w_\ell$，$D_* = \sum_\ell\|x_\ell\|^2\asymp H\sum_{h\in E_0}F_{hh}^2$。对所有整数 $\ell$ 求和，至多 $b+2H$ 个非零项。由 (4) 和 $uv\le (u^2+v^2)/2$，
$$
 \left|\sum_\ell\langle w_\ell,F x_\ell\rangle\right|
 \lesssim \sqrt{b\Lambda_F D_*/H^3},
 \quad
 \left|\sum_\ell\langle w_\ell,F x_\ell\rangle\right|
 \le D_*/2+C b\Lambda_F/H^3.
$$
另一方面展开左侧绝对值里的和得到
$$
 D_*+\sum_{s=1}^{2H-2} R_s A_s,
 \quad
 R_s=\sum_t w(t)w(t+s)\le2H,
 \quad
 A_s=\sum_{h\in E_0} F_{hh}(F_{h+s,h}+F_{h-s,h}).\tag{5}
$$
故
$$
 D_*\lesssim b\Lambda_F/H^3+H^2\max_s|A_s|.\tag{6}
$$

## 4. 有界线性变换不能实现足量抵消

对 $M_\theta z=(z_h\cos(h\theta))_h$ 有 $\|T(M_\theta z)\|_{\rm op}\le\|T(z)\|_{\rm op}$，由对角酉共轭取平均可见。以下 $\mathbb E_\theta$ 为连续均匀平均。在 $z_0=0$ 时
$$
 D_F z=2\mathbb E_\theta M_\theta F M_\theta z,
 \qquad \|T(D_Fz)\|_{\rm op}\le 2\kappa_F\|T(z)\|_{\rm op}.
$$
取 $y_\theta=d^{-1/2}(e^{ij\theta})_{0\le j<d}$，记 $q_k=(d-k)/d$。对 $z=z^{(s)}$，计算
$$
 \begin{aligned}
 &2\mathbb E_\theta\cos(s\theta)\,
 y_\theta^* T(F M_\theta D_F z)y_\theta\\
 &\hspace{1em}=\sum_{h\in E_0}z_h F_{hh}
 (q_{h+s}F_{h+s,h}+q_{h-s}F_{h-s,h}).
 \end{aligned}\tag{7}
$$
因为 $h>s$，零行无贡献，三余弦积分仅在 $k=h\pm s$ 时为 $1/4$。(2) 给出 (7) 绝对值 $\lesssim\kappa_F^2\sqrt{b\log b}$。

由 $\|C\|_{\rm op}\le3$，对单列有
$$
 |F_{kh}|\le3\sqrt{\Lambda_F a_h/a_k}.
$$
若 $h\in E_0$，$k=h\pm s$，则 $k\in J$。当 $k\in E$，定义给出 $z_h=1/4$。若 $k\notin E$，则 $|F_{hh}F_{kh}|\lesssim \Lambda_F\sqrt{b/M}$。把 (7) 里的 $z_h$ 全部改为 $1/4$，总误差至多 $C b\Lambda_F\sqrt{b/M}=C\Lambda_F/b$。又所有 $q_k$ 与 $q_{h_0}=1/12$ 相差至多 $b/d$，因此
$$
 \max_s|A_s|\lesssim \kappa_F^2\sqrt{b\log b}+\Lambda_F/b+\Lambda_F b^2/d.
$$
代入 (6)，除以 $bH$，利用 $H/b^2+Hb/d\lesssim H^{-4}$，即得 (1)。

## 5. 允许保留初估、只转移部分坐标

前四节保留 $b=2^{H^8}$ 的原参数。本节另取 $b=2^{H^{14}}$，其余量仍按第 1 节的定义从 $b,H$ 计算。两种选择均满足前四节所用的 $\log d\asymp\log b$、$bM=o(q)$ 及 $H/b^2+Hb/d\lesssim H^{-4}$，所以 (1) 对两版都成立。

对任意滞后子集 $I$，定义 $\kappa_{F,I}$ 和 $\Lambda_{F,I}$ 时，把两个上确界中的输入都限制在支持于 $I$ 的向量上。令 $P=I^c$，$\delta_I=|E_0\setminus I|/b$。则
$$
 \boxed{\displaystyle
 \frac1b\sum_{h\in E_0\cap I} F_{hh}^2
 \lesssim \frac{\Lambda_{F,I}}{H^4}
 + H\left(\sqrt{\frac{\log b}{b}}+\delta_I\right)\kappa_{F,I}^2.}
 \tag{8}
$$
证明中把第 3 节所有 $E_0$ 换成 $E_0\cap I$。第 4 节改用 $P_I z^{(s)}$，其范数由 (2) 和三角不等式至多为 $C\sqrt{b\log b}+2b\delta_I$。虽然 $F$ 的输出可以不支持在 $I$ 内，但两次调用 $F$ 的输入均在 $I$ 内，因为 $D_F$ 与调制都保持坐标支撑。因此全部证明只需限制范数，得到 (8)。

考察 v10 主文 (20) 和增补稿 (1A) 对保留初估的支出
$$
 A_P=\frac{\log(4d)}{nr^2}\sum_{h\in P}\frac1{m_h}
 \gtrsim H^{10}\delta_I.
$$
若 $\delta_I\ge H^{-5}$，仅 $A_P$ 已有 $H^5$ 阶下界。否则，$|E_0\cap I|\ge b/5$，且 $H(\sqrt{\log b/b}+\delta_I)\lesssim H^{-4}$。只要 $|F_{hh}|\ge c>0$ 在 $E_0\cap I$ 上成立，都有
$$
 \boxed{\displaystyle
 A_P+\kappa_{F,I}^2+\Lambda_{F,I}\gtrsim_c H^4.}\tag{9}
$$
$I$ 为空集时只用 $A_P$。保持同一 $I$ 的多路线性平均也可用第 1 节的柯西不等式。这说明保留 v10 按 $A_P$ 计费的初估并不能让余下的线性路线普遍达到 $O(H^3)$。对新的初估支出或其他重构方式，(9) 不能直接据以判断。

## 6. 边界与后续使用

这对尺排除了把白化和算子球两项同时做到目标量级的**统一线性变换**方案。即使能用某个配对在每个重数格都消去白化峰值，它也可能在球上代价过大。证明无需假定给定算子球内的风险主要来自 $E_0$。事实上 $\sum_{h\in E_0}1/m_h\le1/4$，单独这些坐标用经验平均即可估计到 $O(d/n)$，这也解释了为何不能把 (1) 称为风险本身的反例。其他途径仍可先处理这段坐标，再转移其余坐标，或换用和对角调制不同的重构。
