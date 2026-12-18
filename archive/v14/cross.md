# 跨块协方差可以用高斯平移控制

2026 年 12 月 17 日。v13 后工作稿。此处特意允许另一块的维数远大于样本数。完整比较另见综合稿。以下均为理论统计量，未作计算效率保证。

## 1. 单独的实验

令 $1\le k\le n$，$p_2$ 任意。真实样本矩阵有上块 $U\in\mathbb R^{k\times n}$、下块 $V\in\mathbb R^{p_2\times n}$。各列独立为实中心高斯，单列协方差
$$
 \begin{pmatrix}I_k&X\\X^\top&I_{p_2}\end{pmatrix},\qquad
 X\in\mathbb R^{k\times p_2},\quad\|X\|_{\rm op}\le \kappa .
$$
存在绝对小常数 $\kappa,\lambda>0$ 使如下结论成立。给任意取值于有限维实 Hilbert 空间的有界决策 $f(U,V)$，仅用平移观测
$Y=X+\lambda g_1/\sqrt{2n}$，其中 $g_1$ 逐元独立标准实高斯，可构造单一规则 $Q_f(Y)$，对所有允许的 $X$ 和任意目标向量 $b$ 有
$$
 \mathbb E_X\|Q_f(Y)-b\|^2\le C\mathbb E_X\|f(U,V)-b\|^2
                 +Ce^{-c n}(\|f\|_\infty+\|b\|)^2.                   \tag{1}
$$
右侧原风险保持全样本数。证明关键是截断上块的 Fourier 积分。下块仅用作标准高斯积分变量。

## 2. 规则

记 $R=K\sqrt n$，$K$ 为足够大的绝对常数。先取充分小的绝对常数 $0<\eta<1/8$。上块数据截断到 $\mathcal A=\{\|U\|_{\rm op}\le \eta R/8\}$。给复矩阵 $M$ 定义
$$
 F_f(M)=\int dP(V)\int_{\mathcal A} f(U,V)
 \int_{\|S\|_{\rm op}\le R}\!
 \frac{\exp\{-i\langle S,U-MV\rangle-\frac12
       \operatorname{tr} S^\top(I-MM^\top) S\}}{(2\pi)^{kn}}\ dS\,dU . \tag{2}
$$
$P(V)$ 为标准实高斯律，尖括号为不共轭的双线性配对。频域、上块均为有界集合，下块上的高斯密度可以吸收任意固定紧集的线性指数，故 (2) 整函数。未截断时，其内积分在实 $M=X$ 下是条件密度。取独立标准实 $g_2$，输出 $F_f(Y+i\lambda g_2/\sqrt{2n})$ 的实部，或取给定 $Y$ 的条件平均。故只需证明
$$
 \|F_f(X+\lambda z/\sqrt n)-b\|_{L^2(z)}
 \le C\|f-b\|_{L^2(X)}+C e^{-cn}(\|f\|_\infty+\|b\|),             \tag{3}
$$
$z=(g_1+ig_2)/\sqrt2$ 是标准复高斯。所有积分先按标量解释，再对输出坐标使用同一线性算子。含上确界的误差按向量范数或向量值对偶处理，不产生输出维数。

## 3. 在真值处分析积分

置 $C=I-XX^\top\succeq I/2$，$B=C^{-1}(U-XV)$。在真实分布下，$B$ 与 $V$ 独立，每列为 $N(0,C^{-1})$。令 $S$ 也独立取与 $B$ 相同的分布。分析式 (2) 时，对每个固定 $U,V$ 先按 [积分变形引理](contour.md) 把 $S$ 移到
$$
 T=S-iL(S)B'P(S),\qquad A_*=S-iB',\qquad J=\det(D_S T).
$$
这里 $L,P$ 是引理中的左右光滑截断，$B'$ 将 $B$ 的奇异值 $b_j>R/2$ 替换为 $R-R^2/(4b_j)$，其余不动。记
$$
 q_S=\#\{s_j(S)>R/2\},\quad
 E_B=\sum_{b_j>R/2} b_j^2,\qquad D=B-LB'P .
$$
忽略等号零测集。由该引理，$\|T\|_{\rm op},\|A_*\|_{\rm op}\le2R$，$|J|\le e^{C_1 n q_S}$，
$\|T-A_*\|_F^2\le C_1 R^2 q_S$，$\|D\|_F^2\le C_1(E_B+R^2 q_S)$，$C_1$ 与 $K$ 无关。

式 (2) 在 $M=X$ 处的指数部分等于
$$
 -\tfrac12\operatorname{tr}B^\top C B
 -\tfrac12\operatorname{tr}(S+iD)^\top C(S+iD).
$$
在 $M=X+\Delta$ 处再加
$$
 i\langle T,\Delta V\rangle+\langle TT^\top X,\Delta\rangle
       +\tfrac12\operatorname{tr}T^\top\Delta\Delta^\top T.            \tag{4}
$$
积分改为 $S,B,V$ 的独立概率测度时，两个行列式常数与 $dU=\det(C)^n dB$ 正好抵消。于是所得期望含有因子
$$
 J\,\exp(-i\langle S,CD\rangle+\tfrac12\operatorname{tr}D^\top C D)
 \,\mathbf1_{\|S\|\le R}\mathbf1_{\mathcal A} f(CB+XV,V)
$$
乘以 (4) 的指数。若 $q_S=0$，$E_B=0$，则 $D=0$ 且 $J=1$。

## 4. 复高斯多项式对偶

令 $h$ 是与输出同维的全纯多项式，标准复高斯平方范数至多一。用复单项式正交性测试 (3) 左侧整个函数的 Taylor 系数。即对每个 $z^\alpha$，提取系数再乘 $\alpha!$ 和测试系数的共轭，逐项相加。测试 $h$ 有限，因而无需事先假定整个函数属于平方可积空间。所有有限阶系数可以在 (2) 内提取，等式也可在每个固定 $U,V$ 的积分变形后使用。对 (4) 的指数，代入 $\Delta=\lambda z/\sqrt n$，所得测试向量为
$$
 \mathbb E_{G}\bar h_{\rm coef}\left(
 Z_T+\frac{\lambda}{\sqrt n}T(G+iV)^\top\right),\qquad
 Z_T=\frac{\lambda}{\sqrt n}TT^\top X,                              \tag{5}
$$
$G$ 是独立标准实高斯，与 $V$ 同形，$\bar h_{\rm coef}$ 仅共轭系数。确实对 $G$ 的线性高斯指数求期望正好产生 (4) 最后一项。以下将 $\bar h_{\rm coef}$ 仍写成 $h$。

先在固定 $S,B$ 下对 $V$ 作柯西不等式。$f$ 的因子为
$$
 F_0(B)=\left(\mathbb E_V\mathbf1_\mathcal A\|f(CB+XV,V)\|^2\right)^{1/2}.
$$
另一个因子由 Jensen 后 (5) 的联合二阶矩开根控制。因 $G+iV$ 是正规复高斯，协方差上界为 $2\lambda^2\|T\|^2/n\le8\lambda^2K^2$。取 $\lambda$ 充分小。补齐独立复高斯噪声到方差 $1/36$，全纯性和 Jensen 给出该因子至多
$(\mathbb E_g\|h(Z_T+g/6)\|^2)^{1/2}$，其中 $g$ 为标准复高斯。

设
$$
 H(S,B')=(\mathbb E_g\|h(Z_{A_*}+g/3)\|^2)^{1/2}.
$$
以同样的高斯卷积表示从 $1/36$ 补到 $1/9$，对新增高斯作平移并用似然比的二阶矩，或使用复单项式再生公式，得
$$
 (\mathbb E_g\|h(Z_T+g/6)\|^2)^{1/2}
 \le H(S,B')\,\exp(C_2\|Z_T-Z_{A_*}\|_F^2)
 \le H(S,B')\,\exp(C_3\lambda^2\kappa^2 K^4 n q_S).
$$
最后用 $\|TT^\top-A_*A_*^\top\|_F\le4R\|T-A_*\|_F$。另由 [二次映射引理](quad-Fock.md)，
$$
 \mathbb E_{S,B}[\mathbf1_{\{\|S\|,\|B\|\le R\}}H(S,B)^4]\le C_4.       \tag{6}
$$
负号 $-i$ 不影响结论。这一步用 $\lambda\kappa K$ 足够小。向量值情况对各坐标应用标量结论后在 $L^2$ 用三角不等式求和。

## 5. 处理边缘和超限部分

需要比第 3 节的粗界更小的系数。置 $E_\eta=\sum_{b_j>\eta R} b_j^2$。将 $B$ 分成保留奇异值 $\le\eta R$ 的部分及余部。前者不受 $B\mapsto B'$ 影响，矩阵左右截断至多改变秩 $2q_S$，改变量算子范数至多 $2\eta R$。后者及其压缩的 Frobenius 范数各至多 $\sqrt{E_\eta}$。因此
$$
 \|D\|_F^2\le C_5(\eta^2 R^2 q_S+E_\eta).                             \tag{7}
$$
这里 $C_5$ 是与 $K,\eta$ 无关的常数。记 $u_j,v_j$ 为 $B$ 的奇异向量。当 $b_j>\eta R$ 时，
$u_j^\top CBv_j\ge b_j/2$，而 $\mathcal A$ 要求 $|u_j^\top(CB+XV)v_j|\le\eta R/8$。对所有这些方向，$u_j^\top XVv_j$ 是独立的实正态，方差至多 $\kappa^2$，因为右奇异向量正交。故
$$
 F_0(B)\le \|f\|_\infty\exp[-c_5 E_\eta/\kappa^2].                  \tag{8}
$$

在 $q_S=0,E_\eta=0$ 的区域，前面所有额外指数和 Jacobian 均为一，对 (5) 的测试积分按 $S,B$ 用柯西、用 (6)，至多 $C\|f\|_{L^2(X)}$。在其余区域，用 (7)、(8) 及第 4 节的界，绝对值至多
$$
 \|f\|_\infty\mathbb E\left[
 \mathbf1_{\|S\|\le R}\mathbf1_{\{q_S+E_\eta>0\}} H(S,B')
 \exp\{ (C_1+C_5\eta^2K^2+C_3\lambda^2\kappa^2 K^4)n q_S
                         -D_0 E_\eta\}\right] .                      \tag{9}
$$
$D_0$ 可以通过取 $\kappa$ 小而任意大。固定小 $\eta$，再取 $K$ 充分大，接着取 $\kappa,\lambda$ 充分小。这样 $q_S$ 项括号系数至多 $c_6 K^2/8$，其中 $\Pr(q_S\ge j)\le\exp(-c_6 K^2 n j)$ 对整数 $j\ge1$ 成立，见 [积分变形引理](contour.md)。同时保证 $\eta K$ 足够大。

具体地，将 (9) 中的 $H$ 乘 $e^{-D_0 E_\eta/2}$ 后用柯西不等式。这个因子的平方积分有界，因 $B\mapsto B'$ 的换元密度比至多 $\exp(C_7 E_B)$，见 [奇异值换元证明](quad-Fock.md)，$E_B\le E_\eta$，故用 (6) 即可。另一因子的平方积分分两类。$q_S\ge1$ 时用上述奇异值计数尾界求和，得 $O(e^{-c n})$。$q_S=0,E_\eta>0$ 时用 $E_\eta\ge \eta^2 K^2 n$，仍为 $O(e^{-cn})$。因此 (9) 为 $O(e^{-c'n})\|f\|_\infty$。这里次序很重要，直接用 $\|D\|_F^2\lesssim R^2q_S$ 会失去尾界的指数常数。

取测试多项式的上确界，由复单项式的正交性及完备性，
$$
 \|F_f(X+\lambda z/\sqrt n)\|_{L^2(z)}
 \le C\|f\|_{L^2(X)}+C e^{-cn}\|f\|_\infty.                           \tag{10}
$$

## 6. 常数目标

对 $f\equiv1$，先在 (2) 中积分 $V$，高斯特征函数恰好消去 $MM^\top$ 项，故 $F_1(M)$ 是一个不依赖 $M$ 的实常数。其与一的差至多 $C e^{-cn}$。证明时可取 $X=0$，用第 3 节的变形，此时 $C=I$，$B=U$，积分只涉及 $\|B\|\le\eta R/8$。在 $q_S=0$ 主区域得到 $\Pr(\mathcal A)\Pr(q_S=0)$，其与一之差由高斯矩阵尾界控制。其他区域用 (7)（$E_\eta=0$）和 $q_S$ 的尾界，绝对贡献仍指数小。将 (10) 用于 $f-b$，再加回 $(F_1-1)b$，便得 (3) 和 (1)。也可以将规则除以 $F_1$，这样常数可以精确保留。
