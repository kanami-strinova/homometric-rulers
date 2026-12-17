# 单侧高斯设计足以作逆向比较

2026 年 12 月 17 日，v15 发布后的研究草稿。本引理只用高斯卷积、条件 Jensen 不等式和高斯平移的 Hermite 展开。它直接处理任意长方形的跨块，不要求两个端点的设计范数同时有界。以下给出与 Toeplitz 无关的形式。

## 1. 实验与定理

给定实仿射映射 $C(x)=C_0+A(x)$，从 $\mathbb R^D$ 到 $\mathbb R^{l\times k}$，$A$ 为线性部分，延拓到复数时按复线性。对所有允许的 $x$ 设 $\|C(x)\|_{\rm op}\le\kappa$。样本实验观察 $U\in\mathbb R^{k\times n}, V\in\mathbb R^{l\times n}$，各列独立服从中心高斯，协方差
$$
 \begin{pmatrix} I_k&C(x)^\top\\ C(x)&I_l\end{pmatrix}.
$$
已知 $U$ 后，$V$ 的条件均值是 $C(x)U$，各列条件协方差是 $R=I_l-C(x)C(x)^\top$。

平移实验给出 $Y=x+\sigma g/\sqrt n$，$g$ 是标准实高斯向量，$\sigma>0$。对实标准高斯矩阵 $U$，定义
$$
 {\cal D}=\{u:\ \sup_{\|z\|_2\le 1}\|A(z)u\|_F\le b\sqrt n\},
 \qquad q=\Pr(U\in{\cal D})>0 .
$$
对实 $u$，上确界取实或复相同。若
$$
                    3\kappa^2+8 b^2\sigma^2\le1,                  \tag{1}
$$
则对任意取值于有限维实欧氏空间的有界 Borel 规则 $f(U,V)$，有只用平移观测的单一规则 $Q_f(Y)$，对每个真值及任意目标向量 $v$ 同时满足
$$
       \mathbb E_x\|Q_f(Y)-v\|^2
       \le q^{-2}\mathbb E_x\|f(U,V)-v\|^2.                        \tag{2}
$$
目标可以依赖参数，常数规则精确保留。若 $q\ge1/2$，代价至多四倍。设计集合只涉及线性部分。此结论不要求 $k\le n$，也不要求 $A(g)/\sqrt n$ 的算子范数小。

## 2. 统计量

用 $\langle\cdot,\cdot\rangle$ 表示无共轭的双线性 Frobenius 配对。给定 $u$，对复矩阵 $m$ 定义整函数
$$
 F_u(m)=\mathbb E_{V_0} f(u,V_0)
           \exp\{\langle m,V_0\rangle-\tfrac12\langle m,m\rangle\},
$$
其中 $V_0$ 有独立标准实高斯条目。在实点这是标准方差、均值为 $m$ 的平滑。取 $g'$ 为与 $g$ 独立的标准实高斯向量，$u,w$ 是两个独立的标准实高斯 $k\times n$ 矩阵，各自条件于落在 $\mathcal D$，与其余变量独立。令
$$
 Q_f(Y)=\operatorname{Re}\mathbb E_{g',u,w}
 F_u\left(C(Y+i\sigma g'/\sqrt n)(u+iw)\right).                     \tag{3}
$$
在积分不绝对收敛的输入处定义为零。下文给出平方可积性，因而这一约定对每个真值都只涉及零测集。也可以先在估计量外层作闭凸投影。

## 3. 两个高斯事实

对上文的正定实矩阵 $R$，令
$$
 H_u(t)=\mathbb E_{V\mid U=u,x}
 (f(u,V)-v)\exp\{\langle t,R^{-1}(V-Cu)\rangle
                        -\tfrac12\langle t,R^{-1}t\rangle\},
$$
其中 $C=C(x)$，此函数仅在证明中使用。$H_u$ 是整函数，且
$$
 \|H_u(t)\|\le(\|f\|_\infty+\|v\|)
          \exp\{\tfrac12\|R^{-1/2}\operatorname{Im}t\|_F^2\}.
$$
取独立标准实高斯矩阵 $B$，与 $u$ 同形。实高斯卷积及整函数唯一性给出
$$
 F_u(Cu+t)-v=\mathbb E_B H_u(CB+t).                                \tag{4}
$$
确切地，在实点等式成立是因为 $R+CC^\top=I_l$。在复点，上方界与实平移 $CB$ 无关，故可在紧集做支配收敛并逐坐标延拓。

第二个事实是圆对称复高斯的方差比较。标准复高斯条目的实、虚部独立且方差各为 $1/2$。若 $Z$ 是中心圆对称复高斯矩阵，按列堆叠的复协方差满足 $\operatorname{Cov} Z\preceq I_n\otimes R$，则
$$
  \mathbb E\|H_u(Z)\|^2
     \le \mathbb E_{V\mid U=u,x}\|f(u,V)-v\|^2.                     \tag{5}
$$
对等号协方差，在白化坐标下由实 Hermite 多项式生成式，$H_u(R^{1/2}z)$ 的 Taylor 系数是实 Hermite 正交展开系数除以 $\sqrt{\alpha!}$。标准复高斯单项式 $z^\alpha/\sqrt{\alpha!}$ 正交归一，所以平方范数相等。可先用实 Hermite 有限和，按点值泛函的有界性和 $L^2$ 收敛取极限。对较小协方差，用独立圆对称复高斯补到等号情形，再用条件 Jensen 即可。一般地，若 $P$ 整且 $Z'$ 为圆对称复高斯，$P(t+Z')$ 可积，则 $\mathbb E P(t+Z')=P(t)$。只需先在 $Z'\mapsto e^{i\theta}Z'$ 的圆上取平均。

## 4. 证明风险比较

记 $\Delta=\sigma(g+ig')/\sqrt n$。在 (3) 处令
$$
 t=iCw+A(\Delta)(u+iw).
$$
此时 $Cu+t$ 正是 (3) 的参数。在给定 $u,w\in\mathcal D$ 时，$N=A(\Delta)(u+iw)$ 为圆对称复高斯。由三角不等式，即使矩阵条目相关也有
$$
 \operatorname{Cov}(N\mid u,w)
 \preceq (2\sigma^2/n)(2b\sqrt n)^2 I
 =\tau^2 I,\qquad \tau^2=8 b^2\sigma^2.                            \tag{6}
$$
固定 $u,w,B$，将 $N$ 补成 $\tau$ 倍的标准复高斯 $G$。补足后的条件分布与 $u,w,B$ 无关。因此
$$
 \mathbb E_{g,g'}\|H_u(C(B+iw)+N)\|^2
 \le\mathbb E_G\|H_u(C(B+iw)+\tau G)\|^2 .                          \tag{7}
$$
先对非负右侧积分。将 $w$ 的条件分布换回未截断标准实高斯至多付 $q^{-1}$。现在 $B+iw$ 有独立圆对称复高斯条目，每个条目二阶矩为二。于是 (7) 右侧的总输入是圆对称复高斯，按列的协方差为
$$
         2CC^\top+\tau^2 I_l\preceq I_l-CC^\top=R
$$
（由 (1)）。应用 (5) 后可知右侧可积，故对几乎所有固定 $u,w,B$ 的补足和 Jensen 操作都成立。这里必须先补到**固定**方差，再把 $w$ 放回整个空间。

对 (3)、(4) 依次用 Jensen，并对 (7) 积分。最后将 $u$ 的条件分布换回未截断标准实高斯，再付 $q^{-1}$，即得 (2)。证明中没有对任一未知真值改变统计量的定义，也没有用总变差模拟样本。

## 5. 用法

* 对称位移 $X$ 可由跨块 $C=X$ 直接处理。取 $(U+V)/\sqrt2$，其协方差是 $I+X$。若只需非对称矩阵的对称部分，同一公式得到 $I+(C+C^\top)/2$。
* 对于不平衡的跨块，取 $k$ 为高负载端，$l$ 为低负载端。只需控制 $z\mapsto A(z)u$ 的设计。原先按完整对称矩阵在复点检查正定性的做法还需要另一侧的负载。
* 若 $C(x)=\alpha X(x)$ 且未缩放设计范数以至少一半的概率不超过 $K\sqrt n$，则只须将 $\alpha$ 取得足够小，依赖 $K,\sigma$ 与真信号的算子范数上界即可。不存在与维数相关的截断偏差。
