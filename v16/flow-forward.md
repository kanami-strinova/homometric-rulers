# 正向连续比较的高斯主项与自适应观测

2026 年 12 月 17 日。与 [flow.md](flow.md) 的方向相反，本稿用一个额外的真实样本控制平移精度增加的效应。给出一个充分条件，并证明如何从受到后验约束的自适应观测中提取普通平移。第 6 节说明两部分合并还欠缺的论据。尚未得到一般的正向无对数比较。

## 1. 两种观测与一个样本的增益

令 $X$ 带有限先验，目标 $U=U(X)$ 为有限维欧氏向量。给定 $X$，真实样本 $Z_i$ 相互独立同分布。假设存在实向量统计量 $T$ 使
$$
          E(T(Z_i)\mid X)=X,\qquad
          \operatorname{Cov}(T(Z_i)\mid X)\preceq b I.           \tag{1}
$$
同差模型可直接用 $X=x$、$T_h=\langle V_h,ZZ^\top-C\rangle_F$、$b=18$。因 $V_h$ 正交归一，任一单位方向的高斯二次型方差至多 $2\|\Sigma\|^2\le18$。也可先将样本改成 $(Z+G)/\sqrt2$，已知中心相应改成 $(C+I)/2$，给统计量乘二，取 $b=32$ 即可。新协方差谱位于 $[1/2,2]$。此处不需要正的统一谱下界。

再给定独立的平移 $Y=\sqrt s X+g$。以 $\mathcal F_N=\sigma(Y,Z_1,\ldots,Z_N)$，写
$$
 V=\operatorname{Cov}(X\mid\mathcal F_N),\quad
 w=\operatorname{Cov}(U,X\mid\mathcal F_N),\quad
 f=E[U\mid\mathcal F_N],\quad R_N(s)=E\|U-f\|^2.
$$
对任意可按 $\mathcal F_N$ 选取的矩阵 $L$，用 $f+L(T(Z_{N+1})-E[X\mid\mathcal F_N])$ 作候选。因新的样本给定 $X$ 后独立，得
$$
 \Delta_N(s):=R_N(s)-R_{N+1}(s)
    \ge E[2\langle w,L\rangle_F-\operatorname{tr}L(V+bI)L^\top].
$$
取 $L=w(V+bI)^{-1}$，
$$
        \boxed{\quad \Delta_N(s)\ge
                     E\operatorname{tr}w(V+bI)^{-1}w^\top .\quad}   \tag{2}
$$
特别地，任意 $K\ge0$，若 $P_{>K}(V)$ 为 $V$ 在 $(K,\infty)$ 上的谱投影，则
$$
 C_N(s):=E\|w\|_F^2
 \le (b+K)\Delta_N(s)+E\|wP_{>K}(V)\|_F^2 .                        \tag{3}
$$
控制最后一项只须后验协方差在目标的协方差方向上较小。它比直接支付整个 $E\operatorname{tr}wVw^\top$ 弱。

## 2. 平移端的二阶精确等式

令
$$
 A_y=E\|\nabla_y f\|_F^2=s C_N(s),\quad
 D_y=E\|\nabla_y^2 f\|_F^2,\quad J_y=E\operatorname{tr}wVw^\top .
$$
对于 $s>0$ 有
$$
        R_N'(s)=-C_N(s),\qquad
        \boxed{\quad D_y=s^2 C_N'(s)+2s^2 J_y.\quad}               \tag{4}
$$
确实，固定已有真实样本，沿 Ornstein–Uhlenbeck 时间 $u$ 有 $s\mapsto se^{-2u}$，且 $\nabla_y f=\sqrt s\,w$、$\nabla_y^2\log p=-I+sV$，$p$ 为观测边缘密度。按 [flow.md](flow.md) 第 3 节的计算，
$$
   -2s A_y'=-2D_y+2A_y+4E\sum_j
            (\nabla_y f_j)^\top(-I+sV)\nabla_y f_j
           =-2D_y-2A_y+4s^2 J_y .
$$
代 $A_y=sC_N$ 即得 (4)。所有分部积分可对有限先验逐项完成。另有
$$
 \frac{D_y}{s^2}=
 E\left\|E[(U-f)\otimes(X-E[X\mid\mathcal F_N])^{\otimes2}
                 \mid\mathcal F_N]\right\|_F^2 .
$$
故从零积分没有奇性，并且对 $0\le u<v$，
$$
  2\int_u^v J_y\,ds
      =\int_u^v D_y/s^2\,ds+C_N(u)-C_N(v).
$$
若 $C_N$ 很快下降，端点 $C_N(u)$ 可以很大。不能只保留 $D_y$ 的积分来上界 $J_y$。

## 3. 可检查的充分条件

令 $m=\lfloor n/2\rfloor$，$n\ge2$，$T_*= \delta n$，$0<\delta<1$。对任何 $N=m,\ldots,n-1$，单调性及 (4) 给
$$
 R_n(0)-R_0(T_*)\le R_N(0)-R_N(T_*)=\int_0^{T_*} C_N(s)\,ds .
$$
求平均后用 (3) 对 $N$ 作望远镜求和，得
$$
  \boxed{\quad R_n(0)\le R_0(\delta n)+
       2\delta(b+K)R_m(0)
       +\frac1{n-m}\sum_{N=m}^{n-1}\int_0^{\delta n}
                          E\|wP_{>K}(V)\|_F^2\,ds .\quad}          \tag{5}
$$
不需要 $V$ 的范数对每一条数据有统一上界。一个较强的充分条件是对每个 $n$，可为逼近 $\mathcal M_A(n)$ 的有限先验取同一 $K$，使 (5) 末项至多 $\mathcal M_A(m)/16$。选 $2\delta(b+K)\le1/16$，便有
$$
       \mathcal M_A(n)\le\mathcal G_{\delta^{-1/2}}(n)
                                     +\mathcal M_A(m)/8 .          \tag{6}
$$
这里真实样本取原协方差样本。尺度递推只用中心参数集对零位移星形，所以对 $m\le n$ 有 $\mathcal G_\sigma(m)\le(n/m)\mathcal G_\sigma(n)$。基例 $n=1$ 有 $\mathcal M_A(1)\le dr^2$，而 $\mathcal G_\sigma(1)\gtrsim dr^2$ 对固定 $\sigma\ge1$ 成立。后一式可在 [v7](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md) 第 3 节取 $u_h=r^2/d$、$B_0=1$，其先验信息每个对角 $O(d/r^2)$，平移似然的单坐标信息 $c_h/\sigma^2\le2d$，照同稿的分部积分对全部权重求和。由于 $n/\lfloor n/2\rfloor\le3$，(6) 归纳得 $\mathcal M_A(n)\lesssim\mathcal G_{\delta^{-1/2}}(n)$。没有假定真实协方差风险在样本数减半时至多扩大一个常数。

## 4. 一个没有大后验余项的自适应平移

以下令 $b\ge1$。固定任何初始侧信息，可包含 $N$ 份真实样本。在平移时间 $i$ 的历史下，令 $V_i$ 为当前 $X$ 的后验协方差。取步长 $0<h_i\le1$，依历史选择
$$
 Q_i=(I+V_i)^{-1},\qquad D_i=I-Q_i,\qquad
 Y_i=\sqrt{h_i}\,Q_i^{1/2}X+g_i .
$$
各 $g_i$ 为独立标准高斯。固定有限先验，步长趋零时本步风险下降为
$$
           h_i E\operatorname{tr}w_iQ_iw_i^\top + O(h_i^2) ,
$$
误差常数可依赖固定参数范围及目标界，关于历史一致。事实上对映射 $Q_i^{1/2}X$ 使用 (4)，先验支撑有界使第二导数在整个区间上一致有界。由 (2)，该一阶项至多 $b h_i$ 倍当前再加一份独立真实样本的收益。

这个自适应通道确实能在多项式维数下提取固定比例的普通高斯精度。以下给出独立证明，先证矩阵占用上界。以 $E_i$ 表示给定当前历史，利用一次最优线性更新，
$$
 E_i V_{i+1}\preceq
 V_i-h_i V_i Q_i(I+h_i V_i Q_i)^{-1} V_i
 \preceq V_i-\frac{h_i}{1+h_i} V_iQ_i V_i .                       \tag{7}
$$
这些右端矩阵与 $V_i$ 交换。记 $S_j=\sum_{i<j}h_i D_i,\ \tau_j=\sum_{i<j}h_i$，$0<\theta<1$。由 [Lieb 迹指数凹性，Tropp 定理 1](https://tropp.caltech.edu/papers/Tro12-Joint-Convexity.pdf#page=1)，给定当前历史的下式第一步成立
$$
 \begin{aligned}
 E_i \operatorname{tr}\exp(\theta S_{i+1}+\log(I+V_{i+1}))
 &\le \operatorname{tr}\exp(\theta S_{i+1}+\log(I+E_iV_{i+1}))\\
 &\le \operatorname{tr}\exp(\theta S_i+\log(I+V_i)
                           +h_i(\theta D_i-D_i^2/2))\\
 &\le e^{h_i\theta^2/2}
               \operatorname{tr}\exp(\theta S_i+\log(I+V_i)).
 \end{aligned}
$$
第二步由 (7)、矩阵对数的保序性和 $\log(I-\lambda D_i^2)\preceq-\lambda D_i^2$，其中 $\lambda=h_i/(1+h_i)\ge h_i/2$。迹指数单调由逐个有序特征值单调即得，无需声称矩阵指数保序。于是对任一总步长 $T$ 的确定连续区间，重新把 $S$ 从零起算，取 $\theta=1/2$，得到
$$
 \Pr\left\{\left\|\sum_i h_i D_i\right\|\ge T/2
                        \,\middle|\,\text{区间起点历史}\right\}
 \le (d+\sup_x\|x\|^2)e^{-T/8}.                                  \tag{8}
$$
这里 $d$ 为平移维数。在同差模型中 $\sup\|x\|^2\le d$。

## 5. 以可预测系数提取普通平移

设总平移时间 $T=\delta n$，$\delta>0$ 固定，$d\le K n^L$，$\|x\|\le\sqrt d$，$n$ 足够大。令 $q=\lceil 16\log_2(4dn)\rceil$，按顺序取 $q$ 段，段长
$$
       T_j=T\,2^{-j-1}+200\log(4dn),\qquad j=1,\ldots,q .
$$
它们之和至多 $T$。允许把每段细分成任意确定的正步长且每步不超过一。记 $\bar Q_j=T_j^{-1}\sum_{i\in j}h_i Q_i$。由 (8)，所有段同时满足 $\|I-\bar Q_j\|\le1/2$ 的失败概率至多 $2dq(4dn)^{-25}$，概率取在原先验及全部观测上。它是 Bayes 界，不要求每个真值的条件概率都同样小。

取 $B_0=I$。第 $j$ 段开头，若之前未失败，令 $B_{j-1}=\prod_{\ell<j}(I-\bar Q_\ell)$，因子按时间从左到右排列。若已经失败，置零并保持为零。定义统计量
$$
      S=\sum_{j=1}^q\frac{B_{j-1}}{T_j}
                       \sum_{i\in j}\sqrt{h_i}\,Q_i^{1/2}Y_i .
$$
其噪声部分为可预测高斯增量的和，累计条件协方差
$$
    V_*=\sum_j T_j^{-1} B_{j-1}\bar Q_j B_{j-1}^\top
          \preceq\sum_j 2^{j+1}4^{-(j-1)} I/T \preceq 8I/T.
$$
取独立标准高斯 $g'$，加上 $(8I/T-V_*)^{1/2}g'$。补足后的噪声给定 $X$ 和初始侧信息具有精确 $N(0,8I/T)$ 分布。证明固定任意方向 $u$，取噪声部分的部分和 $M_i$ 与相应累计条件协方差 $V_i^*$。则 $\exp(iu^\top M_i+u^\top V_i^*u/2)$ 为有界复鞅，最后补噪后累计条件协方差为确定矩阵。取期望得到标准特征函数。没有条件于完整的自适应设计来断言高斯性。

在全成功事件上，均值部分望远镜相消，恰为
$$
        \sum_j B_{j-1}\bar Q_j X=(I-B_q)X,\qquad
                      \|B_qX\|\le2^{-q}\sqrt d.
$$
补足后的噪声与 $B_qX$ 可以相关。另加一份独立 $N(0,I/T)$ 噪声，再在同一耦合下将均值部分换为 $X$。条件于加最后一份噪声之前的全部变量，两者的总变差距离至多 $\min(1,\sqrt T\|B_qX\|/2)$，失败时直接用一作上界。积分得 $(X,\text{初始侧信息},\text{统计量})$ 的联合律与普通平移 $X+3g/\sqrt T$ 的联合律相差至多
$$
                    2dq(4dn)^{-25}+\sqrt{Td}\,2^{-q}/2
                    \lesssim_\delta(4dn)^{-12}.
$$
因此对有界规则及有界目标可以直接比较 Bayes 风险。该结论不需要实现对随机 $\sum_i h_iQ_i$ 的逆，也未将随机逆与自适应高斯增量视为独立。

## 6. 还缺什么

固定一条从 $N$ 份真实样本出发的自适应策略 $\pi_N$。以 $R_N^{\pi_N}(s)$ 表示使用该策略到时间 $s$ 的 Bayes 风险。由 (2) 和第 4 节的单步估计，网格上一小步 $h$ 满足
$$
 R_N^{\pi_N}(s)-R_N^{\pi_N}(s+h)
     \le b h \{R_N^{\pi_N}(s)- R_{N+1}^{\pi_N}(s)\}+O(h^2).
$$
右边最后的实验把第 $N+1$ 份样本延迟到平移结束后才揭示，之前的策略没有看到它。若对 $N+1$ 份样本重新从头按后验选择策略 $\pi_{N+1}$，通常不能把 $R_{N+1}^{\pi_N}$ 直接换为 $R_{N+1}^{\pi_{N+1}}$。第 5 节给出的提取只控制一个固定策略的终点，尚未同时控制所有相邻策略之间的差异。因此不能在本式中未经证明地对 $N$ 望远镜求和。第 3 节对普通平移的望远镜则完全合法。
