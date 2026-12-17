# Schur 长度截断乘以负指数后的精确支撑

**结论。** 猜想成立，且必要条件也是充分条件。非空分拆只有在 Durfee 正方形的正下方至少还有 $m$ 个完整等宽行时才留下。能写出每个系数的符号和大小。这是矩阵参数 Kummer 变换在 Schur 情形的一个退化极限，文献对应见第 4 节。下文先给不依赖超几何函数或半无限楔的有限行列式证明。

## 1. 公式与归一化

设 $m\ge0$ 是整数，$\lambda\vdash k$，$\lambda'$ 为转置分拆。以 $f^{\lambda/\mu}$ 表示斜形标准杨表数，$f^\lambda=f^{\lambda/\varnothing}$，空形的表数为一。令 $D=\#\{i:\lambda_i\ge i\}$，取从零起算的臂长、腿长
$$
 a_i=\lambda_i-i,\qquad b_i=\lambda'_i-i,\qquad 1\le i\le D .
$$
和式中的包含允许等号，也包括空分拆。则
$$
 \begin{aligned}
 c_\lambda^{(m)}
 &:=\frac1{f^\lambda}
 \sum_{\mu\subseteq\lambda}(-1)^{k-|\mu|}
 \binom{k}{|\mu|} f^\mu f^{\lambda/\mu}
 \mathbf1_{\ell(\mu)\le m}\\
 &=\boxed{\displaystyle
 (-1)^{k+mD}\prod_{i=1}^D
 \frac{\binom{b_i}{m}}{\binom{a_i+m}{m}}}\, . \tag{1}
 \end{aligned}
$$
约定 $b_i<m$ 时分子为零。空分拆给 $1$，$m=0$ 时给 $(-1)^k$。对非空分拆，$b_i$ 严格递减，所以
$$
 c_\lambda^{(m)}\ne0
 \quad\Longleftrightarrow\quad b_D\ge m
 \quad\Longleftrightarrow\quad \lambda_{D+m}\ge D . \tag{2}
$$
当 $m>0$ 时最后一个条件等价于 $\lambda_{D+1}=\cdots=\lambda_{D+m}=D$。特别地，非空支撑满足 $k\ge D(D+m)$，首次出现于 $k=m+1$ 的单列。宽截断把 $\ell(\mu)\le m$ 改为 $\mu_1\le m$，系数是 $c_{\lambda'}^{(m)}$，即将 (1) 中的 $a,b$ 互换。这里转置的是分拆。把矩形矩阵本身转置并不会把长度截断变成宽截断。

**在全纯 Fock 空间中的准确意义。** 取矩形复矩阵 $Z,W\in\mathbb C^{p\times q}$，以 $e^{\operatorname{tr}(ZW^*)}$ 为再生核。记 $X=ZW^*$，$r_0=\min(p,q)$。第 $k$ 次中的 Schur–Weyl 块 $\lambda$ 的核为
$$
 K_\lambda(Z,W)=\frac{f^\lambda}{k!}s_\lambda(X),
 \qquad \ell(\lambda)\le r_0.
$$
事实上把 $Z^{\otimes k}$ 看成从 $(\mathbb C^q)^{\otimes k}$ 到 $(\mathbb C^p)^{\otimes k}$ 的算子，其与槽置换交织。投影到 $\lambda$ 的等型分量后与 $W^{\otimes k}$ 作 Hilbert–Schmidt 配对，Specht 空间给出重数 $f^\lambda$，Schur 函子上的迹给出 $s_\lambda(X)$，Fock 归一化再除以 $k!$。

若 $P_m$ 投影到 $\ell(\mu)\le m$ 的块，其核乘以负指数满足
$$
 e^{-\operatorname{tr}X}\sum_{\ell(\mu)\le m}K_\mu(Z,W)
   =\sum_{\ell(\lambda)\le r_0}c_\lambda^{(m)}K_\lambda(Z,W). \tag{3}
$$
各核求和只取实际出现的分拆。用一次 Pieri 法则即在杨图加一格，迭代得到 $(\operatorname{tr}X)^h s_\mu(X)=\sum_{|\lambda|-|\mu|=h} f^{\lambda/\mu}s_\lambda(X)$，所以 (3) 中的乘子正是 (1)。中间分拆均包含于末分拆，有限矩形维数不改变可见项的系数。等式可先逐次理解。因 $|c_\lambda^{(m)}|\le 2^k$（每个中间次数的路径数之和是 $f^\lambda$），在每个固定矩阵对上也绝对收敛。这里描述的是投影核与标量函数的逐点乘积；$P_m$ 本身的特征值依旧只有零和一。

## 2. 有限行列式证明

令 $r\ge\max(1,m,\ell(\lambda))$，把分拆补零至 $r$ 行。对整数 $u,v$ 从 $0$ 到 $L=r+k$ 定义
$$
 U(t)_{uv}=\begin{cases}t^{u-v}/(u-v)!,&u\ge v,\\0,&u<v.\end{cases}
$$
有 $U(t)U(s)=U(t+s)$。取以下严格递减指标组，所有子式按同一递减顺序排列，
$$
 A_i=\lambda_i+r-i,\qquad B_i=r-i,\qquad C_i=\mu_i+r-i.
$$
斜形行列式给
$$
 \det U(t)_{A,C}
  =t^{k-|\mu|}\frac{f^{\lambda/\mu}}{(k-|\mu|)!}
   \quad(\mu\subseteq\lambda). \tag{4}
$$
若 $\mu\nsubseteq\lambda$ 则子式为零，因某个 $C_i>A_i$ 导致前 $i$ 列只能在前 $i-1$ 行非零。这一公式也可直接证明。对 $t$ 求导相当于逐行把该行下标减一并相加，下标为零或减一后撞到下一行的项均为零，其余正是从 $\lambda$ 的外角删一格。$t=0$ 时只有 $A=C$ 的初值为一，递推即为标准杨表从最大数所在格删格。文献中的 Aitken–Feit 公式见 [Adin 与 Roichman，定理 5.6](https://arxiv.org/pdf/1408.4497#page=18)。

取 $h=r-m$，低位 $F=\{0,\ldots,h-1\}$，高位 $G=\{h,\ldots,L\}$，基准高位 $H=\{h,\ldots,r-1\}$。以下块对角阵按集合 $F,G$ 定义，
$$
 T=I_F\oplus U(1)_{G,G}.
$$
对任一 $r$ 元中间指标集 $C$，
$$
 \det T_{C,B}=
 \mathbf1_{F\subseteq C}\det U(1)_{C,B}
 =\mathbf1_{\ell(\mu)\le m}\det U(1)_{C,B}.
$$
确实，缺少某个低位时对应单位列为零。含有全部低位时，原子式按高低分块是三角块阵，低位块行列式为一；此时末 $r-m$ 个 $\mu_i$ 全是零。每个 $r$ 元非负指标集均唯一对应补零分拆，超出 $\lambda$ 的项由 (4) 前面的零判据剔除。

Cauchy–Binet 因而给出
$$
 \frac{f^\lambda}{k!}c_\lambda^{(m)}
   =\det [U(-1)T]_{A,B}. \tag{5}
$$
每个高位列 $v\in H$ 上 $T$ 与 $U(1)$ 完全相同；乘以 $U(-1)$ 后正是单位列 $e_v$。每个低位列 $v\in F$ 上乘积就是 $U(-1)$ 的原列。**因此非零必须有 $H\subseteq A$。**

$A$ 中恰有 $D$ 个数不小于 $r$，分别为 $r+a_i$。基准集合 $B$ 中缺去的 $D$ 个数恰为
$$
 t_i=r-1-b_i,\qquad 1\le i\le D.
$$
为核对这一点，取 $s=\lambda'_i$。$A_s\ge i+r-s=t_i+1$，若 $s<r$ 则 $A_{s+1}\le i-1+r-s-1=t_i-1$。故各 $t_i$ 均缺失，且它们互异，已列全。于是 $H\subseteq A$ 等价于全部 $t_i<h$，也即全部 $b_i\ge m$。

在该条件成立时，高位单位列位于第 $1,\ldots,m$ 列，所选行是第 $D+1,\ldots,D+m$ 行。沿这些列展开贡献符号 $(-1)^{mD}$。删后剩余行 $A'=A\setminus H$ 对应 $h$ 行分拆 $\nu$，其中 $\nu_i=A'_i-h+i$。剩余列为 $F$，总次数仍为 $k$。故 (4) 给出
$$
 c_\lambda^{(m)}=(-1)^{k+mD}\frac{f^\nu}{f^\lambda},\qquad
 \nu=(a_1+m,\ldots,a_D+m\mid b_1-m,\ldots,b_D-m). \tag{6}
$$
最后一式也可直接由 $A'$ 高于新基准的点 $r+a_i$ 与低于新基准的空位 $t_i$ 读出。若 $h=0$ 且支撑条件成立，必是空分拆，按空行列式为一处理。

由 (4) 在 $\mu=\varnothing,t=1$ 的情形，将第 $i$ 行乘以 $A_i!$ 后各列为降幂排列的首一降阶乘，所以
$$
 f^\lambda/k!=\Delta(A)/\prod_{u\in A}u!,\qquad
 \Delta(A)=\prod_{i<j}(A_i-A_j).
$$
对 $\nu$ 同理。由 $A=A'\sqcup H$，并对基准 $B=F\sqcup H$ 作相同的 Vandermonde 分解，得到
$$
 \frac{f^\nu}{f^\lambda}
 =\frac{\prod_{v\in H,\,u\in F}(v-u)}
        {\prod_{v\in H,\,u\in A'}|v-u|}
 =\prod_{i=1}^D\prod_{v=h}^{r-1}\frac{v-t_i}{r+a_i-v}
 =\prod_{i=1}^D
   \frac{b_i!\,a_i!}{(b_i-m)!\,(a_i+m)!}.
$$
第二个等号用 $A'$ 从 $F$ 中删去 $t_i$ 再加进 $r+a_i$。这证明 (1)，也证明满足支撑条件时绝不会再次消去。

## 3. 两个可供范数估计使用的恒等式

映射 $\lambda\mapsto\nu$ 在 (6) 的长度截断非零支撑与宽截断非零支撑间双射，逆映射把臂长减 $m$、腿长加 $m$。所以对固定次数，按所有分拆求和有
$$
 \sum_{\lambda\vdash k}|c_\lambda^{(m)}|^2(f^\lambda)^2
 =\sum_{\nu\vdash k,\ \forall i\,a_i(\nu)\ge m}(f^\nu)^2\le k!.
$$
右边除以 $k!$ 正是相应的 Plancherel 概率。矩形维数有限时还有更直接的式子。记 $(z)_\lambda=\prod_{(i,j)\in\lambda}(z+j-i)$。每个对角钩的内容从 $-b_i$ 到 $a_i$，对 $\nu$ 整段平移 $m$，故 $(z)_\lambda=(z-m)_\nu$。Schur 多项式在全一向量处满足 $s_\lambda(1^p)=f^\lambda(p)_\lambda/k!$，此式亦由双交替式在全一的 Vandermonde 极限与上节的 $f^\lambda$ 公式直接相除得到。于是支撑上
$$
 |c_\lambda^{(m)}|\,s_\lambda(1^p)=s_\nu(1^{p-m}),\qquad p\ge m .
$$
对 $p,q\ge m$，记 $d_\lambda(p,q)=s_\lambda(1^p)s_\lambda(1^q)$ 为矩形 Fock 块维数。非空支撑上 $\ell(\nu)=\ell(\lambda)-m$，从而
$$
 \sum_{\lambda\vdash k,\ \ell(\lambda)\le\min(p,q)}
 |c_\lambda^{(m)}|^2d_\lambda(p,q)
 =
 \sum_{\substack{\nu\vdash k,\ \ell(\nu)\le\min(p,q)-m\\
                  \forall i\,a_i(\nu)\ge m}}
 d_\nu(p-m,q-m). \tag{7}
$$
这给出第 $k$ 次乘子 Hilbert–Schmidt 范数平方的精确值。若 $m\ge\min(p,q)$，式 (3) 左边直接为常数一。个别系数不一定小，例如 $\lambda=(1^k)$ 的绝对值是 $\binom{k-1}{m}$。支撑结论本身不提供任意次数上统一的算子范数界。

## 4. 另一条核验途径与文献关系

矩阵参数的 Kummer 变换见 [Forrester，命题 3.2 的证明及式 (3.11)](https://arxiv.org/pdf/1101.2261#page=10)。使用 Jack 参数 $\alpha=1$ 的 Schur 归一化，此时次数 $k$ 的 $C$ 型多项式为 $f^\lambda s_\lambda$，因为 $\sum_{\lambda\vdash k} f^\lambda s_\lambda(X)=(\operatorname{tr}X)^k$。用该归一化写
$$
 {}_1F_1^{(1)}(a;c;X)=
 \sum_\lambda \frac{(a)_\lambda}{(c)_\lambda}
              \frac{f^\lambda}{|\lambda|!}s_\lambda(X).
$$
对一般参数 $z$ 有
$$
 e^{-\operatorname{tr}X}{}_1F_1^{(1)}(m;m+z;X)
 ={}_1F_1^{(1)}(z;m+z;-X).
$$
可以在每次齐次系数中取 $z\to0$，无需在奇异参数处直接套级数。左边系数中的比值 $(m)_\mu/(m+z)_\mu$ 趋于 $\mathbf1_{\ell(\mu)\le m}$，因此
$$
 c_\lambda^{(m)}=(-1)^k\lim_{z\to0}\frac{(z)_\lambda}{(m+z)_\lambda}. \tag{8}
$$
分子零点阶数为 $D$，分母为 $\#\{i:b_i\ge m\}$。阶数相等时逐钩约去零因子，正好得 (1)。故建议把这一恒等式写成已有变换的退化特例，同时给出第 2 节的有限矩阵证明。本文没有确认相同支撑描述此前是否已被单列为命题。

## 5. 整数复算

[复算脚本](check-schur-support.py) 不用行列式计算左边。先沿杨格每次删一个外角递推 $f^\lambda$。在每个中间次数 $j$ 对满足截断的形状注入 $f^\mu$ 条路径，再逐次向上累加至 $\lambda$，得到 $\sum_{\mu\vdash j}f^\mu f^{\lambda/\mu}\mathbf1_{\ell(\mu)\le m}$。对宽截断另行按第一行的长度筛选。最后按 (1) 左边交错加权，以整数交叉相乘核对右边，并核对第 3 节的 Plancherel 质量恒等式。

已运行 $0\le k\le26$ 的所有 11,732 个分拆，逐一检查 $0\le m\le27$ 的长度、宽度两种截断，共 656,992 项。55,612 个非零，601,380 个为零。非空形的最短腿或最短臂恰等于门槛的 23,462 项、恰少一格的 23,462 项均与公式一致。所有核验均使用整数，未作浮点容差判断。
