# 星形距离集的自适应设计反例

2026 年 12 月 17 日，v15 后推导。这里检验连续插值中一种试图删去逆矩阵的做法。例子使用完整尺、合法 Toeplitz 位移、固定倍数的 Gaussian 平移精度及有限先验。对未经逆矩阵修正的设计，所需算子界会以高概率失效。同一个例子的真实得分却有界。因此它没有推翻真实得分的比较，也不是两把尺极小极大风险比的反例。

## 1. 结论

固定 $0<t\le1/4$，$0\le s\le Cn$，$p=n^4$，$d=2p+1$，$a=0,\ r=1$。取完整尺
$$
                 \mathcal S=\{0\}\cup\{p,p+1,\ldots,2p\}.
$$
$0,\ldots,p$ 均为连续段内的距离，$p+1,\ldots,2p$ 全由起点零与某个叶子点唯一实现。令完整 Toeplitz 位移的后 $p$ 个滞后为 $v\in\mathbb R^p$，其余位置为零。记完整位移 $E(v)$，仅取 $\|E(v)\|_{\rm op}\le 1/2$。原尺上的位移矩阵去掉一个全零行列后是
$$
               B(v)=\begin{pmatrix}0&v^\top\\ v&0_{p\times p}\end{pmatrix}.
$$
归一化平移坐标为 $X=\sqrt2 v$，故 $X\mapsto B(v)$ 是 Frobenius 等距。若保留零行列，则样本中多一个独立标准高斯坐标，下文无变化。刻度 $p$ 和 $0$ 间距离恰好为 $p$，故没有把它误作唯一实现的活跃滞后。

给定真值独立观察
$$
 Y=\sqrt{2s}\,v+g,\qquad
 Z=\binom{w^\top}{G},\qquad
 Z_\ell\sim N(0,I_{p+1}+t B(v)),\quad \ell=1,\ldots,n .
$$
$G$ 是 $p\times n$，$w$ 是 $n$ 维列向量。设 $V=\operatorname{Cov}(\operatorname{vec}B(v)\mid Y,Z)$，$L_Z$ 是矩阵到矩阵的映射 $B\mapsto B Z$，在两端用 Frobenius 范数。令
$$
    W=V(I+nV)^{-1},\qquad
    r_Z(v)=(I+tB(v))^{-1}B(v) Z .
$$
$W^{1/2}$ 明确规定了 $V$ 奇异时如何解释 $(V^{-1}+nI)^{-1/2}$。存在一列合法有限先验及常数 $c_t>0$ 使
$$
 \Pr\!\left\{\|L_Z W^{1/2}\|_{\rm op}^2\ge c_t n/(\log n)^2\right\}
                  \longrightarrow1,                             \tag{1}
$$
而且可使
$$
     \left\|E[\operatorname{vec}r_Z(v)\operatorname{vec}r_Z(v)^\top
                            \mid Y,Z]\right\|_{\rm op}=o_{\mathbb P}(1).
                                                                    \tag{2}
$$
故即便另给一个精度 $n$ 的独立平移，并用最佳仿射回归去掉 $B(v)Z$ 中可预测部分，余量的算子范数仍可无界。真实得分在此例中连这个仿射修正都不需要。事实上由分块回归公式，$W$ 是给定 $Y,Z$ 后用 $\operatorname{vec} B(v)+g'/\sqrt n$ 估计 $\operatorname{vec} B(v)$ 的最佳仿射残差协方差。常数均可依赖固定 $t,C$。

## 2. 先使用连续先验

令 $H=0,1$ 等概率。$H=0$ 时 $v=0$。$H=1$ 时从 $N(0,\tau I_p)$ 中取样，再条件于 $\mathcal K=\{\|E(v)\|\le1/2\}$，其中
$$
                    \rho^2=c/\log p,\qquad \tau=\rho^2/p .
$$
$c>0$ 是充分小的固定常数。将 $E(v)$ 嵌入 $2d$ 阶实对称循环矩阵，每个特征值为系数绝对值不超过二的线性组合，未截断时方差至多 $4\rho^2$。并集界给 $P(\mathcal K^c)\le 4d\exp(-1/(32\rho^2))\le p^{-12}$。在 $\mathcal K$ 上，第一列能量给 $\|v\|\le1/2$。下文 $P_1$ 表示 $H=1$ 的真实条件律，$P_0$ 表示 $H=0$ 的律。

$G$ 是与 $v$ 独立的标准高斯矩阵。给定 $v,G$，
$$
                  w=t G^\top v+\sqrt{1-t^2\|v\|^2}\,e
$$
且 $e$ 为独立标准高斯。定义辅助律 $Q_1$，使用未截断的高斯 $v$，保持 $Y,G$ 及条件均值不变，把最后的条件方差改为常数 $\lambda=1-t^2\rho^2$。完整联合相对熵满足
$$
 D_{\rm KL}(P_1\Vert Q_1)
  =-\log P(\mathcal K)+
      \frac n2 E_{P_1}\!\left[
        \frac{1-t^2\|v\|^2}{\lambda}-1-
                     \log\frac{1-t^2\|v\|^2}{\lambda}\right]
   \lesssim p^{-12}+ n\rho^4/p=:\epsilon_p .                      \tag{3}
$$
这是因为两个方差都在固定的正区间内，且未截断的 $\|v\|^2$ 方差为 $2\rho^4/p$。右端使用 $\lesssim$，$\epsilon_p$ 记最后的显式两项之和。

## 3. 两种潜在类型无法从观测可靠区分

在 $Q_1$ 下，给定 $G$，向量 $b=(Y,w)$ 是中心高斯，协方差为
$$
 K_G=\begin{pmatrix}
   (1+2s\tau)I_p&t\sqrt{2s}\,\tau G\\
   t\sqrt{2s}\,\tau G^\top&I_n+t^2\rho^2(G^\top G/p-I_n)
 \end{pmatrix}\succeq \lambda I.
$$
在 $P_0$ 下则为单位阵。由 $E\|G\|_F^2=np$ 及 $E\|G^\top G/p-I_n\|_F^2=n(n+1)/p$，有
$$
        E\|K_G-I\|_F^2\lesssim_C \rho^4 n^2/p=o(1).
$$
用 $x-1-\log x\le C_\lambda(x-1)^2$ 对所有 $x\ge\lambda$ 的界，辅助律与 $P_0$ 的观测相对熵为 $o(1)$。由 (3)、Pinsker 不等式和三角不等式，$P_1,P_0$ 的观测总变差为 $o(1)$。因此在真实混合观测律下
$$
             q=\Pr(H=1\mid Y,Z)=1/2+o_{\mathbb P}(1).              \tag{4}
$$
确切地，$E|q-1/2|$ 等于上述总变差的一半。下文只涉及观测的高概率界，可在 $Q_1$、$P_1$ 及真实混合律之间转移。

## 4. 活跃类型后验均值的微小偏向

记 $m_0=E_{Q_1}[v\mid b,G]$，$m=E_{P_1}[v\mid b,G]$。高斯回归给
$$
        m_0=\tau(\sqrt{2s}\,I_p,\ t G)K_G^{-1}b,\qquad
        E_{Q_1}\|m_0\|^2\lesssim_C \rho^4 n/p .
$$
由同一公式，
$$
 G^\top m_0-t\rho^2 w
   =\lambda\big(\sqrt{2s}\,\tau G^\top,\
          t\rho^2(G^\top G/p-I_n)\big)K_G^{-1}b .
$$
条件于 $G$ 取平方平均得
$$
          E_{Q_1}\|G^\top m_0-t\rho^2 w\|^2
                     \lesssim_C \rho^4 n^2/p .                    \tag{5}
$$
右端趋零。辅助律下的后验为高斯，协方差不超过 $\tau I_p$。记两种活跃后验间的相对熵为 $D_b$，方向为真实对辅助。由 (3) 的链式公式和高斯线性指数矩，
$$
       E_{P_1} D_b\lesssim\epsilon_p,\qquad
       \|m-m_0\|^2\le 2\tau D_b .
$$
这里第二式先对任意线性函数用熵不等式，再对系数取最优。另对任意单位 $u$ 取指数测试 $\langle u,v-m_0\rangle^2/(4\tau)$，可得
$$
 \|\operatorname{Cov}_{P_1}(v\mid b,G)\|_{\rm op}
                      \le 4\tau(D_b+\tfrac12\log 2).                \tag{6}
$$
这是给定数据后同时对所有 $u$ 成立的确定性不等式。结合 $\|G\|=O_{\mathbb P}(\sqrt p)$（由上面的 Gram 矩界即可）、$\|w\|^2/n\to1$ 和 (5)，有
$$
 \|m\|^2=O_{\mathbb P}(\rho^4 n/p),\qquad
 \|G^\top m-t\rho^2w\|=o_{\mathbb P}(1).                           \tag{7}
$$
虽然后验均值很小，它与实际观测的列空间相关，右乘 $G$ 后第一行的偏向有 $t\rho^2\sqrt n$ 量级。

## 5. 得到设计反例

令 $a_m=\operatorname{vec} B(m)$。全后验协方差分解给 $V\succeq q(1-q)a_m a_m^\top$。函数 $V\mapsto V(I+nV)^{-1}=n^{-1}(I-(I+nV)^{-1})$ 保序，故
$$
 \|L_Z W^{1/2}\|^2\ge
   \frac{q(1-q)}{1+nq(1-q)\|a_m\|^2}\|B(m) Z\|_F^2
 \ge \frac{q(1-q)\|G^\top m\|^2}{1+2nq(1-q)\|m\|^2}.
$$
由 (4)、(7) 及 $n\rho^4\to\infty$，最后的比值除以 $n\rho^4$ 后依概率趋于 $t^2/4$。这证明连续先验的 (1)。

## 6. 真实得分抵消这一项

直接反演分块矩阵得
$$
 r_Z(v)=\frac1{1-t^2\|v\|^2}
   \binom{(G^\top v-t\|v\|^2 w)^\top}
          {v(w-tG^\top v)^\top}.                                \tag{8}
$$
给定 $b,G$ 后在活跃类型后验中取期望，简写为 $E_* $。由 (6)、(7)，对第一行未除分母的列向量 $h=G^\top v-t\|v\|^2w$ 有
$$
 \|E_* hh^\top\|
 \le3\big[\|G\|^2\|\operatorname{Cov}_* v\|
       +\|G^\top m-t\rho^2 w\|^2
       + t^2\|w\|^2 E_*(\|v\|^2-\rho^2)^2\big]
 =o_{\mathbb P}(1).
$$
最后一项中 $E_*(\|v\|^2-\rho^2)^2=O_{\mathbb P}(\rho^4/p)$，由 $P_1$ 下对后验再平均及 Markov 即可。第一项为 $O_{\mathbb P}(\rho^2)$。尤其，删去 (8) 分子的第二项会漏掉反例中的主要抵消。

对任意 $\|D\|_F=1$ 的 $p\times n$ 矩阵，令 $\delta=v-m$。第二块未除分母的 Frobenius 配对可分成 $v^\top D w,\ -t\delta^\top D G^\top v,\ -tm^\top D G^\top v$。它们的后验二阶矩分别可用
$$
 \begin{aligned}
 &\|w\|^2(\|\operatorname{Cov}_*v\|+\|m\|^2),\\
 &t^2\|G\|^2 \|\operatorname{Cov}_*v\|/4,\\
 &t^2\|m\|^2(\|G\|^2\|\operatorname{Cov}_*v\|+\|G^\top m\|^2)
 \end{aligned}
$$
控制。这些上界都依概率趋零，且与 $D$ 无关。第二项用了 $\|v\|\le1/2$ 及 $E_*\|D^\top\delta\|^2\le\|\operatorname{Cov}_*v\|$。合并两块时使用平方三角不等式。在合法参数上 (8) 的分母有固定正下界，非活跃后验的 $r_Z(v)$ 恒为零，即得 (2)。

## 7. 换成有限先验

对每个固定 $n$，将活跃类型在紧集 $\mathcal K$ 上的律用支撑也在其中的有限离散律弱逼近。保持非活跃原子不动。所有观测点的高斯密度及所需的条件矩分子都对 $v$ 连续有界，条件矩的分母处处正。故由积分公式，(1) 和 (2) 涉及的两个算子范数都在每个固定观测点收敛。观测密度逐点收敛且总积分同为一，故由 Scheffé 引理收敛于总变差。取 (1) 中严格小于已证极限的固定 $c_t$，对 (2) 取趋零的确定上界序列使连续模型中超过上界的概率趋零。对两条件使用严格不等号，逐个 $n$ 选择足够细的逼近，由 Fatou 引理使联合成功概率至少为原成功概率减 $1/n$。这就得到同一列有限先验满足 (1)、(2)。

本例在每个真值点还有 $\|B(v)\|_F^2\le1/2$，故受 [早期小矩阵球比较](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v15/matrix-ball.md) 直接覆盖。例子的意义在于不能把未知真得分里的逆矩阵看成一个对所有后验线性组合都可以丢掉的有界乘子。
