# 只用部分距离的负载即可比较两把尺

2026 年 12 月 17 日，v15 后研究稿。用一系列嵌套区间处理尾端滞后。关键是逐步消去尚未精确观测的干扰，只要求有限步后剩余误差在平移噪声尺度内。允许 $d/n^3$ 和 $p/n^2$ 都趋于无穷。这里没有用到三次方范围内的移动中心。

## 1. 结论

沿用[逆向稿](reverse-cubic.md)记号。设 $A,B$ 是完整同差尺，$d\le K n^L$，$K,L$ 固定，$0<\delta<1$ 固定。对整数 $t\ge0$ 令
$$
 J_t=\{h:0\le h<d,\ h\le d-t\},\qquad
 b_S(t)=\max_{\varnothing\ne R\subseteq S}
       \frac1{|R|}\sum_{i,j\in R:\ |i-j|\in J_t}\frac1{m_{|i-j|}} .
$$
$J_0$ 是全部距离。分母始终使用原表。若
$$
               b_A(t),b_B(t)\le K n^{1-\delta},                   \tag{1}
$$
则
$$
 \boxed{\quad
 \mathcal M_A(n)\le C_{K,L,\delta}
              (\eta^{-3/2}\mathcal M_B(n)+ r^2 t).\quad}            \tag{2}
$$
例如只检查重数的充分条件为
$$
 W(t)=\sum_{h\in J_t}1/m_h\le (K^2/2)n^{2-2\delta}.                \tag{3}
$$
确实，对 $R$ 上的有序对应用 Cauchy 不等式，$\sum_{i,j\in R:\,|i-j|\in J_t}m_{|i-j|}^{-2}\le 2W(t)$。结合 [v14 小样本下界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)，在
$$
 t\lesssim d\min\{1,d^2/(np^2r^2)\}
$$
时，最后项可吸收。这里也可用任何其他已验证的 $\mathcal M_B/r^2$ 下界替代。不能仅由 $W(t)$ 很大断定尾端损失可吸收。

## 2. 分层与截尾

在任一子集 $R\subset S$ 内，只数 $J_t$ 中的边，以每行费用不超过 $n^{1-\delta/2}$ 的行为一层，随即删去这些行，并在剩余子集重复。由 (1)，每步至多留下 $K n^{-\delta/2}$ 比例。因 $p\le d\le K n^L$，充分大的 $n$ 时最多 $D=D(K,L,\delta)$ 层即可清空。有界小 $n$ 用中心估计和 v14 定理 2，增大 (2) 中常数。下文所有分组数均有固定上界。

将 $R$ 的协方差压缩为以该层为输出行、以删除该层之前的剩余点为列的矩阵。每对不同点至少读取一个方向、至多两个方向，且没有重复读取同一有向条目。由于固定距离在任一行至多两个条目，若所读条目都属于 $J_t$，则由滞后基矩阵 $V_h$ 压缩得的矩阵族 $A_h$ 满足
$$
 \|z\mapsto \sum z_h A_h\|_{2\to F}\le1,\qquad
 \|\textstyle\sum A_h A_h^\top\|\le n^{1-\delta/2}.                \tag{4}
$$
第二式是非负矩阵的行和界。若给列乘模不超过二的对角权，或者给基矩阵乘绝对值至多一的标量，右侧分别最多乘二和四。对 $B$ 的分层可直接作用于整个点集，之后会把 $J_t$ 外的方向置零。

选定足够大的固定整数 $k$（第 3 节给出）。设 $s=2^k t$。若 $2s\ge d$，直接用中心估计即可，所以设 $2s<d$。对 $s>0$ 定义
$$
 v_s(u)=2(1-|u|/(2s))_+-(1-|u|/s)_+,\qquad
 \chi_h=1-v_s(h-d)-v_s(h+d).
$$
$s=0$ 时取 $\chi=1$。则 $0\le\chi_h\le1$，$\chi$ 支持于 $J_s$，当 $h\le d-2s$ 时等于一。矩阵条目乘以 $(1-|i-j|/s)_+$ 可写成以 Fejér 概率核加权的对角酉共轭，滞后平移 $\pm d$ 只增加单位模因子。故 $\|E(\chi x)\|_{\rm op}\le 7r$，而
$$
                \|E(x)-E(\chi x)\|_F^2\le 4s r^2                    \tag{5}
$$
由第一列平方和与末端滞后的损失权重得到。记 $\mathcal H_\sigma$ 为观察 $\chi x+\sigma g/\sqrt n$、估计 $E(\chi x)$ 的极小极大风险，参数仍为原模型中的 $x$。

## 3. 多个窗口及消除干扰

令 $t_i=2^i t$，$0\le i\le k$，$P_i$ 为 $J_{t_i}$ 上的坐标投影。每个 $i<k$ 用 $A$ 与 $[0,d-t_i]$、$[t_i-1,d-1]$ 的交集作为两扇窗。窗内所有距离都在 $J_{t_i}$，且 $J_{t_{i+1}}$ 内任一距离的每个点对至少被一扇窗包含。否则其左端点 $<t_i-1$ 且右端点 $>d-t_i$。当 $t=0$ 时两个窗都取整尺。对每扇窗按第 2 节分层，每个窗的每一层独立分配 $2m$ 份样本，$m=\lfloor n/(4kD)\rfloor$。不对同一份样本的相交子矩阵主张独立性。

对每一层分别取独立标准圆对称复高斯辅助矩阵 $G$，行数是删除该层前的剩余点数，列数为 $m$。设 $\mathcal L_i z$ 为两窗各层的 $A(z)G$ 直和。$A(z)$ 表示按 (4) 压缩的位移，始终按原重数归一。令
$$
        \Gamma_i=m^{-1}\mathcal L_i^*\mathcal L_i,\qquad
        D_i=\mathbb E\Gamma_i.
$$
$D_i$ 为对角阵，因为不同滞后的条目不交。其对角元在 $[0,2]$，在 $J_{t_{i+1}}$ 上至少 $1/2$。在过渡区不要求下界，那里即使只剩一个点对也允许。

由[矩形设计矩界](fwd-rectangular.md) 式 (1)，对每组取固定整数 $k_0>4L+4$、$s_0=\lceil 10\log(4dn)\rceil$。其 $u=O(n^{1-\delta/2}+s_0 d^{1/k_0})$，故 $u=O(n^{1-\delta/2})$。使用 Markov 和有限次并集，可取同时满足
$$
 \|\Gamma_i-D_i\|\le n^{-\delta/5},\qquad \|\mathcal L_i\|\le2\sqrt m \quad(0\le i<k)
$$
且概率至少 $1/2$ 的好设计集合，记条件平均为 $\mathbb E_+$。这是与参数无关的共轭不变集合。

对输入 $y_i=\mathcal L_i x$，令 $R_i$ 为 $\mathcal L_i$ 限制到 $P_{i+1}$ 子空间的左伪逆，输出补零到全空间。因最小奇异值至少 $\sqrt m/2$，有
$$
 \|R_i\|\le2/\sqrt m,\qquad
 H_i=R_i\mathcal L_i(P_i-P_{i+1}),\qquad
 \|H_i\|\le 4 n^{-\delta/5}.
$$
最后一式来自 Gram 的非对角块。记 $z_0=0$ 并在各步取
$$
 z_{i+1}=R_i y_i-H_i z_i,\qquad
 z_{i+1}-P_{i+1}x=-H_i(z_i-P_i x).
$$
因为 $\mathcal L_i(I-P_i)=0$，这两个式子没有舍弃任何未知滞后。最终 $\chi z_k$ 是叠加输入的线性变换 $R_G$，有
$$
 \|R_G\|\le C/\sqrt n,\qquad
 \|\chi z_k-\chi x\|\le (4n^{-\delta/5})^k\|x\|\le n^{-1/2}.        \tag{6}
$$
可取 $k>5(L+2)/\delta$，用 $\|x\|=\|D_A(x)\|_F\le\sqrt d$。这里同一个 $k$ 先固定，再选 $s=2^k t$ 和分配样本。过渡区的未知参数并未按零处理，只有第一次迭代从零开始。

## 4. 把近似左逆变为统计规则

每个窗的每一层在实际样本中只保留删除该层之前的全部剩余点，在辅助设计中才作行投影。令 $\mathcal B_G$ 为各组独立变化的对称矩阵变量右乘各自 $G$ 后投影到该层行、再取直和的映射。各组中心记为 $\boldsymbol C$。在真协方差 $\boldsymbol\Sigma(x)$，$\mathcal B_G(\boldsymbol\Sigma(x)-\boldsymbol C)$ 逐组给出第 3 节使用的信号。

令 $f$ 为任一有界平移规则，$v=E(\chi x)$。用 $F(u)=\mathbb E f(u+\sigma g/\sqrt n)$ 的原点 Taylor 多项式 $P$ 构成
$$
          \widetilde P(M)=\mathbb E_+ P(R_G\mathcal B_G(M-\boldsymbol C)).
$$
这是整个正定锥直积上同一个多项式。按照 [v14 全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md) 第 3.1 节，存在无偏样本统计量，平方误差至多
$$
 2\,\mathbb E_+\sum_{j\ge0} j!(C_1/n)^j
      \|(P-v)_j(\chi z_k)\|^2 .                                  \tag{7}
$$
下标为 $j$ 阶导数除以 $j!$。为说明中心随设计而变仍可用 (7)，给出计算。单位基点的似然系数 Gram 矩阵 $K_j$ 满足
$$
 \mathbb E\|\mathcal B_G^{\otimes j}w\|^2\le j!\langle w,K_jw\rangle.
$$
先不投影有等式，由每组 $2m$ 份样本的行列式核相乘并比较总次数；行投影逐槽收缩。真值处的 $\widetilde P$ 系数与 $w$ 配对后，用 Cauchy 和 (6)，平方至多
$$
 2(C^2/n)^j\,\mathbb E_+\|P_j(\chi z_k)\|^2\,j!\langle w,K_j w\rangle .
$$
向量输出逐坐标求和。故每阶都在可逆像空间中。白化合同与 $K_j$ 交换，每槽代价至多三，取 $C_1=9C^2$。在单位点无偏反演后，由全锥上各组散布矩阵的联合完备性，同一规则在真值有上述方差上界。零阶用 Jensen 包括目标 $v$。

将 (7) 中的和写成 $P-v$ 在中心 $\chi z_k$、复方差 $C_1/n$ 的圆高斯平方积分。位移 $h=\chi z_k-\chi x$ 满足 $n\|h\|^2\le1$。对任一多项式 $Q$ 和 $\lambda>0$，
$$
 \mathbb E_Z\|Q(h+\sqrt\lambda Z)\|^2
 \le e^{\|h\|^2/\lambda}\,\mathbb E_Z\|Q(\sqrt{2\lambda} Z)\|^2 ,
$$
其中 $Z$ 标准圆对称复高斯。事实上给右边的独立两份 $\sqrt\lambda Z$ 中一份用全纯再生核 $\exp\{\bar Z^\top h/\sqrt\lambda\}$ 平移，再用 Cauchy。取 $\lambda=C_1/n$，令原点截断趋于无穷。对 $\sigma^2>4C_1$，平移后的平方积分收敛对有界真值一致，因原点 $j+l$ 次项贡献的加权范数至多
$$
 \|f\|_\infty (2\sqrt{C_1}/\sigma)^j
       (\sqrt{2n}\|\chi x\|/\sigma)^l/\sqrt{l!}
$$
（取中心 $\chi x$，复方差 $2C_1/n$）。应用实 Hermite 与复单项式等距，即得受截尾目标的样本风险至多 $C\mathcal H_\sigma$。恢复中心再用 (5)，
$$
              \mathcal M_A\lesssim\mathcal H_\sigma+r^2t .          \tag{8}
$$

## 5. 逆向不受窗口外距离干扰

取 $B$ 的全体点，按 $J_t$ 费用分层。对每一层构造方阵 $N_i$，只保留 $D_B(\chi x)$ 的该层行及当时的剩余列，层内列权一、以后各层列权二。则 $\sum_i\mathrm{sym}\,N_i=D_B(\chi x)$，$\|N_i\|\le14r$。每一层矩阵是 $\chi x$ 的函数，线性部分事先删去 $J_t$ 外坐标即可。由 (4) 和矩形设计矩界，$\|z\mapsto N_i(z)G_i\|\le C\sqrt n$ 的实设计概率至少一半。这里 $N_i(z)$ 的输入为已截尾的平移坐标，不会将 $\chi$ 乘两次。

先取较简单的粗界。记 $T_*=T_0+3rI/4$，$s_*=1-2|a|+3r/4$。对小常数 $\alpha$，$T_*+\alpha s_* E(\chi x)$ 属于原参数集。把截尾平移复制成层数 $D$ 份，噪声放大 $\sqrt D$。对各层 $D\alpha N_i$ 用[单侧高斯设计](one-sided.md) 第 5 节。对应独立样本相加除以 $\sqrt D$，所得协方差为 $I+\alpha D_B(\chi x)$。接着用[逆向稿](reverse-cubic.md) 第 4 节的已知噪声变换即可回到上述可行参数的样本。各层风险代价至多四，层数固定。恢复目标后得 $\mathcal H_\sigma\lesssim\eta^{-2}\mathcal M_B$。

## 6. 乘积先验将谱因子降到 $H^3$

令 $H=\eta^{-1/2}$。若 $nr^2\le1$，直接用 v14 定理 2。若 $nr^2>1$ 且 $H>n^{\delta/2}$，则 $\log(1+d/(nr^2))=O_{K,L,\delta}(H^3)$，由 [v7 对数界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v7/upper.md) 得结论。

在余下范围，对截尾平移的参数集 $\chi\mathcal X$ 使用[余数分组稿](rev-eta.md) 第 2、3、5 节。投影后各组位移的算子范数至多 $14r$，令 $\theta=\alpha H^{-3/2}$，把该稿的 $\alpha$ 取小七倍后，乘积先验的所有组合仍然合法，给出其余组后仍可使用同一中心 $C=(T_0+rI/2)_{BB}$。固定一组 $J$，以 $W=C^{-1}$，在第 5 节的每一层使用
$$
       H^{-3/2}W^{1/2}N_i(P_J\chi x)W^{1/2}.
$$
这里 $N_i$ 仍指不重复施加 $\chi$ 的线性读取。由该稿式 (7) 得 Frobenius 映射范数为常数。式 (9) 的同一逐行证明给输出平方和范数至多 $C' H n^{1-\delta/2}\le C'n$，因为每行只保留 $J_t$ 中的条目。各层真信号的算子范数由 $O(H^{1/2}r)=O(1)$ 控制。于是每层仍满足单侧设计引理，选足够小的固定 $\alpha$ 即可。加入其余组已知噪声，逐组用独立先验求和，该稿 (15) 的证明原样适用。这里没有高主块的额外实验，故无预备失败概率项。得到
$$
             \mathcal H_\sigma\lesssim H^3\mathcal M_B .
$$
结合 (8) 完成 (2)。没有要求 $\mathcal X$ 本身在截尾或任意单组投影下保持不变。
