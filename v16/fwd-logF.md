# 正向比较的多窗口与一份共用高块平移

2026 年 12 月 17 日，v15 后研究草案。目的在于放宽[原窗口判据](windows.md)中的 $n^{2-2\delta}$ 条件。关键是只对低行反复开窗。极高费用点构成的主块先用与 $n$ 同阶的样本处理一次，所得平移在设计中可以重复投影。全锥反演时该平移只有一个输入槽。

## 1. 命题

沿用[窗口稿](windows.md)的记号，固定 $K,L\ge1$，假设 $d\le K n^L$。记
$$
 F=\max(1,dr^2/n^3),\qquad D=\log(4d),\qquad
 J_t=\{h\in\{0,\ldots,d-1\}:h\le d-t\}.
$$
设 $0\le t\le d$ 为整数且
$$
 W_{\rm eff}(t)=\sum_{h\in J_t}\frac1{\max(m_h,n/r^2)}
                      \le\frac{n^2}{F D^{64}}.                   \tag{1}
$$
取 $s=4t$，令 $\chi$ 为窗口稿第 2 节的平滑截尾。若 $s=0$，取 $\chi=1$。设 $\mathcal H_\sigma$ 为观察 $\chi x+\sigma g/\sqrt n$、在原参数集上估计 $E(\chi x)$ 的极小极大平方风险。则有固定 $\sigma=\sigma(K,L)>0$ 使
$$
 \boxed{\quad\mathcal M_A
     \lesssim_{K,L}\mathcal H_\sigma+r^2t+dr^2/n.\quad}          \tag{2}
$$
当 $2s\ge d$ 时，仅 $r^2t$ 已可控制中心估计的全部风险，无需使用截尾试验。以下设 $2s<d$。由窗口稿式 (5)，$\|E(\chi x)\|\le7r$，$\|E(x)-E(\chi x)\|_F^2\le4sr^2$。

对有界 $n$，直接用中心估计及 $dr^2/n$。若 $d<n$，使用[一步中心稿](fwd-cubic.md)的整表正向比较。整表平移先乘 $\chi$ 并补独立高斯可得到截尾平移，故结合上面的目标差即可。增大固定 $\sigma$ 只会放宽 (2)。以下令 $d\ge n$ 且 $n$ 充分大。于是 $\log n\lesssim D\lesssim_{K,L}\log n$。

## 2. 只按截尾前的整张表分两层

令 $b=n/D^{16}$。置 $A_0=A$，对 $a=0,1$ 依次令
$$
 A_{a+1}=\left\{i\in A_a:
   \sum_{j\in A_a:\ |i-j|\in J_t}\frac1{m_{|i-j|}}>b\right\},
 \qquad L_a=A_a\setminus A_{a+1},\qquad R=A_2.
$$
不对窗口或子尺重新归一。全表的有向费用和至多 $2d$，从而
$$
           |A_1|\le 2d/b\le 2 n^2F D^{16}/r^2 .
$$
在 $A_1$ 内，$m_h<n/r^2$ 的距离合计有向费用至多 $2nW_{\rm eff}/r^2$。对应费用超过 $b/2$ 的行至多 $4nW_{\rm eff}/(r^2 b)$。其余距离对每行用 Cauchy，再对行求和，行费用平方总和至多
$$
 |A_1|\!\sum_{\substack{i,j\in A_1,\ |i-j|\in J_t\\m_{|i-j|}\ge n/r^2}}
                \frac1{m_{|i-j|}^2}\le 2|A_1| W_{\rm eff}.
$$
于是由 (1)
$$
       |R|\le\frac{4n W_{\rm eff}}{r^2 b}
              +\frac{8 |A_1| W_{\rm eff}}{b^2}
          \le\frac{n^2}{r^2}\left(\frac4{F D^{48}}+\frac{16}{D^{16}}\right).
                                                                    \tag{3}
$$

**高块只处理一次。** 留 $\lfloor n/3\rfloor$ 份完整的 $R$ 块样本。由 (3) 及[一步中心稿](fwd-cubic.md)第 7 节的高块证明，可以把下列一份理想平移上的有界规则替换为用这些样本的规则
$$
             T=D_R(x)+\sigma_R g_R/\sqrt n,\qquad
             D_R(x)=(D_A(x))_{RR}.                               \tag{4}
$$
$g_R$ 是实对称矩阵空间的标准高斯。$\sigma_R$ 固定。截尾范围之外的全部距离也保留在 $D_R(x)$ 中。这里给出该调用的细节。在 $R$ 内取局部重数大于 $\tau n/r^2$ 的全部距离，以其局部 Frobenius 归一化基张成 $\mathcal V$。平方和的算子范数至多 $|R|r^2/(\tau n)$，选 $\tau$ 充分大，可使其不超过任一预先给定的小常数乘 $n$。也可先固定 $\tau=1$，由 (3) 对充分大 $n$ 直接得到此结论。其余距离平方 Frobenius 之和至多 $2\tau n$。应用[中间重数稿](fwd-info-cubic.md)第 2 节，读取整个矩阵，给每个真实点的风险乘固定常数并加 $O(dr^2/n)$。所用目标为 $E(\chi x)$，球半径可取 $7r\sqrt d$。全程无需 $R$ 本身是完整尺。

## 3. 用整数端点上的多扇窗保持目标距离

令 $k=\lceil4D\rceil$。用到的边缘宽度可以是实数，取窗口时只保留所给闭区间内的整数点。置
$$
    a_i=(t-1)_+ + i t/k\quad (0\le i<k),\qquad a_k=2a_{k-1}.
$$
$P_i$ 表示在 $h\le d-1-a_i$ 的距离上保留的坐标投影，$\mathscr P_i$ 表示在 $R\times R$ 矩阵上保留这些距离条目的投影。$P_0$ 保留 $J_t$，$\chi P_k=\chi$，因为 $t\ge1$ 时 $a_k\le4t-2$。若 $t=0$，这些投影全为恒等。第 $i$ 步从 $P_i$ 过渡至 $P_{i+1}$，$0\le i<k$。

* 对 $i<k-1$，令 $q_i=2k$。
* 对 $i=k-1$，令 $q_i=1$。

取 $q_i+1$ 扇窗
$$
        W_{i,j}=[u_{i,j},d-1-a_i+u_{i,j}],\qquad
       u_{i,j}=j a_i/q_i,\qquad 0\le j\le q_i.
$$
窗内距离属于 $P_i$。任一距离属于 $P_{i+1}$ 的点对，设其左端距零为 $v$，右端距 $d-1$ 为 $w$，故 $v+w\ge a_{i+1}$。当 $v\ge a_i$ 时直接取 $u=a_i$。否则取不超过 $v$ 的最大网格值 $u$，由
$$
                  a_i/q_i\le a_{i+1}-a_i
$$
知 $a_i-u\le w$，该窗包含此点对。网格零宽时所有窗相同，结论仍成立。

在每扇窗的每一层 $a=0,1$ 分配 $2m_i$ 份独立的实际样本，读取其在 $A_a\cap W_{i,j}$ 上的协方差。令
$$
         m_i=\left\lfloor n/(200k^2)\right\rfloor\ (i<k-1),
               \qquad m_{k-1}=\lfloor n/32\rfloor .
$$
早期样本总数至多 $4(k-1)(2k+1)n/(200k^2)\le 3n/50$，末步至多 $8n/32=n/4$，结合高块预留总数小于 $n$。重复区间也可以独立分配。空块可略去。

## 4. 辅助设计与递推

写 $D_{i,j,a}(z)$ 为 $D_A(z)$ 压到 $A_a\cap W_{i,j}$ 后只取 $L_a\cap W_{i,j}$ 输出行的矩形矩阵。输入仍为完整的距离坐标 $z$。每个映射的 Frobenius 范数至多一，输出平方和算子范数至多 $b$，输入平方和至多 $d$。第二条来自非负矩阵行和，每个距离在固定行至多两个条目，并用第 2 节的行费用界，第三条用总迹。各组取独立标准圆对称复高斯 $G_{i,j,a}$，行数为所在点集大小，列数为 $m_i$。定义
$$
        \mathcal L_i z
         =\left((m_i^{-1/2}D_{i,j,a}(z)G_{i,j,a})_{j,a},
                       \mathscr P_i D_R(z)\right) .
$$
高块的最后一项是确定映射。$\mathcal L_i(I-P_i)=0$，且 $D_i^0=\mathbb E\mathcal L_i^*\mathcal L_i$ 为对角阵，在 $P_{i+1}$ 上对角值至少 $1/2$。不同距离支持不交，且对于被保证保留的点对，$R$ 内的由末项计入，其他点对在某扇窗内由最早被删除端点所在层至少读取一个方向。这里不需要 $D_i^0$ 有固定的上界。

由[矩形矩界](fwd-rectangular.md)式 (1)，取固定整数幂阶 $k_0>\max(1,2L)$，矩阶取 $\lceil 20\log(4dn)\rceil$。该式的 $u=O_{K,L}(b+Dd^{1/k_0})=O_{K,L}(b)$。因 $m_i\gtrsim n/D^2$，单组归一化 Gram 偏差的该矩范数至多 $C_{K,L}D^{-7}$。各步最多 $2(2k+1)$ 组，总计 $O(D^2)$ 组。由 Markov 和并集界，可选一个共轭不变好设计集合，概率至少一半，在其上
$$
       \|\mathcal L_i^*\mathcal L_i-D_i^0\|\le D^{-5}
                                \qquad(0\le i<k).                  \tag{5}
$$
例如逐组取阈值 $2C_{K,L}D^{-7}$ 后直接相加。以下记在此集合上的条件平均为 $\mathbb E_+$。

令 $R_i$ 为 $\mathcal L_i$ 限制到 $P_{i+1}$ 的左伪逆，值域嵌回整个坐标空间。由 (5) 和 $D_i^0$ 的对角性，
$$
   \|R_i\|\le 2,\qquad
   H_i=R_i\mathcal L_i(P_i-P_{i+1}),\qquad
   \|H_i\|\le4D^{-5}=:\delta .
$$
对输入 $y_i$ 定义 $z_0=0,\ z_{i+1}=R_i y_i-H_i z_i$。当 $y_i=\mathcal L_i x$ 时有
$$
   z_{i+1}-P_{i+1}x=-H_i(z_i-P_i x).
$$
因此 $\|\chi z_k-\chi x\|\le\delta^k\sqrt d\le n^{-1/2}$，用 $\|x\|=\|D_A(x)\|_F\le\sqrt d,\ d\ge n$。

## 5. 一份高块平移如何在所有步骤共用

将每个低行样本块的协方差作为独立变化的全对称矩阵变量 $M_{i,j,a}$，中心为对应 $C_{i,j,a}$。令 $V_{i,j,a}$ 为该样本块内选取 $L_a$ 行的坐标投影。高块平移均值用**单个**实对称矩阵变量 $u$。定义联合设计
$$
  \mathcal B_G(X,u)
   =\left((V_{i,j,a}X_{i,j,a}G_{i,j,a})_{i,j,a},
                     \sqrt n\,u/\sigma_R\right).
$$
其输出写为 $(v_i,v_R)$，其中 $v_i$ 代表该步全部低行组，$v_R$ 只有一份。在这些量上取线性变换 $R_G$，执行第 4 节递推后输出 $\chi z_k$，递推的各步输入指定为
$$
                  y_i=(m_i^{-1/2} v_i,\
                                 \sigma_R\mathscr P_i v_R/\sqrt n).
$$
在真实点 $(X,u)=(M-C,D_R(x))$ 上恰得第 4 节的 $\mathcal L_i x$。同一份 $v_R$ 通过不同确定投影重复使用。对任意输入，第 $i$ 步的贡献在最终输出至多为
$$
       2\delta^{k-1-i}
          \left(m_i^{-1/2}\|v_i\|+\sigma_R\|v_R\|_F/\sqrt n\right).
$$
对高块直接求系数之和，对低行用 $\|v_i\|\le\|(v_i,v_R)\|$（右侧表示整个直和范数），有
$$
     \|R_G\|\le\frac{C}{\sqrt n}
          \left(1+\frac{k\delta}{1-\delta}
                       +\frac{\sigma_R}{1-\delta}\right)
          \lesssim n^{-1/2}.                                    \tag{6}
$$
早期多步较小的样本数已被末步的收缩因子吸收。此处没有复制同一输入的独立噪声。

## 6. 联合全锥反演与风险

在各协方差基点为单位、平移基点为零时，似然二阶核为
$$
 \prod_{i,j,a}\det(I-X_{i,j,a}Y_{i,j,a})^{-m_i}
                  \exp\{n\langle u,v\rangle_F/\sigma_R^2\}.
$$
指数因子**只取一次**。令 $K_j$ 为联合似然的 $j$ 阶系数 Gram 算子，窗口序号另用哑指标。按[联合反演](rev-info-forward-mask.md)式 (5) 的纯幂比较，逐槽作行投影只收缩，故
$$
   \mathbb E\|\mathcal B_G^{\otimes j}w\|^2
                          \le j!\langle w,K_jw\rangle .
$$
对有界平移规则 $f$，取其高斯平滑函数在零点的 Taylor 多项式 $P$，在整锥直积及平移均值空间上定义
$$
      \widetilde P(M,u)=
             \mathbb E_+ P(R_G\mathcal B_G(M-C,u)).
$$
真值处的平移输入为 $\chi z_k$，可以依赖于设计。由 (6)、Cauchy 及好集合概率至少一半，逐阶与张量 $w$ 配对的平方至多
$$
     2(C_1/n)^j\,\mathbb E_+\|P_j(\chi z_k)\|^2
                                j!\langle w,K_j w\rangle .
$$
按[原窗口稿](windows.md)式 (7) 和[联合反演](rev-info-forward-mask.md)第 4 节，得到同一个无偏统计量在各真实点关于目标 $v_*=E(\chi x)$ 的平方风险至多
$$
           2\,\mathbb E_+
               \sum_{j\ge0}j!(C_2/n)^j
                          \|(P-v_*)_j(\chi z_k)\|^2 .
$$
基点改变在每个协方差槽上的合同范数至多三，平移槽线性部分是恒等，故 $C_2$ 不含组数因子。完备性用于有限个独立正定锥和一个平移空间的直积。组数随 $n$ 增长不影响任一固定模型上的论证。

由第 4 节末的 $n\|\chi z_k-\chi x\|^2\le1$，按窗口稿第 4 节的复圆高斯平移不等式并将方差放大两倍，可在中心 $\chi x$ 估计最后一个和。取 $\sigma^2>4C_2$，同一节的一致截断与 Hermite 等距给出风险至多固定常数乘原平移规则的风险，加任意小误差。将输出投影至半径 $7r\sqrt d$，再固定所有低行原始样本，按第 2 节将 (4) 替换成预留的真实高块样本。两类实际数据分批独立，替换仅作一次，附加项为 $O(dr^2/n)$。结合目标截尾误差得到 (2)。
