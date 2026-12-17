# 对困难距离能量判据的独立复核与加强

2026 年 12 月 17 日。复核对象为 [trial-energy.md](trial-energy.md)。没有在式 (3)、(5)–(7) 或两项引用中发现推翻结论的问题。以下将原文式 (7) 的指数从 $1/4$ 提到 $1$。仍然是必要条件，未证明完整球上存在发散风险比。

## 1. 原文核查

* **求积。** 对 $lI-U-D$ 的包含关系成立，$D=lI-U$。每个 $h\in lI$ 在 $U+D$ 中按有序对计恰有 $|U|$ 个分解。求积后 Cauchy 给 $\|P\|_\infty^l\le\sqrt{|D|/|U|}\max_j|P(t_j)|^l$，取 $2/l$ 次方就是式 (3)。对固定 $x$ 平移核不改变其作为 $t$ 的频率支持。截断中的行方差上界为 $16 b N v_0$，尾指数 $b_0^2/(128 b N v_0)=128[1+\log(q/N)]$，比所需的四倍有余量。
* **组合引用。** [Petridis 所列 Ruzsa 定理 1.2](https://arxiv.org/pdf/1101.3507#page=2)的条件为 $|A+B|\le\alpha|A|,\ k+l>1$，上界为 $|kB-lB|\le\alpha^{k+l}|A|$。置 $A=I,B=-I,k=l=2$ 正确。[Reiher 与 Schoen 定理 1.2](https://arxiv.org/pdf/2308.10245#page=2)允许 $K\ge1,\ 0<\varepsilon<1/2$，能量至少 $|I|^3/K$ 时存在大小至少 $(1-\varepsilon)K^{-1/2}|I|$、差集倍数 $O_\varepsilon(K^4)$ 的子集。原文代入 $K=1/\delta$ 和 $\varepsilon=1/4$ 正确。
* **式 (5)。** 按 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/main.md)，$R_B\gtrsim j^8\min(1,j^{16}/(j^{5/2}j^{14}))\gtrsim j^{15/2}$，故 $t$ 取整不影响数量级，$d/n\lesssim R_B$。在 $W_t\le n^2/F^3$ 假设下，[相图稿](sharp.md)第 3 节的应用条件满足，不用 $t$ 的最小性。合并给 $R_A\le C R_B+C t$，取 $c_1<1/(2C)$ 得矛盾。此处引用比较结果，未重证全部依赖。
* **式 (6)–(7)。** $n^2/F^3\asymp j^{5-3/2}=j^{7/2}$，切除重数阈值为 $4dF^3/n^2\asymp j^{9/2}$。余项分档时最大上端点至多为该阈值的两倍。每项至多 $2/M$，所以结论和非空性正确。对大小至少 $nM$ 的子集，原文式 (4) 的噪声项不超过 $\delta^{-1/2}$，可被第一项吸收。反解时需用该子集自身的归一化能量，原文已如此处理。

## 2. 更强的能量判据

令 $I$ 为 $N$ 个正滞后，$s_h=d-h\ge s$，$m_h\le M$，$\delta=\mathcal E(I)/N^3$。同一完整球模型下有
$$
 \boxed{\quad
       \mathcal M_S\ \gtrsim\
       \frac{s r^2\delta}{1+\log(1/\delta)+n\beta r^2 M/N}.
       \quad}                                                    \tag{A}
$$
与原文相同，若能在先验支持上一致控制单个滞后的观测 Fisher 信息，则可将 $\beta M$ 换成该上界的常数倍。要点是先抽取一批小倍增块，再用三个频率的表示数调节先验方差。只保留能量最大的单块会损失跨块表示。

### 2.1 找到小倍增邻域和富含三元表示的锚块

以下所有有限集均视为整数集，$S_X(t)=\sum_{x\in X}e^{ixt}$，圆周测度归一化。记 $E=\delta N^3$。只要剩余集合 $W$ 的能量至少 $16^{-4}E$，就用 Reiher–Schoen 定理抽取一个子集 $B_i$ 并从 $W$ 中删除。取 $\varepsilon=1/4$，参数 $K_W=|W|^3/\mathcal E(W)$。由 $K_W\le16^4/\delta$，
$$
       |B_i|\ge\tfrac34\sqrt{\mathcal E(W)/|W|}
                 \ge c_0\sqrt\delta\,N,\qquad
       |B_i-B_i|\le C\delta^{-4}|B_i|,\qquad
       c_0=\tfrac34\,16^{-2}.
$$
块数至多 $c_0^{-1}\delta^{-1/2}$。含末尾余集任意一个坐标的四元组总数至多
$4\|S_W\|_4\|S_I\|_4^3\le E/4$，这里 $W$ 为停止时的余集。等式采用 $x_1+x_2=x_3+x_4$ 的次序，与定义的能量完全相同。

对四个有序块 $B_i,B_j,B_k,B_l$，只保留贡献至少
$$
          \theta N^3,\qquad \theta=(c_0^4/4)\delta^3
$$
的组合，允许块指标重复。被舍去的贡献至多 $E/4$，因此仍有至少 $E/2$ 个四元组。若两个块 $X,Y$ 同时出现在某个保留组合中，由 Fourier 积分及 Cauchy，
$$
 \theta N^3\le
 \left(\int |S_X S_Y|^2\right)^{1/2}
 \left(\int |S_Z S_T|^2\right)^{1/2},\qquad
          \int |S_Z S_T|^2\le N^3 .
$$
$Z,T$ 是其余两块。配对不受共轭的位置限制。因此
$\sum_u |X\cap(Y+u)|^2=\int|S_X S_Y|^2\ge\theta^2 N^3$，一阶和至多 $N^2$。存在一个平移使交集 $V=X\cap(Y+u)$ 至少有 $\theta^2 N$ 个元素。Ruzsa 三角不等式给
$$
       |X-Y|\le\frac{|X-V||V-(Y+u)|}{|V|}
          \le C\delta^{-8}\theta^{-2}N
          \le C'\delta^{-14}N .                                \tag{B}
$$
第一项用差集和平移大小不变。三角不等式本身由每个 $x-y$ 固定一对代表，再对每个 $v\in V$ 记录 $(x-v,v-y)$ 的单射即得。

设 $U_i$ 为与 $B_i$ 同时出现在至少一个保留组合的全部块之并，再加入 $B_i$。若 $X,Y\subseteq U_i$ 均取其中一个整块，再用 (B) 与三角不等式，
$$
     |X-Y|\le |X-B_i||B_i-Y|/|B_i|\lesssim\delta^{-29}N .
$$
其中 $X=B_i$ 或 $Y=B_i$ 时用原差集界。对至多 $O(\delta^{-1})$ 对块取并，
$|U_i-U_i|\lesssim\delta^{-30}N$。故 $|U_i-U_i|/|U_i|\lesssim\delta^{-31}$。这些多项式指数只出现在对数内。

按第一个坐标所属块分配所有保留的四元组。因 $\sum_i |B_i|\le N$，存在 $B=B_i$，记 $U=U_i,\ b=|B|$，使
$$
  \sum_{h\in B}r(h)\ge\tfrac12\delta N^2 b,\quad
  r(h)=\#\{(u,v,w)\in U^3:u+v-w=h\}.
$$
确实，每个被分配的四元组的另外三个坐标都属于 $U$。同时
$$
 R=\sqrt\delta\,N^2,\qquad
       1\le r(h)\le\int|S_U|^3\le\sqrt{|U|\mathcal E(U)}\le R
       \qquad(h\in B).
$$
下界使用 $B\subseteq U$，上界用 $\mathcal E(U)\le\mathcal E(I)$。因此权重 $a_h=r(h)/R$ 满足 $0<a_h\le1$ 及
$$
                  A=\sum_{h\in B}a_h\ge \tfrac12 b\sqrt\delta.   \tag{C}
$$

### 2.2 三元表示核的求积

令 $q=|2U-2U|$。由 Petridis 所列定理 1.2，$q\lesssim\delta^{-124}N$，故
$$
                 L=1+\log(q/b)\lesssim1+\log(1/\delta).
$$
选至多 $q$ 个节点和正权重，对全部频率 $2U-2U$ 的三角多项式精确求积，存在性按原文第 2 节。写
$$
 Q(t)=\sum_{h\in B}z_he^{iht},\quad
 P(t)=\sum_{h\in B}a_h z_he^{iht},\quad
 C_U(t)=S_U(t)|S_U(t)|^2 .
$$
$C_U$ 的第 $h$ 个 Fourier 系数就是 $r(h)$。对任一 $x$，$Q(t)C_U(x-t)$ 关于 $t$ 的频率支撑在
$B-2U+U\subseteq 2U-2U$。于是
$$
 P(x)=R^{-1}\sum_j w_j Q(t_j) C_U(x-t_j).
$$
同一求积对 $|S_U(x-t)|^2$ 和 $|S_U(x-t)|^4$ 亦精确，故
$$
      \sum_j w_j|C_U(x-t_j)|
         \le\sqrt{|U|\mathcal E(U)}\le R,\qquad
      \|P\|_\infty\le\max_j |Q(t_j)| .                          \tag{D}
$$
**截断的是 $Q$，真正的 Toeplitz 系数来自 $P$。** 在这里进行系数加权，避免为了所有 $h$ 的最小表示数付费。

### 2.3 加权坐标的 van Trees 下界

令 $z_h$ 有原文第 3 节的截断先验，把维度改为 $b$，底方差取 $r^2/(2^{18}Lb)$，截断行取 $4\operatorname{Re}Q(t_j)$ 和 $4\operatorname{Im}Q(t_j)$。当绝对值均至多 $r/4$ 时，由 (D) 得 $2\|P\|_\infty\le r/4$。因此真实 Toeplitz 扰动可取系数 $a_hz_h$，中心仍平移至 $T_0+3rI_d/4$。权重全正，支撑紧。逐行先验 Fisher 信息估计不变，得 $O(Lb/r^2)$。观测对 $z_h$ 的单份 Fisher 信息则多出因子 $a_h^2$，不超过 $8\beta M a_h^2$。目标的对应系数对 $z_h$ 的导数为 $a_h$，故
$$
 \begin{aligned}
 \mathcal M_S
  &\gtrsim s \sum_{h\in B}\frac{a_h^2}{Lb/r^2+n\beta M a_h^2}\\
  &\ge s\,\frac{A^2}{L b^2/r^2+n\beta M\sum_{h\in B}a_h^2}\\
  &\ge s\,\frac{A^2}{L b^2/r^2+n\beta M A}.
 \end{aligned}                                                  \tag{E}
$$
后两步是 Cauchy 和 $a_h^2\le a_h$。由 (C) 与 $b\gtrsim\sqrt\delta N$ 得 $b^2/A^2\le4/\delta$、$1/A\lesssim1/(\delta N)$，代入 (E) 得 (A)。

## 3. 对原文式 (7) 的影响

在原检验点，令 $J$ 为 $d-h\ge t,\ m_h\le M$ 的任意正滞后子集。令 $\delta_J=\mathcal E(J)/|J|^3$。只要 $|J|\ge nM$，用 (A) 和 $t\asymp R_A$ 得
$$
 \rho\lesssim \frac{1+\log(1/\delta_J)}{\delta_J}.
$$
分 $\delta_J\le1/\rho$ 和其余情况即得
$$
     \boxed{\quad \delta_J\lesssim (1+\log\rho)/\rho.\quad}       \tag{F}
$$
原文最后的 $O((\log\log j/\log j)^{1/4})$ 也可相应改为 $O(\log\log j/\log j)$。小于该规模的 $J$ 仍有
$$
       \delta_J\lesssim \frac{1+\log\rho+nM/|J|}{\rho}.
$$
以上右边大于一时只作平凡界。没有把不同子集的下界相加。这里的加强是新推导草案，尚未接受外部复核或独立查新。

## 4. 只有平均重数时

设已知 $\bar M=N^{-1}\sum_{h\in I}m_h$。令 $I'$ 删去重数超过 $8\bar M/\sqrt\delta$ 的滞后，删去数至多 $\sqrt\delta N/8$。任意一个坐标固定为某元素后，四元组数不超过 $\int |S_I|^3\le\sqrt\delta N^2$。乘四计及四个位置，删除共至多损失能量的一半。因而 $|I'|\ge7N/8$，归一化能量至少 $\delta/2$。将 (A) 应用于 $I'$ 得
$$
 \mathcal M_S\gtrsim
 \frac{s r^2\delta}{1+\log(1/\delta)+n\beta r^2\bar M/(\sqrt\delta N)} .
$$
在检验点上，对 $d-h\ge t$ 的任意非空正滞后集 $I$，这还给
$$
 \delta\lesssim\frac{1+\log\rho}{\rho}
                    +\left(\frac{n\bar M}{\rho N}\right)^{2/3}.
$$
确实当 $\delta\ge 1/\rho$ 时对数项至多 $\log\rho$，分两项谁更大即可。这个版本允许少数任意高重数的例外，并未断言单纯平均重数可替代式 (A) 的最大重数。

## 5. 复算范围

用 $N=1,3,8,13,32$，每个大小随机选择 30 组 $B\subseteq U\subseteq I\subseteq[1,94]$，在 $2(\max U-\min U)+1$ 个等距圆周节点上核对式 (D)，每组检查 13 个独立测试角。重构的最大绝对误差约为 $7.56\times10^{-14}$。同时检查三档正噪声参数下式 (E) 的两步标量不等式。这里使用更大的等距求积网，只验证卷积恒等式和权重归一化，不验证稀疏求积节点的存在性或任何渐近常数。
