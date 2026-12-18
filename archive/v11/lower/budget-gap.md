# 单尺预算上界在真实同差类中可损失近乎整个对数

2026 年 12 月 17 日，独立推导，尚未形式化。记号与 [重组引理](recombination.md)、[v7 单尺预算](../../v7/upper.md) 相同。

**命题。** 对充分大的整数 $q$，存在维数 $d$、一张完整重数表和实现该表的两把非镜像同差尺，使
$$
 \log d\asymp q\log q,\qquad n=q^3,\qquad r=1,\quad a=0,\quad \beta=1 .
$$
该类的每把尺 $S$ 都满足
$$
 G\asymp d,\qquad
 \frac{d}{q\log q}\lesssim\mathcal M_S\lesssim\frac d q,\qquad
 \frac G{\mathcal M_S}\gtrsim\frac{\log d}{\log\log d}. \tag{A}
$$
因此，若仅用 $G$ 同时估计单尺风险的上下界，不能把 v7 的一般对数损失降到 $o(\log d/\log\log d)$。这项结论针对 $G/\mathcal M_S$。事实上这里同差尺之间的真实风险比有常数上界，见第五节。

## 一、例外频率

置 $K=q^3$，$W=(4K)^{4q}$。可取 $1\le b_1,\ldots,b_K\le W$，满足
$$
 \sum_j c_j b_j\ne0\quad
 (c_j\in\mathbb Z,\ 0<\sum_j|c_j|\le2q).                    \tag{B}
$$
独立均匀选取整数时，每个给定非零关系的概率至多 $1/W$，因为固定其余变量后至多剩一个选择。写成不超过 $2q$ 个带符号的单位向量之和，候选关系数至多 $\sum_{l=1}^{2q}(2K)^l<W$。这也保证 $b_j$ 互异。

令 $B=64W$，$d=12B^6=6Q$，$D=4Q$，取
$$
 E=\{D+3+16b_j:1\le j\le K\}.
$$
所有例外位于 $(D,D+B)$，两两至少相隔十六。

## 二、真实标记集合

以下是 [四段稿](../four-regimes.tex) 的造尺步骤在单一重数时的具体化，列出细节以说明任意满足 (B) 的偏移都可以使用。所有区间都在整数上。目标计数为
$$
 m_e=1\quad(e\in E),\qquad
 m_h\gtrsim d/K^2\quad(|h-D|\le32B,\ h\notin E),\qquad
 m_h\gtrsim\min(d-h,|h-D|)\quad(|h-D|>32B).                 \tag{C}
$$
在 $[0,d-4]$ 上用差 $1,2,3$ 及 $H=\bigcup_{e\in E}[e-3,e+3]$ 连无向边，最大度不超过 $6+14K$。$N(F)$ 表示 $F$ 中各点的开邻域并。置
$$
 U_0=[0,Q-4B)\cup[2Q+4B,4Q-4B)\cup[5Q+4B,6Q),\qquad U=U_0\cap4\mathbb Z.
$$
$U$ 是独立集，因为同段及相邻段的距离小于 $D-3$，第一段到第三段的距离大于 $D+B+3$。令 $t=4K^{20}$，强制选中 $F$，由 $[0,t)\cup[d-t,d)$ 中的四的倍数、$x=d/4$ 和 $x+e-3$（每个 $e\in E$）构成。除 $x$ 外都在 $U$ 内，唯一的禁边为 $(x,x+e-3)$。故 $|U\cap N(F)|=O(K)$。

独立地以概率 $p=1/(20K)$ 标记 $F\cup N(F)$ 外各点，得到 $V$。令
$$
 R=F\cup\{x'\in(U\setminus N(F))\cup V:N(x')\cap V=\varnothing\}.
$$
除既定禁边外无新增禁边，且 $R$ 中各点至少相隔四。对 $|u-D|\le32B+3$、$u\notin H$，有 $\gtrsim d$ 个两端都可标记的候选对，因为 $|F\cup N(F)|=O(Kt)=o(d)$。两端标记且邻域全无标记的概率至少 $p^2(1-p)^{2(6+14K)}\gtrsim K^{-2}$。

对 $|h-D|>32B$，令 $u=4\lfloor h/4\rfloor$，则 $|u-D|>30B$。在 $U$ 中取间隔 $u$ 的对，其个数等于 $U_0$ 中数目的四分之一。按 $u$ 所在范围，分别使用中段内部、第一段到中段、第一段到第三段，$U_0$ 中的数目至少为
$$
\begin{cases}
 2Q-8B-u,& 0\le u\le3Q/2,\\
 \min(Q-4B,2Q-8B,u-Q-8B,4Q-4B-u),&3Q/2<u<D-30B,\\
 \min(Q-4B,u-4Q-8B,6Q-u),&D+30B<u<d .
\end{cases}
$$
以上均 $\gtrsim\min(d-h,|h-D|)$。若 $d-h\le t$，两端的强制点已给出 $(d-u)/4$ 对。否则删去 $U\cap N(F)$ 中的点仍有同阶候选，每对留下的概率至少 $(1-p)^{2(6+14K)}\gtrsim1$，零滞后也成立。

每个目标的 $N_*$ 个候选对共依赖 $O(KN_*)$ 个独立标记位，每位改变至多影响 $O(K)$ 个指示量。逐位揭示，用有界差分不等式，成功数小于 $N_* p_0/2$ 的概率至多 $\exp(-cN_*p_0^2/K^3)$，其中 $p_0$ 是各自成功概率的公共下界。所有随机情况有 $N_*\gtrsim t$、$p_0\gtrsim K^{-2}$，并集失败概率至多 $O(d)e^{-ct/K^7}=o(1)$，因为 $\log d=O(q\log q)$。

固定成功的 $R$，取 $V_0=\{0,1,3\}$，两把尺为 $R\oplus V_0$ 和 $R\oplus(3-V_0)$。直和唯一，由差表卷积，公共计数为
$$
 m_h=3m_h(R)+\sum_{i=1}^3 [m_{h-i}(R)+m_{h+i}(R)]
$$
且计数偶延拓、区间外补零。在 $e$ 处只有 $e-3$ 有一次。其余近滞后至少 $h-3,h+3$ 中有一个不在 $H$，远滞后用上述 $u$ 即得 (C)。两尺都有端点 $0,d-1$，只有第一把含 $1$，而滞后 $e$ 的唯一代表在两尺上都是 $(x,x+e)$，$2x+e>d-1$，所以它们不互为镜像。

## 三、无短关系带来的范数约束

任意复向量 $z$，置 $P(v)=\sum_j z_j e^{16i b_j v}$，$L$ 为绝对值最大的 $q$ 个系数索引，圈上取归一化积分。则
$$
 \sum_{j\in L}|z_j|+\sqrt q\,\|z_{L^c}\|_2
 \lesssim\|P\|_\infty .                                     \tag{D}
$$
确实，展开 $|P|^{2q}$ 后，两个次数均为 $q$ 的多重指标 $\gamma,\lambda$ 只有在 $(\gamma-\lambda)\cdot b=0$ 时才有贡献。因 $\|\gamma-\lambda\|_1\le2q$，条件 (B) 强制 $\gamma=\lambda$。若 $U_j$ 独立均匀分布在单位圆，则
$$
\int_0^{2\pi}|P(v)|^{2q}\frac{dv}{2\pi}
=\sum_{|\gamma|=q}\left(\frac{q!}{\prod_j\gamma_j!}\right)^2
 \prod_j |z_j|^{2\gamma_j}
=\mathbb E\left|\sum_j z_j U_j\right|^{2q}.
$$
所有非零项皆非负。对 $L$ 中各相位要求 $z_j U_j$ 在正实轴左右各 $\pi/3$ 内，概率至少 $3^{-q}$。给定这些相位，余项均值为零，由 Jensen 不等式，$2q$ 范数至少为 $\sum_{j\in L}|z_j|/(2\sqrt3)$。

记 $A=\|z_{L^c}\|_2^2$。若尾部最大平方超过 $A/(2q)$，前 $q$ 项的绝对值和已大于 $\sqrt{q A/2}$。否则逐次选 $q$ 个不同尾部下标，每步尚有平方总和至少 $A/2$。在独立相位矩展开中只保留这类有序元组，并对另一侧取任一排列，得到 $2q$ 次矩至少 $q!(A/2)^q$。用 $q!\ge(q/e)^q$ 即得 (D)，$A=0$ 时无需该步。

## 四、用后验差控制单尺风险

对 (C) 的任意实现 $S$ 和任意有限先验，令 $X$ 为该尺的后验半差，满足 [重组引理 (1)](recombination.md) 的测量内积版本，且 $\|T(X)\|_{\rm op}\le 1$。所以 $\mathbb E X_h^2\lesssim1/(nm_h)$。非例外坐标有
$$
 \sum_{h\notin E}\omega_h\mathbb E X_h^2
 \lesssim \frac{BK^2+d\log d}{n}\lesssim \frac dq.          \tag{E}
$$
为见第一步，远带使用 $(d-h)/\min(d-h,|h-D|)\le1+d/|h-D|$。

用单位指数向量测试 $T(X)$，得
$$
 \left\|\sum_{|h|<d}w_{|h|}X_{|h|}e^{ihv}\right\|_\infty\le1,
 \qquad w_h=1-h/d.
$$
乘 $e^{-iDv}$ 并卷积 $2F_{2B}-F_B$，其中 $F_b(v)=b^{-1}|\sum_{l=0}^{b-1}e^{ilv}|^2$。所得多项式上确界不超过三，频率绝对值小于 $2B$，原来 $|h-D|\le B$ 的系数完整保留，其他系数的乘子介于零与一。减去近带内非例外项，记其多项式为 $N(v)$。由柯西不等式及 (C)，
$$
 \mathbb E\|N\|_\infty^2\le 4B
 \sum_{\substack{|h-D|<2B\\h\notin E}}\mathbb E X_h^2
 \lesssim B^2K^2/(dn)=o(1).
$$
剩下的例外项有共同相位 $e^{3iv}$，去掉后正是 (D) 的多项式，取 $z_j=w_{D+3+16b_j}X_{D+3+16b_j}$。$\mathbb E\|P\|_\infty^2\lesssim1$，因此 $\mathbb E\sum_{j\notin L}|z_j|^2\lesssim1/q$。又由 (1) 的单坐标尾界及并集积分，
$$
 \mathbb E\sum_{j\in L}|z_j|^2
 \le q\,\mathbb E\max_{h\in E}|X_h|^2
 \lesssim q\log(2K)/n=o(1/q).
$$
因为 $w_e\ge1/4$，例外滞后的总加权二阶矩也不超过 $Cd/q$。贝叶斯风险等于半差加权二阶矩的两倍，取有限先验的上确界得 (A) 的风险上界。

## 五、边界和结论

$G$ 是在 $0\le u_h\le 1/(nm_h)$、$\sum_hu_h\le r^2$ 下最大化 $\sum_h\omega_h u_h$。对每个 $e\in E$ 取 $u_e=1/n$ 即用满预算且目标至少 $d/2$，平凡上界为 $2d$。由 [v7 式 (3)](../../v7/upper.md)，$\mathcal M_S\gtrsim d/\log d$，得 (A)。

在此例中 $P=E^c$ 满足 $\sum_P1/m_h\lesssim\log d+BK^2/d$，所以
$$
 \frac{\log(4d)}n\left(1+\frac{\log(4d)}n\right)\sum_P1/m_h
 \lesssim (\log q)^2/q .
$$
例外滞后的 $\omega_h/a_h$ 都为 $d$ 阶。[v8 单组比较定理](../../v8/comparison.md) 立即给出 $\mathcal M_A/\mathcal M_B\lesssim1$。此例表明，要消掉同差尺比值中的对数，单独将每尺的风险从下方控制为 $G$ 的常数倍不会成功。这里既没有证明风险比需要任何对数，也没有证明 $G/\mathcal M_S$ 可以达到完整的 $\log d$ 阶。

## 六、独立整数核对

[moments.py](moments.py) 在 $q=1,\ldots,6$ 各取五组整数系数，用 $b_j=(2q+1)^j$ 的无短关系测试频率，按两条独立路径逐项核对等式及不等式。一路先把频率多项式卷积 $q$ 次再对系数平方求和，另一路按多重指标公式逐个增加独立相位。30 组整数等式全部一致。尾部为零、尾部有大项、尾部足够分散的分支分别检查了 12、12、6 次。该程序只核对第三节的矩计算，未构建渐近例子的完整尺，也不能代替证明。
