# 变重数频带的核查

2026 年 12 月 17 日，研究草案。依据[稀疏提升稿](sparse-lift.md)的粗网格、尾端和掩码，以及[频带风险稿](review-lift-risk.md)的分析。下文检验改动引起的各项变化，给出带内精确计数和有限枚举。尚未经过独立人类审稿或形式化验证。

**判断。** 所提变化成立。端点要单列，带尾的重数恒为三，不能把中央的 $\Theta(\rho_i)$ 写成逐点覆盖全带。右边界倒数和的额外代价为 $O((M/\rho_i)\log(2M))$。它一致地小于 $U/\rho_i$ 的量级，无须假设 $M\le U/\rho_i$。

## 1. 参数和粗构造

取充分大的整数 $j$，令
$$
 d=j^8,\quad q=\lfloor(\log j)/20\rfloor,\quad K=\lceil q^{5/2}\rceil,\quad
 L=\log(2K),\quad W=\lceil e^{12q}\rceil.
$$
假定 $\rho,M,\rho_i$ 为整数，$1\le\rho\le j/20$，$\rho\le M\le j^3$，$\rho\le\rho_i\le M$，至少 $K/2$ 项满足 $\rho_i=\rho$。令
$$
 U=\lfloor j^5\rho/K\rfloor,\quad H=\lfloor d/(4U)\rfloor-1,\quad
 x=\lfloor H/4\rfloor,\quad e_i=\lfloor2H/3\rfloor+16K^2 b_i .
$$
$b_i$ 仍为 v11 频率引理中的整数。以下量级对全部允许参数一致，
$$
 U/\rho\sim j^5/K,\qquad H\sim j^3K/(4\rho)\gtrsim j^2K,\qquad HU\sim j^8/4,
 \qquad M\log(2M)/U=O(K\log j/j^2)=o(1).
$$
因此 $K^2W=o(H)$，$K^{21}=o(H)$，$\log H=o(K^{13})$。粗构造的禁差、强制首尾各 $K^{20}$ 点、中间固定段、特殊点以及尾块禁用起点均仍然适用。特别保留以下两条条件。

1. 每个禁差 $e_i,e_i+1$ 的粗点代表恰好各一个，左端均为 $x$。延长尾块可能进入目标带的起点已排除。
2. 对所有非禁粗差 $v$，普通粗点对数 $M_v\gtrsim(H-v)/K^2$，普通点不含 $x$ 及全体 $x+e_i,x+e_i+1$。中间强制段提供 $\gtrsim H$ 个普通点。

低尺 $R$ 仍可按原稿构造。因为 $j^2/\sqrt U\lesssim\sqrt{K/j}=o(1)$，初始完全尺的 $O(\sqrt U)$ 点可纳入 $U/(10j^2)$ 的上界。尾部小重数的计数阈值 $O(j^4\log d)$ 也仍为 $o(U)$。于是
$$
 c_0 U/j^2\le |R|\le U/(10j^2),\qquad
 \sum_{w=0}^{U-1}1/m_w(R)\lesssim j^4\log d .
$$

## 2. 精确的带内计数

在粗点 $v$ 处放基点 $4Uv+4a$。普通低位仍用 $a\in R$，粗点零和最后一块沿用原稿的满格与尾端。其余特殊点的低位改为
$$
 x:\ [0,M-1],\qquad
 x+e_i:\ \{0,t_i,2t_i,\ldots\}\cap[0,U-1]\ \cup\ \{U-1\},
 \qquad x+e_i+1:\ \{0\},\qquad t_i=\lfloor M/\rho_i\rfloor.
$$
低位按集合去重，特别是 $U-1$ 若已在等差序列中，只计一次。记全体基点为 $P$，仍用 $V=\{0,1,3\}$ 和 $3-V$ 作掩码，得 $A=P\oplus V$ 和 $B=P\oplus(3-V)$。

固定一条频带 $E_i=[4Ue_i,4U(e_i+1)]\cap\mathbb Z$。记
$$
 D_i=\bigl(\{0,t_i,2t_i,\ldots\}\cap[0,U-1]\bigr)\cup\{U-1,U\},\qquad
 n_b=|D_i\cap[b,b+M-1]|,\quad 0\le b\le U .
$$
新增的 $U$ 代表粗点 $x+e_i+1$ 的低位零。除尾块外，掩码后的低位差绝对值至多 $4U-1$，所以只有粗差 $e_i,e_i+1$ 能到达这一闭带。尾块仍被禁用起点排除。因此基点差 $4Ue_i+4b$ 的表示数正好为 $n_b$，因为右端低位减左端低位等于 $b$。负偏移的基点差加上掩码后至多到达带首前一格。其余四步长基点差也不能越过两端。掩码差零出现三次，$\pm1,\pm2,\pm3$ 各一次，故
$$
 \boxed{
 \begin{aligned}
 m_{4Ue_i+4b}&=3n_b &&(0\le b\le U),\\
 m_{4Ue_i+4b+s}&=n_b+n_{b+1} &&(0\le b<U,\ 1\le s\le3).
 \end{aligned}}                                                     \tag{1}
$$
这同时覆盖左右端点。特别是 $n_U=1$，末点重数三。若 $M=\rho_i=1$，还原原稿的 $2+\mathbf1_{4\mid h}$。

### 中央部分和调和和

因为
$$
 M/(2\rho_i)\le t_i\le M/\rho_i,
$$
任意连续 $M$ 个整数中，步长为 $t_i$ 的完整格点数在 $\lfloor M/t_i\rfloor$ 和 $\lceil M/t_i\rceil$ 之间。对 $0\le b\le U-M$ 有
$$
 \rho_i\le n_b\le 2\rho_i+2.
$$
上界对所有 $b$ 也成立。$\{U-1,U\}$ 补齐末尾后，相邻 $D_i$ 点间距至多 $t_i\le M$，且两端为零和 $U$，故 $n_b\ge1$。从而整个频带完整。充分大的 $j$ 满足 $4M\le U$，因此对 $h_i=4Ue_i+2U$，
$$
 2\rho_i\le m_{h_i+s}\le 12\rho_i,\qquad |s|\le U-1 .               \tag{2}
$$
事实上中央区使用的最大格点下标至多 $\lceil(3U-1)/4\rceil\le U-M$。

接近右端时，$b=U-v$，$1\le v<M$，由 $[b,U-1]$ 内的格点数得到
$$
 n_b\ge\max(1,\lfloor v/t_i\rfloor).
$$
将 $v<t_i$ 的至多 $t_i$ 项单列，其余按 $\lfloor v/t_i\rfloor$ 分组，每组至多 $t_i$ 项。于是
$$
 \sum_{b=0}^U \frac1{n_b}
 \le \frac U{\rho_i}+1+t_i+t_i\sum_{a=1}^{\lfloor M/t_i\rfloor}\frac1a
 \le \frac U{\rho_i}+3t_i(1+\log M).
$$
由 $t_i\le M/\rho_i$，最后一项相对 $U/\rho_i$ 至多为 $3M(1+\log M)/U=o(1)$。这一步解决了 $\rho_i$ 可达 $j^3$ 时的边界问题。直接把最后 $M$ 个点各按一估算将失去该结论。

由 (1)，
$$
 \sum_{h\in E_i}\frac1{m_h}
 =\frac13\sum_{b=0}^U\frac1{n_b}
     +3\sum_{b=0}^{U-1}\frac1{n_b+n_{b+1}}
 \le\frac{10}3\sum_{b=0}^U\frac1{n_b}.
$$
结合 (2)，得到一致的双边式
$$
 \boxed{\displaystyle \sum_{h\in E_i}\frac1{m_h}\asymp U/\rho_i.}      \tag{3}
$$

## 3. 带外、点数和非镜像

**带外。** 原来的倒数和下界计数只调用普通粗点及首尾满格，不调用改动后的特殊点。具体地，对 $h<4UH$ 写 $h=4(Uv+w)+s$，$0\le w<U$，$0\le s\le3$。非禁粗差可用 $M_v m_w(R)$。若 $v=e_i+1$ 且 $w>0$，用粗差 $v+1$ 和低差 $w-U$。若 $v=e_i+1,w=0,s>0$，用粗差 $v+1$、低差 $1-U$ 和掩码差 $s-4$。其余禁差情形都已落在带内。对 $h\ge4UH$ 仍用首块和尾端，倒数和为 $O(\log U)$。该方法也保证全部带外滞后完整。记 $E=\bigcup_i E_i$，
$$
 S_0=\sum_{h\notin E}\frac1{m_h}
 \lesssim K^2j^4(\log d)^2+\log U
 =o\left(\frac U{\rho\log d}\right),                                  \tag{4}
$$
因为相对量至多为 $O(K^3(\log d)^3/j)=o(1)$。这里特意保留分母中的 $\rho$，仅有 $o(U/\log d)$ 不足以直接套用变重数后的噪声尺度。

**点数。** 每个 $x+e_i$ 至多 $U$ 点，$x+e_i+1$ 各一点，$x$ 有 $M$ 点。首块 $U$ 点，尾块少于或等于 $3U$ 点。因 $M\le U$，全部基点最小间距至少四。由直和唯一性，
$$
 |A|=|B|=3|P|
 \le 3\left(\frac{HU}{10j^2}+(K+4)U+M+K\right)
 \le \left(\frac3{40}+\frac3{20}+o(1)\right)j^6<j^6 .                \tag{5}
$$
这里 $KU\le j^5\rho\le j^6/20$。原稿若只写 $O(KU)$，在 $\rho$ 达到 $j/20$ 时不足以核对预算中的常数。中间普通段仍给出 $|A|\gtrsim HU/j^2\gtrsim j^6$。

**同差和镜像。** 两个掩码有相同差数，故两尺同差且端点皆为 $0,d-1$。只有 $A$ 含标记一，故不同。带首 $4Ue_i$ 的所有左端点都在 $4Ux+[0,4M-1]$，右端点都在 $4U(x+e_i)+[0,4M-1]$。两端除以 $d$ 分别趋于 $1/4$ 和 $11/12$。若反射，新的左端点趋于 $1/12$，与任一原尺的左端点位置矛盾。这一论证无须带首唯一代表。v11 的生成多项式根论证只用掩码和端点，仍能保证整个同差类中任意实现的最长连续段至多三点。

## 4. 四段风险和逐坐标预算

设 $u=nr^2\rho/U$。在稀疏提升稿的观测模型下，对整张重数表的每个实现及所有 $n\ge1,0<r\le1,|a|\le1/2$，有
$$
 \boxed{\displaystyle
 \frac{\mathcal M_S}{dr^2}\asymp
     \min\left\{1,\sqrt{L/u}+1/q,K/u\right\},\qquad
 \frac{G}{dr^2}\asymp\min\{1,K/u\}.}                                  \tag{6}
$$

**上界。** 继续使用频带风险稿的 $P_{i,y}$、$R_xN_y$ 和 $J(y)$，频带宽度、相位和 Parseval 中的 $U$ 不变。只有噪声方差和检验的相对熵需要重新计算。对每个固定角度，$P_{i,\tilde t-t}$ 的实部、虚部按 (3) 各有
$$
 v_c=\sum_h c_h^2/m_h\lesssim U/\rho_i\le U/\rho
$$
其中绝对常数保留在 $\lesssim$ 中。$R_xN_{\tilde t-t}$ 的实部、虚部各有 $v_c\le9 S_0$。当 $u\ge L$ 时，$n\ge UL/\rho\gg q$，由原稿线性形式的并集积分及 (4)，
$$
 \mathbb EJ(\tilde t-t)\lesssim(S_0+UL/\rho+q S_0)/n
 \lesssim UL/(n\rho).
$$
因此最小化 $J$ 的可测估计量风险至多 $Cd(r\sqrt{UL/(n\rho)}+r^2/q)$。中心和逐滞后乘积均值分别给出 $dr^2$ 及 $O(dKU/(n\rho))$，合并即上界。使用后验半差的写法也一样，带外噪声上确界平方期望为 $O(S_0\log d/n)=o(U/(n\rho))$。

**稀疏下界。** 令 $I=\{i:\rho_i=\rho\}$，$K_0=|I|\ge K/2$。只用这些带的中央部分。$u\le q^2L$ 时取 $k=\lceil\sqrt{u/L}\rceil$，仍有 $\log\lfloor K_0/k\rfloor\gtrsim L$。用频带风险稿第 4、5 节的 $J_0=\lfloor(U-1)/2\rfloor$ 行窗口编码和幅度 $\lambda=cr/k$。因为几何频率没变，完整模板平方距离下界仍是 $d\lambda^2\|\gamma-\gamma'\|_F^2/(16U)$，窗口行数仍为 $\asymp U$。删掉单格时，由 (2)，观测协方差平方距离至多 $48\rho\lambda^2/U$。条件互信息于是至多 $C n\rho\lambda^2/U=Cc^2u/k^2\le C c^2L$。Fano 检验和全局最近模板解码得 $c'd r^2/k$。这里不能把窗口行数也换成 $U/\rho$。

**密集下界。** 可直接在 $N_0=K_0(2U-1)$ 个低重数中央滞后放独立公平符号乘
$$
 \lambda=c\min\{r/\sqrt{N_0q},1/\sqrt{n\rho}\}
$$
并叠加在 $T_0+rI/2$。循环嵌入的坏符号比例至多 $4d\exp[-q/(128c^2)]\le1/16$，因为 $\log d\asymp q$。坏符号改为基点。每个方向至少 $7/8$ 的边两端均好，观测协方差平方距离至多 $96\rho\lambda^2$，故相对熵至多 $C n\rho\lambda^2\le Cc^2$。Pinsker 不等式和二点检验给出下界 $c' d N_0\lambda^2\asymp d\min(r^2/q,KU/(n\rho))$。两种下界合并即 (6) 的第一式。

**预算。** 上界用 $G\le2d\min(r^2,\sum_h 1/(nm_h))$ 及 (3)、(4)。下界在上述 $N_0$ 个坐标上各取 $\min(r^2/N_0,1/(12n\rho))$，由 (2) 及权重 $\omega_h\ge d/2$ 即得。特别在 $n=j^5,r=1$ 时 $u=K(1+o(1))$，因此
$$
 \mathcal M_S\asymp d/q,\qquad G\asymp d.
$$
由于取整，$u$ 可以从上方接近 $K$。此处没有要求 $u\le K$，也没有要求每个坐标都能分到正好 $1/N_0$。

**还可保留的推论。** 频带风险稿第 8 节的新次数下界仍适用。只在 $K_0$ 列生成先验，逐行激活概率中的 $K$ 换成 $K_0$，左逆的奇异值和逐行截断不变。白化后单格方向特征值的平方和由 $12/(b_0^2U)$ 放宽至 $48\rho/(b_0^2U)$。因此 Taylor 系数中的有效尺度变为 $n\rho(r/s)^2/U=u/s^2$。$K_0\asymp K$ 使其他估计只改变常数。故在 $s_0(A_0)\le s\le q,\ s^2L\le u\le2K$，达到 $A_0 dr^2/s$ 风险的原始样本多项式次数仍至少为 $c_{A_0}sL/\log(e+u/(s^2L))$。这条推论依赖频带风险稿第 8 节的解析论证，未另作形式化验证。

**允许的进一步放宽。** 以上下界只需至少固定正比例的 $\rho_i\le C\rho$，不必严格等于 $\rho$。更一般地，若 $\sum_i1/\rho_i\ge cK/\rho$，则至少 $cK/2$ 个 $\rho_i\le2\rho/c$。否则总和小于 $cK/\rho$，矛盾。于是 (6) 仍成立，常数可以依赖 $c$。

## 5. 有限核验

[独立 Python 脚本](review-variable.py) 只用标准库，直接运行即可。测试将几何尺寸缩小，以便精确核算全部距离。下表中的 $U,M,\rho_i$ 是测试输入，不受渐近参数公式约束。

- 对 $3\le U\le36$、$1\le\rho_i\le M\le U$ 的 8,432 组参数，在两种掩码下直接枚举所有贡献的有向点对，与式 (1) 对照。共检查 927,928 个带内滞后位置，均通过。
- 对下表的三组大边界参数，用区间增量法计算全部 $n_b$，核查中央界、端点和倒数和。三组中 $M$ 均大于 $U/\rho_i$，最后一个重数均为三。

| $U$ | $M$ | $\rho_i$ | $t_i$ | $M\rho_i/U$ | $(\rho_i/U)\sum_{h\in E_i}1/m_h$ | 中央最小值、最大值 |
|---:|---:|---:|---:|---:|---:|---:|
| 200000 | 2000 | 2000 | 1 | 20.00000 | 1.955737 | 4000、6000 |
| 160001 | 1599 | 795 | 2 | 7.94498 | 1.923431 | 1599、2400 |
| 120000 | 1301 | 651 | 1 | 7.05793 | 0.979501 | 2602、3903 |

- 对 $H=2304$、$K=2$、$e_1=1600$、$e_2=1664$，取一个满足粗禁差条件、覆盖其余粗差的贪心可行集合，粗点数为 1,419。用八组不同 $U,M,\rho_1,\rho_2$ 和尾端余量构成八对完整尺。按 $2^{16}$ 进制的大整数乘法精确计算有向自相关，每把尺少于 $2^{16}$ 点，所以没有进位混叠。逐对核查全部 968,428 个滞后，完整、同差、非镜像和带内精确重数均通过。

小规模枚举检查整数拼接和计数。渐近点数上界、选频条件和四段风险来自证明，不能由这些测试替代。
