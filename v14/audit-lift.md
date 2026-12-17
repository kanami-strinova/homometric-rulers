# v13 整数构造、四段风险与次数下界复核

2026 年 12 月 17 日。以下为独立数学复核及补充推导，尚未经人类同行审阅、专门查新或形式化验证。复核对象是本地公开稿 v13 的 [主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/sparse-lift.md)、[变重数稿](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/review-variable.md)、[风险稿](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/review-lift-risk.md)，SHA-256 前缀依次为 0E2E689EF69BC56E、641A9C3474F9FBC0、C248B92357A15DB9。另检查了 [v11 的选频引理](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v11/all-coefficients.md) 以及 [v13 次数稿](https://github.com/kanami-strinova/homometric-rulers/blob/v13/v13/review-degree.md) 中可供移用的标量构造。

**结论。** 在给出的充分大参数范围内，整数拼接、变重数四段式和风险稿第 8 节的次数必要条件均可保留。没有找到推翻这三项的反例。第 1 至 4 节复核原稿。第 5 节把次数下界改写成对任意样本量及次数都适用的显式风险界。第 6 节给出带外干扰受限时的配套上界。全模型下的匹配充分次数仍未解决。

这族表上，逐距离估计在检验点多付一个对数，同一张表的所有实现却有同阶最优风险。对所有合格的表取最坏有序风险比依然是另一个问题。

## 1. 拼接及重数

沿用变重数稿的 $d=j^8$、$q=\lfloor(\log j)/20\rfloor$、$K=\lceil q^{5/2}\rceil$、$L=\log(2K)$、$U=\lfloor j^5\rho/K\rfloor$，其中 $1\le\rho\le j/20$，$\rho\le\rho_i\le M\le j^3$，至少 $K/2$ 个 $\rho_i=\rho$。常重数稿对应 $M=\rho=\rho_i=1$。下文把粗长度记为 $H_c$，解调步长记为 $H_f$，避免两个 $H$ 混淆。

### 1.1 粗点和点数

* $H_c=\lfloor d/(4U)\rfloor-1\gtrsim j^2 K$。$K^2e^{12q}+K^{21}=o(H_c)$ 对整个参数范围一致。特殊点只在 $1/4,11/12$ 附近，指定禁边外没有别的强制点对能产生禁差。首尾强制段、特殊点的非强制禁邻居只可能落在 $1/4,1/3,2/3,11/12$ 附近。尾块禁用点在 $1/3$ 附近。故距两端不足 $H_c/20$ 的候选端点均可用。中间段 $[0.45H_c,0.55H_c]$ 没有禁邻居，可以最后加入。
* 对非禁差 $v$ 设 $s=H_c-v$。$s\le K^{20}$ 时首尾已覆盖。其余情形至少有 $c s$ 个候选对，单对成功率 $\gtrsim K^{-2}$。决定计数的标志至多 $2s(4K+1)$ 个，翻转一个至多改变 $2(4K+1)$ 对。有界差分下尾指数为 $\gtrsim s/K^7$。并集代价至多 $H_c\exp(-cK^{13})=o(1)$。自配对只提高成功率。
* 低位正差图沿每个模类是路径，可取至少一半的互不交边。强制完全尺加概率 $1/(40j^2)$ 的独立抽点给 $\sum_w1/m_w(R)\lesssim j^4\log d$。初始 $O(\sqrt U)$ 点与阈值 $O(j^4\log d)$ 分别是 $o(U/j^2)$ 和 $o(U)$。以 $|R|\le U/(10j^2)$ 计，整尺点数不超过
  $3[H_c U/(10j^2)+(K+4)U+M+K]\le(3/40+3/20+o(1))j^6$。
  主稿若移用至变重数情形，必须保留这个常数核算。中间段则给出 $\gtrsim j^6$。

### 1.2 闭带两端、进位和带外

两非尾纤维在加掩码后偏移差至多 $4U-1$，故进入 $[4Ue_i,4U(e_i+1)]$ 只能用禁差 $e_i,e_i+1$。末段起点 $D=4U(H_c-1)$，$8U\le d-D<12U$。若右端在末段，偏移差落在 $[-(4U-1),12U-1]$，故可能贡献的粗差只有 $e_i-2,\ldots,e_i+1$，已被禁用区间 $[e_i-3,e_i+2]$ 覆盖。两点均在末段时距离太小。禁用条件不能省略。

对指定两条边，把第二条边的零点换算成前一条边的低位 $U$。设
$$
t_i=\lfloor M/\rho_i\rfloor,\quad
D_i=(t_i\mathbb Z\cap[0,U-1])\cup\{U-1,U\},\qquad
n_b=|D_i\cap[b,b+M-1]|.
$$
这按集合去重。基点差的格距是四，掩码非零差恰为 $\pm1,\pm2,\pm3$ 各一次，零差三次。故带内偏移 $4b$ 重数恰为 $3n_b$，偏移 $4b+s$、$s=1,2,3$ 时为 $n_b+n_{b+1}$。最后一点 $n_U=1$，重数恒为三。整带逐点的 $\Theta(\rho_i)$ 下界在 $\rho_i\to\infty$ 时不成立。

在 $0\le b\le U-M$，有 $\rho_i\le n_b\le 2\rho_i+2$。中央 $2U-1$ 个位置涉及的最大下标 $\lceil(3U-1)/4\rceil\le U-M$，故中央重数介于 $2\rho_i$ 与 $12\rho_i$。右端 $b=U-v$ 有 $n_b\ge\max(1,\lfloor v/t_i\rfloor)$。按 $\lfloor v/t_i\rfloor$ 分组，边界倒数和 $\lesssim (M/\rho_i)\log(2M)=o(U/\rho_i)$。由中央下界和上界配合可得
$$
\sum_{h\in E_i}1/m_h\asymp U/\rho_i.
$$

带外 $h<4UH_c$ 写成 $4(Uv+w)+s$。普通粗差用 $M_v m_w(R)$。若 $v=e_i+1$，$w>0$ 时换成 $v+1,w-U$，$w=0,s>0$ 时换成 $v+1,1-U,s-4$。每种粗细差组合只被重复常数次。尾部去掉末点后令最后一格为 $b$，$4\le d-4-b\le7$。首块与尾块给 $4UH_c\le h\le b+3$ 至少 $\min(U,1+(b-4\lfloor h/4\rfloor)/4)$ 个代表。最后一点补 $[d-7,d-1]$，恰好允许最后间距为七。尾部倒数和 $O(\log U)$，总带外和
$$
S_0\lesssim K^2j^4(\log d)^2+\log U=o(U/(\rho\log d)).
$$

掩码给两把同差尺，带首的全部左端点除以 $d$ 后趋于 $1/4$，反射后趋于 $1/12$，无须带首唯一表示。任意实现的生成多项式或其反射在 $-\beta$ 为零，其中 $\beta+\beta^3=1$。缺少一次项或三次项都无法抵消常数，因为 $\beta^5/(1-\beta^2)<\beta^3$。逐次剥除最小幂乘 $1+z+z^3$ 后仍为零一多项式。平移量差一、二、三都会使副本相交，故间距至少四。最长连续段至多三，所有实现的中心观测谱下界同为 $b_*=1-1/\sqrt2$。

## 2. 另外做的有限核算

独立选取 $H_c=113,x=28,(e_1,e_2)=(75,80)$，粗集为
$$
[0,7]\cup[10,12]\cup[15,21]\cup\{28\}\cup[41,74]\cup\{89\}\cup[103,112]
$$
中的整数，共 64 点。直接核查每个禁差的左端恰为 28，普通粗点覆盖其余所有差，且尾块禁点为空交。取 $U=3,4,5,7,8,9,11,12,13,16$，每个取 $M=\max(1,\lfloor U/4\rfloor),U-1,U$，重数参数 $(1,M)$。低尺取 $g=\lceil\sqrt U\rceil$、$[0,g-1]$、不超过 $U-1$ 的非负 $g$ 倍数与 $U-1$ 的并。再穷举 $d=4U(H_c+1)+a$ 中 $0\le a<4U$ 的所有余量。

以位集合 $X_S=\sum_{a\in S}2^a$ 逐滞后数 $X_S$ 与其右移 $h$ 位交集中的置位数。共 1,056 对、5,132,736 个滞后位置，其中带内 91,776 个。两尺完整、重数一致、互异且非镜像，带内逐点公式、带外换位及尾块计数下界均通过。包括 528 对末段间距六或七的额外压力测试。$d=j^8$ 时实际只会出现四或五。该小例只为检验整数拼接，不验证渐近选频、统计风险或次数下界。

## 3. 变重数四段式

选频引理中，前缀并集失败概率由 $q^{14i}2^i e^{-7q(\lfloor 4i\log q/q\rfloor+1)}$ 求和控制。失败系数总绝对值相对 $A_q$ 至多 $O((\log q)/q)(1+\sqrt{K/q})=o(1)$。删除过重行时每步质量损失 $\le e^{-7q/8}$，加权分数损失 $\le Ke^{-7q/8}$。权重和次序事后依赖向量并无量词问题，预先的并集已经覆盖网格上的所有前缀。二倍频在偶数模数下至多二对一，检验失败概率常数仍够用。

上界直接沿风险稿的可测估计量重推。$H_f=64UK^2>12U$，离散解调中 $|s+t|<12U$ 和 $H_f\mid(s+t)$ 强制 $t=-s$，包括端点 $s=4U$。正频筛选后 $1-h/d\ge1/4$。对实、虚部分别用选频引理，再积分，即得风险稿式 (6)。对每个角度，带内噪声线性形式的方差尺度至多 $C U/\rho$，解调余项至多 $9S_0$。$u=nr^2\rho/U\ge L$ 推出 $n\ge UL/\rho\gg q$，足以吸收次指数尾的第二项。由最小化 $\sqrt J$ 的三角不等式与 $J$ 的凸性，
$$
\mathbb E J(\widehat t-t)\le4\mathbb E J(\tilde t-t)\lesssim UL/(n\rho).
$$
因而归一化风险上界为 $C(\sqrt{L/u}+1/q)$。中心和样本乘积均值另给 $1, CK/u$。直接估计量不依赖有限先验过渡。

下界只用 $K_0\ge K/2$ 条 $\rho_i=\rho$ 的中央部分。窗口总和至多 $1/2$，连续 $U$ 个剩余类的余弦列 Gram 矩阵为 $(U/2)I$，故完整矩阵平方距离至少 $d\lambda^2\|\Delta\gamma\|_F^2/(16U)$。删单格观测平方距离至多 $2\cdot12\rho(2U-1)\lambda^2/U^2\le48\rho\lambda^2/U$。其余标签固定后可共用删格参考，逐标签信息至多 $C c^2u/k^2$，$k=\lceil\sqrt{u/L}\rceil\le q$。以最近整体模板解码后再求标签错误之和，避免了窗口之间的独立性假设。

密集段直接在中央 $N_0=(2U-1)K_0$ 个滞后放符号。循环嵌入坏点比例 $\le4d e^{-q/(128c^2)}$，因 $\log d=160q+O(1)$，固定足够小的 $c$ 即可。好边上的观测平方距离至多 $96\rho\lambda^2$。于是稀疏及密集下界分别为 $c\min(1,\sqrt{L/u})$（$u\le q^2L$）和 $c\min(1/q,K/u)$（所有 $u$）。逐距离预算在中央坐标平均放置 $\min(r^2/N_0,1/(12n\rho))$ 即可。合并得
$$
\frac{\mathcal M_S}{dr^2}\asymp\min\{1,\sqrt{L/u}+1/q,K/u\},\qquad
\frac G{dr^2}\asymp\min\{1,K/u\}.
$$
三个分界尺度为 $L,q^2L,Kq$。在 $n=j^5,r=1$，$u=K(1+o(1))$ 有时略大于 $K$，上述预算论证仍有效。

## 4. 第 8 节的逐步核查

以下 $A\ge1$ 为固定风险倍数，$D$ 为原始数据多项式总次数。把 $K_0$ 条低重数频带的窗口映射记为 $\mathcal T$，$\ell$ 从 1 至 $J_0=\lfloor(U-1)/2\rfloor$。只讨论逐行一范数至多 $r/8$ 的扰动，基点 $T_*=T_0+rI/2$。

1. **左逆和共同分布。** $\sigma_{\min}(\mathcal T)^2\ge d/(16U)$，左逆将 $R\le Adr^2/s$ 送至系数表总风险 $\le16AUr^2/s$。若 $m=\max(1,\lfloor D/2\rfloor)$，均值沿每条窗口直线由高斯配对给出次数 $\le m$ 的多项式。此处必须能沿整条窗口方向变化。
2. **逐行置零。** 取 $\tau=r/s,H_0=s/16,a_1=10^6A,p=s/(256a_1K_0)$。其余格原始绝对值之和小于等于 $r/16$ 的事件 $B_i$ 与本格独立。$B_i$ 上替换任一 $\tau z$、$|z|\le H_0$ 都不会改变行的截断决定。由 $J_0\ge U/4$，$M_0\ge3K_0U/16$。先在同一张截断表上求和，再平均，式 (18) 第一常数为 $16\cdot256\cdot16/3<22000$，第二常数可取 $120$。点质量给 $|F(a_1)-a_1|\le\sqrt{44000Aa_1}<a_1/2$。连续部分给 $\int_{-H_0}^{H_0}|F(z)|^2(1+z^2)^{-2}\,dz\le C_A$。交换取系数与平均可直接在固定 $m+1$ 个不同点上先取平均再插值。
3. **似然比。** 白化单格方向特征值满足 $\sum_b\lambda_b^2\le48\rho/(b_*^2U)$。单个标准正态方向应用 $(1+x)(1+y)(1-x/(1+x)-y/(1+y))=1-xy$。对所有独立方向和样本相乘后，在零附近得到原文的乘积。取对数用 $\sum\lambda_b^{2j}\le(\sum\lambda_b^2)^j$ 再指数化，逐系数上界保持。白化后固定阶导数由多项式乘 $\exp(\epsilon\|X\|^2)$ 控制，$\epsilon<1/4$ 时可取二阶矩。由柯西不等式，
$$
|[z^j]F|\le\sqrt{\frac{120As}{K_0}}
\binom{n+j-1}{j}^{1/2}
\left(\frac{\sqrt{48\rho}\,\tau}{b_*\sqrt U}\right)^j. \tag{A}
$$
这里取的是 Taylor 系数，已经包含 $1/j!$。没有把窗口方向误认成低秩。

4. **低阶小量。** 写 $v=u/s^2\ge L$、$D_0=\log(e+v/L)$、$J=\lfloor\delta L/D_0\rfloor$。因 $U/\rho\gg1$ 和 $r\le1$，有 $J\le n$。在 $1\le j\le J$，(A) 乘 $a_1^j$ 后至多为 $C_A\sqrt{s/K}(C_Av/j)^{j/2}$。$x\log(C_Av/x)$ 在 $x\le L$ 递增，且 $\log(C_AvD_0/(\delta L))\le(\log(C_A/\delta)+2)D_0$。$\sqrt{s/K}=O(e^{-3L/10})$，选定足够小的 $\delta(A)>0$，式 (21) 的 $o(1)$ 一致成立。
5. **解析窗。** 对奇数 $M'$，用风险稿的 $B_{M'}$ 和 $G=B_{M'}F$，令 $N=m+2M'$。$\sin(M'\arcsin x)/(M'x)$ 是偶多项式。在实轴换元 $z=H_0\sin x$ 后，剩余权重为 $(1-(z/H_0)^2)^{3/2}$ 乘正弦比四次幂。后者至多 $4\max(1,(H_0/M')^4)/(1+z^2)^2$。故 $G(H_0\sin x)$ 的归一化平方积分至多 $C_A\max(1,(H_0/M')^4)/H_0$。复圆盘 $|z|\le R_0\le H_0/2$ 上 $|\arcsin(z/H_0)|\le2R_0/H_0$，三角系数用 Parseval 和柯西即可得到式 (22)。
6. **两种窗宽都需要。** $M'$ 为不小于 $H_0/(4a_1)$ 的最小奇数时，$B_{M'}(a_1)\ge1/2$，在 $|z|\le2a_1$ 上模绝对有界。故 $a_1/4\le o(1)+C_A 2^{-J}\sqrt{1+m/s}\exp(C_A m/s)$，$J$ 大时推出 $m\gtrsim_A sJ$。当 $J$ 小，若 $m\le H_0/(16a_1)$，用不小于 $m$ 的最小奇数 $M'\le2m$，半径 $R_0=H_0/(4M')\ge2a_1$。二次以上贡献至多 $C_A\sqrt{M'/H_0}$。$F(0)=o(1)$ 且 $|F'(0)|=O_A(1/\sqrt s)$ 在 $u\le2K$ 成立，故必须有 $m\gtrsim_A s$。另一情形已直接满足此界。放大 $s_0(A)$ 可排除 $m=1$，故确能从 $m$ 转回 $D$。

以上确认第 8 节的次数必要条件。原文“取 $s=q$，平台左端 $u\asymp q^2L$”若也包括 $u<q^2L$ 的常数倍区间，原假设下宜改成 $s=\min(q,\sqrt{u/L})$。下一节的增样本论证也可消除这一措辞问题。

## 5. 补充推导一，任意样本量和次数的显式风险下界

令 $R_D$ 为所有原始样本总次数不超过 $D$ 的矩阵多项式估计量的最坏风险的下确界。对上述 v13 构造及其变重数版，置
$$
b=1+D,\qquad \Phi(D,u)=\frac{L}{b\log(e+uL/b^2)}.
$$
则对所有 $D\ge0,n\ge1$，
$$
\boxed{\displaystyle
\frac{R_D}{dr^2}\gtrsim
\min\{1,\ K/u,\ \sqrt{L/u}+1/q+\Phi(D,u)\}.} \tag{B}
$$
常数与 $D,n,j,r,a$ 和允许的重数参数无关。

### 5.1 延长次数定理的样本范围

由 (A) 的一次项，
$$
|F'(0)|^2\le\frac{5760 A u}{b_*^2K_0s}\le\frac{11520 A u}{b_*^2Ks}.
$$
因此只要 $u\le c_A Ks$，其中 $c_A=b_*^2/(2^8\cdot11520 A)$，仍有 $|F'(0)|\le1/16$。常数项在 $s\le q$ 下一致趋零。小 $J$ 论证中一次项对 $G(a_1)$ 的贡献至多 $a_1/16$，仍留有固定余量。大 $J$ 论证没有使用 $u\le2K$。所以对于 $s_0(A)\le s\le q$，风险若不超过 $Adr^2/s$，则
$$
D\ge c'_A\frac{sL}{\log(e+u/(s^2L))}\qquad (0<u\le c_A Ks). \tag{C}
$$
这里还撤去了旧下限。事实上若 $u<s^2L$，增补到 $n'=\lceil s^2L U/(\rho r^2)\rceil$ 个样本，让估计量忽略新增样本。这不改变次数和风险。新参数 $u'\in[s^2L,s^2L+1]$，因 $s\le q$ 和 $qL/K\to0$，有 $u'\le c_A Ks$。此时两个对数分母均在绝对常数之间。充分增大 $s_0(A)$ 也可使新范围包含 $u\le2K$。

右端量级不能无限延长。逐项乘积均值已经是二次多项式，最坏风险 $\lesssim dr^2 K/u$。当 $u\ge C Ks/A$ 时它就达到指定目标。

### 5.2 消去中间参数

在 (C) 中取 $A=1$，记对应常数为 $c,c'$。令
$$
s=\max\{s_0(1),u/(cK),C/\Phi(D,u)\}
$$
且 $C>\max(1,1/c')$。若 $s\le q$，有 $s\ge b/L$，因而
$$
\log(e+u/(s^2L))\le\log(e+uL/b^2).
$$
如有风险 $\le dr^2/s$ 的规则，则 (C) 给 $D\ge c'Cb>D$，矛盾。故 $R_D/(dr^2)\gtrsim\min(1,K/u,\Phi)$。若 $s>q$，充分大的 $q$ 下有 $\min(1,K/u,\Phi)\lesssim1/q$，同一结论由密集下界 $\gtrsim\min(1/q,K/u)$ 直接给出。最后与四段极小极大风险下界取大即得 (B)。

例如在 $u=q^2L,D\asymp q$，(B) 给归一化风险至少为 $cL/(q\log L)$。这里 $L\asymp\log q$，较最优风险的倍率至少为 $cL/\log L$。若要求最优风险的固定倍数，(C) 仍给 $D\gtrsim qL$。

## 6. 补充推导二，带外干扰受限时的匹配上界

沿用风险稿的算子 $R_x$、余项 $N_y$、网格 $x_k=2\pi k/W$ 和 $R_y(\theta)=\max_k|R_{x_k}N_y(\theta)|$。令 $t^{(0)}$ 是 $T_0$ 第一列，$y=t-t^{(0)}$。额外限定真值满足
$$
\sup_\theta R_y(\theta)\le C_0r \tag{D}
$$
其中 $0\le C_0<\infty$ 固定。记这个受限模型的多项式风险为 $R_D^{(C_0)}$。则对所有 $D\ge2$，
$$
\boxed{\displaystyle
\frac{R_D^{(C_0)}}{dr^2}\asymp_{C_0}
\min\{1,\ K/u,\ \sqrt{L/u}+1/q+\Phi(D,u)\}.} \tag{E}
$$
下界常数无须依赖 $C_0$。以上所有下界模板只扰动例外带及主对角，$N_y=0$，所以仍可用。若 $D=0,1$，中心给风险上界 $dr^2$，$T_0$ 和 $T_0+rI$ 在任何仿射数据估计下有相同的估计均值，由 Jensen 得下界 $dr^2/4$。

### 6.1 固定角度的系数

对每个 $\theta$，记 $z_j=e^{iH_f b_j\theta}P_{j,y}(\theta)$。由解调和选频引理，
$$
A_q(\Re z)+A_q(\Im z)\lesssim 9r+R_y(\theta)\lesssim_{C_0}r .
$$
取固定 $B\ge1$ 足够大，使 $P_{j,y}$ 的实、虚部各除以 $B$ 后均有模 $\le r$。把这 $2K$ 个数记为 $x_i$。对 $1\le s\le q$，
$$
\sum_i\min(x_i^2,r^2/s^2)\lesssim_{C_0} r^2/s. \tag{F}
$$
确实，先对 $\Re z,\Im z$ 各自前 $q$ 项用 $\min(t^2,r^2/s^2)\le (r/s)|t|$，其余项平方和 $\lesssim_{C_0}r^2/q$。旋回每个复数时，两实分量截断平方和至多为旋转前的两倍。

用 $\tilde t-t^{(0)}$ 代入相同线性形式得到 $Y_i=x_i+\zeta_i$。由带内倒数和与风险稿第 3 节的高斯二次型矩母函数，积分两段尾概率得
$$
\|\zeta_i\|_k\le C\sqrt{U/\rho}\bigl(\sqrt{k/n}+k/n\bigr)
\le C' r\sqrt{k/u},\qquad 1\le k\le n. \tag{G}
$$
估计对角度一致，不要求 $i$ 间独立。

### 6.2 标量多项式及尾部

下面把次数稿第 3 节的标量构造用于每个 $Y_i$。先给定 $s_1\le s\le q$，$s^2L\le u\le Ks$。写 $v=u/s^2$、$D_0=\log(e+v/L)$，有 $1\le D_0\le L$。取不小于 $4L/D_0$ 的最小奇数 $p$ 和不小于 $\alpha s$ 的最小奇数 $m_1$。先取固定 $\alpha>0$ 足够小，再取 $s_1$ 足够大，保证 $p\le6L/D_0,m_1\le2\alpha s$。用
$$
W_m(x)=\left(\frac{\sin(m\arcsin x)}{mx}\right)^2,\quad
\Psi_p(w)=\sum_{a=(p+1)/2}^{p}\binom pa w^a(1-w)^{p-a},\quad
P(Y)=Y\Psi_p(1-W_{m_1}(Y/(2r))).
$$
$W_m$ 按奇数 $m$ 的多项式延拓定义。$Y$ 是数据二次式，故原始数据次数至多 $2+4(m_1-1)p\le C s L/D_0$。

在 $|Y|\le2r$ 上，$0\le W_m(x)\le\min(1,(m|x|)^{-2})$，且 $1-W_m(x)\lesssim m^2x^2$。配合 $\Psi_p(w)\le2^p w^{(p+1)/2}$ 和 $\Psi_p(1-w)=1-\Psi_p(w)$ 得
$$
|P(Y)|\le |Y|\min\{1,(Cm_1|Y|/r)^{p+1}\},\qquad
|P(Y)-Y|\le C r/m_1 .
$$
后一式先在 $|Y|\le8r/m_1$ 使用 $|P(Y)-Y|\le|Y|$，其余处用 $4 W_{m_1}(Y/(2r))\le16r^2/(m_1^2Y^2)$。所以在该事件上，期望平方误差同时满足两个界。由第二式和 (G) 得 $\lesssim r^2/s^2$。用第一式并按 $|\zeta|\le |x|$ 或 $|\zeta|>|x|$ 分开，在后一事件上用 $|Y|\le2|\zeta|$ 和 (G) 的 $2p+4$ 阶，得另一界
$$
C x^2+C r^2(p/u)(C m_1^2p/u)^{p+1}.
$$
在 $|Y|>2r$ 上必有 $|\zeta|>r$，$|Y|\le2|\zeta|$。利用 $W_m(x)=T_m(x)^2/(mx)^2$（此处 $T_m$ 为 Chebyshev 多项式），$|T_m(x)|\le(2|x|)^m$ 对 $|x|>1$ 成立。由 $|\Psi_p(w)|\le(|w|+|1-w|)^p$ 得
$$
|P(Y)-x|^2\le C|\zeta|^2(C|\zeta|/r)^{4m_1p}.
$$
代入 (G) 的 $4m_1p+2$ 阶，期望至多 $Cr^2(Cm_1p/u)^{2m_1p+1}$。

上述矩阶均不超过 $n$，因为 $n\ge u\ge s^2L$，$m_1p\le12\alpha sL$。所有括号中的常数取共同上界后，选定 $\alpha$ 可使
$$
C m_1^2p/u\le \frac{C'\alpha^2}{(v/L)D_0}\le e^{-D_0}.
$$
故两项余量都至多 $Cr^2 e^{-4L}$。合并得
$$
\mathbb E|P(Y_i)-x_i|^2\lesssim \min(x_i^2,r^2/s^2)+r^2e^{-4L}.
$$

### 6.3 反变换和次数选择

在每个角度把估计出的实、虚部乘回 $B$，得到 $\widehat P_j(\theta)$。由 (F) 及 $K e^{-4L}\lesssim1/s$，总期望平方误差为 $O_{C_0}(r^2/s)$。对每带提取 $0,\ldots,4U$ 的 Fourier 系数，取实部后除以 $1-h/d\ge1/4$。积分只是对有限个数据多项式的系数作确定性线性变换，不增加次数。Bessel 不等式和圆周积分给带内总风险 $O_{C_0}(dr^2/s)$。其余坐标用样本乘积均值，风险 $\lesssim d S_0/n\lesssim dr^2/s$。

最后令 $T=\min(q,\sqrt{u/L},1/\Phi)$、$s=\eta T$，其中 $\eta>0$ 为足够小的固定常数。若 $s<s_1$，中心已给 $O(dr^2/T)$。若 $u>Ks$，二次乘积均值也给此界。其余情形使用上面的构造。记 $D_1=\log(e+uL/b^2)$，则 $s\le\eta bD_1/L$，因此
$$
D_0\ge\log(e+(uL/b^2)/D_1^2)\ge c D_1 .
$$
末步由 $D_1\ge1$ 及 $\log(e+x/\log^2(e+x))/\log(e+x)\to1$ 得到。故所需次数至多 $C\eta b/c\le D$，选定 $\eta$ 即可。再与中心和二次估计量的上界取小，得到 (E)。

### 6.4 为什么还需要额外假设

即使频率已固定，也有原模型内的参数违反 (D)。令 $h_j=p_j+2U$、$c_j=1-h_j/d$。可选符号 $\epsilon_j$ 使
$$
f(x)=\sum_j\epsilon_j c_j\cos(h_jx),\qquad \|f\|_1\gtrsim\sqrt K .
$$
事实上随机公平符号下，固定角度的一阶绝对矩由二阶矩及四阶矩 $\le3$ 倍二阶矩平方给出下界 $c(\sum_j c_j^2\cos^2(h_jx))^{1/2}$。根内和不超过 $K$，积分至少 $K/32$，故存在上述选择。

取 $g=\operatorname{sgn}f$，$v_h=\int g(x)\cos(hx)\,dx/(2\pi)$。Toeplitz 二次型的积分表示给 $\|T(v)\|_{\rm op}\le1$。于是 $T_0+rI/2+(r/4)T(v)$ 可行。令 $y$ 为它与中心的系数差，按每带中央系数取绝对值得
$$
\int\sum_j|P_{j,y}(\theta)|\,\frac{d\theta}{2\pi}
\ge\frac r4\sum_j c_j|v_{h_j}|\ge\frac r4\|f\|_1\gtrsim r\sqrt K .
$$
取达到该均值的角度。由 $A_q(w)\ge\sqrt{q/K}\|w\|_1$ 和解调不等式，
$$
r\sqrt q\lesssim A_q(\Re z)+A_q(\Im z)\lesssim9r+R_y(\theta).
$$
故 $\sup_\theta R_y(\theta)\gtrsim r\sqrt q$ 对充分大的 $q$ 成立。这一例子排除了把 (D) 视作自动成立的做法。它并未证明原模型不可能有其他能匹配 (B) 的低次估计量。
