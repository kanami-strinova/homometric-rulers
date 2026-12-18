# 整尺正向比较的独立复核

**结论。** 所提路线成立。对每个固定 $K$，只要 $d\le K n^{5/2}$、$n$ 足够大，所有完整尺都能用其协方差样本估计固定大噪声下的平移规则。这里不需要另设点数上限。更一般地，[合并稿](global.md) 第一行的半径依赖也成立，只需 $dr\le K n^{5/2}$ 和 $d\log^2(4d)\le c_* n^3$，其中 $c_*$ 足够小，且 $n$ 充分大。需要写清两个细节。高块预估要纳入全部满足 $m_h(H)>n/r^2$ 的距离，包括属于 $J$ 的距离。低块只压缩辅助设计的输出行，用于似然核的真实样本必须仍是全尺样本。

下文给出独立推导。另见 [用移动中心降低正向门槛](global-A-iterated.md)，在那里将高块预估后的转移替换成有限次辅助设计，正向的适用范围可进一步扩展至 $d\le K n^{3-\varepsilon}$，包括 $d=j^8,n=j^3$。扩展是单独的推导，前述 $5/2$ 次方结论不依赖它。

## 1. 精确目标和分割

沿用 [v14 合并稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md)。以 $S$ 表示当前尺，$C_0=(T_0)_{SS}$，$\Sigma=C_0+D(x)$，$\|\Sigma\|\le3$，$\|D(x)\|\le r\le1$。以下允许原模型的全部 $a,r$。对任意有界 Borel 规则 $f$、输出目标 $v$ 和足够大的固定 $\sigma$，可用 $n$ 个真实样本构造与真值无关的规则，使
$$
 \mathbb E_x\|\widehat f-v\|^2
 \le C\mathbb E\|f(x+\sigma g/\sqrt n)-v\|^2
      +\frac Cn (\|f\|_\infty+\|v\|)^2. \tag{A1}
$$
其中 $v$ 可以依赖真值，规则本身不使用 $v$。常数可依赖 $K$。把估计目标取为 $E(x)$，规则投影至半径 $r\sqrt d$ 的球，则
$$
 \mathcal M_S(n)\le C\{\mathcal G_\sigma(n)+dr^2/n\}.
$$
此处是带余项的风险转移，无需声称分布上的随机化模拟。比较两尺时 $dr^2/n$ 可由分母尺的 v14 定理 2 吸收。

定义 $w_i=\sum_{j\in S}1/m_{|i-j|}$，则 $\sum_i w_i=2d-1$。取充分小的固定 $c>0$，
$$
 H=\{i:w_i>cn\},\qquad L=S\setminus H,\qquad
 J=\{h:m_h(H)\ge m_h/2\},\quad I=J^c .
$$
有 $|H|\le 2d/(cn)$。记 $V_h$ 为原尺归一化滞后指示矩阵。按滞后划分的元素支撑不交。令 $B(z)=D(z)_{L,S}$，则
$$
 \|B(z)\|_F^2\le\|z\|^2,\qquad
 \|B(z_I)\|_F^2\ge\|z_I\|^2/4 . \tag{A2}
$$
因为 $I$ 中每个正滞后超过一半的无向对接触 $L$，每对在所读行中至少保留两个方向之一。零滞后若在 $I$ 中，其对角项保留比例大于一半。

## 2. 矩形设计的两个不同负载

任意矩形实系数 $A_h$ 都可用下述估计。假设 $A(z)=\sum_h z_h A_h$ 为 Frobenius 收缩，记
$$
 M=(\operatorname{tr}A_h^* A_{h'})_{h,h'},\quad
 b_o=\|\textstyle\sum A_h A_h^*\|,\qquad
 b_i=\|\textstyle\sum A_h^* A_h\|.
$$
对 $u$ 列标准复高斯 $G$，写 $\mathcal L z=A(z)G$。令 $s=\lceil 8\log(4d)\rceil$，$q=2s+2$，$a_q=2b_o+q\sqrt{b_i}$。则
$$
 \mathbb E\operatorname{tr}(\mathcal L^*\mathcal L-uM)^{2s}
 \le d\,[q+a_q+2\sqrt{(u+q)a_q}]^{2s}. \tag{A3}
$$
这里不要求 $b_i\le b_o$。以下说明 [v14 升降推导](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/chaos.md) 的矩形化。

写 $T_jz=A(z)e_j$，$\sum T_j^*T_j=M\preceq I$，$\sum T_jT_j^*=\sum A_h A_h^*$，而 $(\operatorname{tr}T_i^*T_j)_{ij}=\sum A_h^*A_h$。在公共输出空间及一个输入行槽上令 $K_{ji}=T_iT_j^*$。二次型 Cauchy 给 $\|K\|\le b_o$，平方的输出偏迹满足
$$
 v^*(\operatorname{Tr}_{\rm out}K^2)v
 =\operatorname{tr}(T(v)^*T(v)M)
 \le \|T(v)\|_F^2\le b_i\|v\|^2,\qquad T(v)=\sum v_iT_i .
$$
两个不同槽的乘积界于是为 $b_i$。具体地，记 $R_j=(e_j^*\otimes I)K$，重排槽后乘积为 $\sum_j R_j\otimes R_j^*$，行列算子分解给范数至多 $\|\sum_j R_jR_j^*\|$。样本标签交换独立张乘，维持该界。带标签单槽算子记为 $P_t$。$v$ 个槽的列算子与伴随反向相乘，块对角界 $b_o^2$，异位界 $b_i$，因而
$$
 \|\textstyle\sum_t P_t^2\|\le b_o^2+(v-1)b_i,\qquad
 \|\textstyle\sum_t P_t\|^2\le b_o^2+(v^2-1)b_i
 \quad(v\ge1).
$$
这给降阶部分乘其伴随的界 $2b_o+v\sqrt{b_i}$。产生部分伴随乘自身的零阶为 $uM$，修正块 $\delta_{ab}T_i^*T_j$ 只用 $M\preceq I$，每个槽至多一。故中心化乘法在输入阶至多 $2s$ 时，四项范数之和至多 (A3) 方括号。每次最多升两阶，从常数基向量作用 $s$ 次后求平方和即得 (A3)。

对于 $A_h=(V_h)_{L,R}$，$R\subseteq S$，有
$$
 b_o\le\max_{i\in L} w_i,\qquad b_i\le\max_{i\in R}w_i.
$$
正差时指示矩阵每行每列至多两个一，故 $A_hA_h^*$ 对应行的行和至多该行保留的邻点数除以 $m_h$，转置同理。零差每行至多 $1/p$。用非负对称矩阵行和界即可。

## 3. 特殊列与整个设计的双侧界

取 $m=\lfloor n/5\rfloor$，使用 $2m$ 份独立全尺样本。以下辅助复高斯 $G$ 有 $p$ 行、$m$ 列。设
$$
 T=\{i:w_i>c'n^2/\log^2(4d)\},\quad R=S\setminus T,\quad b=|T|.
$$
$d\le K n^{5/2}$ 时 $b\lesssim_{K,c'}n^{1/2}\log^2(4d)=o(n)$。更一般的 $d\le K n^{3-\varepsilon}$ 时仍为 $o(n)$。若只要求 $d\log^2(4d)\le c_* n^3$，则 $b\le 2c_*n/c'$，先定 $c'$ 再取 $c_*$ 充分小。三种情况下均可取 $b\le m/4096$。写
$$
 A(z)=D(z)_{L,R},\quad C(z)=D(z)_{L,T},\quad
 \mathcal L_G z=B(z)G=A(z)G_R+C(z)G_T .
$$
有 $b_o(A)\le cn$，$b_i(A)\le c'n^2/\log^2(4d)$。在 (A3) 取 $u=m$ 或 $m-b$，均有 $q=o(n)$、$a_q\le(2c+C\sqrt{c'})n$。先将 $c,c'$ 取足够小，再取 $n$ 充分大，使方括号至多 $\delta u/2$，其中 $\delta=1/100$。则 Gram 的加性误差不超过 $\delta u$，失败概率至多 $d\,2^{-2s}$。

令 $Q$ 为 $G_T$ 的右零空间等距基。条件于 $G_T$，$G_RQ$ 仍为标准复高斯，所以上一段的两条误差界可同时用于 $G_R$、$G_RQ$，无需独立。由复单位球 $1/4$ 网与指数和尾界，除去概率至多 $2\cdot9^{2b}e^{-m/64}$，
$$
 (m/2) I_b\preceq G_T G_T^*\preceq(3m/2) I_b .
$$
若 $b=0$ 直接略去此事件并取 $Q=I$。交事件概率至少 $1/2$。对任意 $z$ 令 $u_0=\|\mathcal L_G z\|_F/\sqrt m$。右乘 $Q$ 消掉特殊列后，
$$
 \|A(z)\|_F^2\le 2u_0^2+\delta\|z\|^2,\qquad
 \|C(z)\|_F^2\le4(u_0^2+\|A(z)\|_F^2+\delta\|z\|^2).
$$
后式用 $G_T$ 的下界及未投影 $G_R$ 的上界。因此
$$
 \|B(z)\|_F^2\le14u_0^2+9\delta\|z\|^2.
$$
对 $I$ 用 (A2)，得 $u_0^2\ge (1/4-9\delta)\|z_I\|^2/14\ge\|z_I\|^2/100$。对任意 $z$，直接由两部分上界得 $u_0\le4\|z\|$。所以可取仅依赖设计的好事件
$$
 \mathcal D=\{\sigma_{\min}(\mathcal L_{G,I})\ge\sqrt m/10,\ 
                       \|\mathcal L_G\|\le4\sqrt m\},\qquad
 \pi=\Pr(\mathcal D)\ge1/2 . \tag{A4}
$$
这里不需要在 $L$ 的行集之外再分一组读 $C$。特殊列部分已由右乘消元和三角不等式控制。$I$ 为空时忽略第一个条件。

## 4. 高块单独估计 $J$ 平移规则

取 $N_0=\lfloor n/5\rfloor$ 份预备样本，另有 $N_1=n-2m-N_0\ge n/4$ 份独立高块样本。令
$$
 P=\{0\le h<d:m_h(H)>n/r^2\}.
$$
**此处 $P$ 遍历全部滞后。** 只选 $I$ 内的高重数项会漏掉 $J$ 中的高重数位移。由于 $m_h\ge m_h(H)$，
$$
 \sum_{h\in P}\frac{m_h(H)}{m_h}
 \le\frac{r^2}n\sum_h m_h(H)\le\frac{r^2|H|(|H|+1)}{2n}
 =O_{K,c}(n^2). \tag{A5}
$$
可用预备全尺样本估计后限制到 $H$。甚至直接用预备样本在 $H$ 上逐滞后估计也够，因为 $|P|\le r^2 |H|(|H|+1)/(2n)$。取后一做法。记 $Z=D(x)_{HH}$，$\Pi$ 为 $H$ 上对应 $P$ 的归一化滞后矩阵张成空间的 Frobenius 正交投影，$Y$ 是样本二阶矩减去 $(C_0)_{HH}$ 后的 $\Pi$ 投影。真值其余项满足
$$
 \|Z-\Pi Z\|_F^2\le(2n/r^2)\sum_h(t_h-t_h^0)^2\le 2n .
$$
单个样本的中心化投影在上述正交坐标中的协方差 $V$ 满足 $\|V\|\le18$，$\operatorname{tr}V\le18|P|=O(n^2)$。高斯二次型四阶矩界给 $\mathbb E\|Y_1-\Pi Z\|_F^4\lesssim(\operatorname{tr}V)^2$。独立展开可得
$$
 \mathbb E\|Y-\Pi Z\|_F^2=O(n),\qquad
 \operatorname{Var}\|Y-\Pi Z\|_F^2
 \lesssim N_0^{-3}(\operatorname{tr}V)^2+N_0^{-2}\operatorname{tr}V^2=O(n).
$$
将 $Y$ 按 Frobenius 距离投影到对称算子半径 $r$ 球，得到 $W$。因真值在球内，除去 $O(1/n)$ 的概率，
$$
 \|Z-W\|\le2r,\qquad \|Z-W\|_F^2\le C n . \tag{A6}
$$

取 $L_J$ 为在 $H$ 上读取 $J$ 的原尺归一化坐标的映射，每项用局部正交滞后矩阵读取后乘 $\sqrt{m_h/m_h(H)}$。有 $\|L_J\|\le\sqrt2$，$L_J Z=x_J$。条件于预备样本，在 [matrix-ball.md](matrix-ball.md) (1) 中取已知基点 $(C_0)_{HH}+W$、真实位移 $Z-W$ 和收缩 $L_J/\sqrt2$。已知平移量可加回。真实协方差正定且范数至多三，基点本身即使奇异也不影响全锥多项式的反演。由 (A6) 可替换以
$$
 Y_J=x_J+\sigma_J g/\sqrt n
$$
为输入的任意有界规则。规则实际不用判断 (A6)，只在证明中对成功事件使用界。输出投影到已知目标球后，失败贡献 $O(1/n)$ 乘球半径平方。对一般有界规则也可投影到半径 $\|f\|_\infty$ 的球，用原规则和目标距离控制额外项，或直接取已知上界 $\sup\|v\|$ 的球。以下取两者的最大值为半径。

## 5. 联合转移，避免把低行视为独立矩形样本

先假设有独立的 $Y_J$ 和 $2m$ 份真实全尺数据。在 (A4) 上令
$$
 R_G=\mathcal L_{G,I}^{\dagger},\qquad H_G=R_G\mathcal L_{G,J}.
$$
则 $\|R_G\|\le10/\sqrt m,\ \|H_G\|\le40$。设 $F$ 为目标平移规则 $f$ 的高斯平滑整延拓，平移噪声为 $\sigma/\sqrt n$；取其零点有限 Taylor 截断 $P_0$。加独立高斯虚部，令 $\widetilde Y=Y_J+i\sigma_Jg'/\sqrt n$。条件于该输入，取
$$
 P_G(w)=P_0(w-H_G\widetilde Y,\widetilde Y),\qquad
 \widetilde P(M)=\mathbb E_{G\mid\mathcal D} P_G\big(R_G[((M-C_0)G)_L]\big).
$$
全锥中的变量 $M$ 始终是完整 $p$ 阶对称矩阵。真值处内部参数为 $w_G=x_I+H_Gx_J$。对第 $q$ 阶导数，$W\mapsto(WG)_L$ 的张量收缩由 $W\mapsto WG$ 的张量收缩控制，因为前者是后者的输出正交投影。对全锥似然系数 Gram 算子 $K_q$ 及实对称张量 $v_q$，
$$
 \mathbb E\|[W\mapsto(WG)_L]^{\otimes q}v_q\|^2
 \le q!\langle v_q,K_qv_q\rangle .
$$
故 [先前延拓论证](forward-hybrid.md) 第 3.1 节的 Cauchy 不等式、伪逆与散布矩阵唯一性都可原样应用。白化算子范数至多三，方差上界每阶权重可取 $q!(900/m)^q$ 再乘 $\pi^{-1}\le2$。对零阶用 Jensen，各正阶用复高斯单项式正交，得到固定全锥统计量满足
$$
 \mathbb E\|\widehat P-v\|^2
 \le2\mathbb E_{G\mid\mathcal D}\mathbb E_\xi
       \|P_G(w_G+\xi)-v\|^2,\quad
 \xi\sim{\rm CN}(0,900 I/m).
$$
复数内积取模平方，亦可对实虚两部分分别处理。设 $e=\widetilde Y-x_J$，右侧实际代入 $P_0$ 的是 $x+(\xi-H_G e,e)$。即使 $H_G$ 有复系数，固定好设计后括号内仍为中心圆对称复高斯，协方差至多 $C_*I/n$，常数只依赖 $\sigma_J$。先固定 $\sigma_J$，再选 $\sigma^2\ge4C_*$。用平移 Hermite 公式和圆对称单项式正交，$P_0$ 换成 $F$ 后的二阶误差不超过 $\mathbb E\|f(x+\sigma g/\sqrt n)-v\|^2$。零点截断可统一逼近，因为 $\|x\|\le\sqrt p$，且按 [全锥延拓稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/universal-A.md) 第 4 节，截断各阶导数的平方支配级数公比至多 $2C_*/\sigma^2<1$。取一致误差小于 $e^{-n}(\|f\|_\infty+\|v\|)^2$ 即可。

最后取实部并投影到已知输出球，固定全尺组及所加虚部，把所得的有界 $Y_J$ 规则按第 4 节替换。两组数据独立，预备样本也独立。统一截断只看已知常数和维数，有限次高斯积分与多项式反演使替换关于其他输入可测。再积分，得到 (A1)。若 $I$ 或 $J$ 为空，省去相应步骤。以上全程只传递规则的风险，没有把 $J$ 数据声称为已精确产生的独立高斯样本。

**技术补充。** 若希望 (A1) 对每个单独的 $v$ 成立且不使用已知目标半径，可分两种情形。若 $\|v\|\le2\|f\|_\infty$，将辅助规则与最终输出都投影到半径 $2\|f\|_\infty$ 的球即可。若 $\|v\|>2\|f\|_\infty$，同一输出与目标的距离至多 $2\|v\|$，而原规则的距离至少 $\|v\|/2$，直接放大常数即可。
