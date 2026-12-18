# 粗网格上界的复核及任意异常滞后删除

2026 年 12 月 18 日。独立推导，使用[小投影替换](audit-projection.md)和 [v14 通用风险下界](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v14/main.md)。只审核上界及其与假设给定的粗网格下界之间的衔接，不认证另稿的下界。

**结论。** 原三角窗上界成立。可只用较短的块保留最近中心的反演，精确计入窗系数平方。局部算术与调和比较还可先删除任意选定的少量低重数细滞后，删除不要求它们在频率上连续。关键是先导实测并加回这些滞后的压缩贡献，不能凭空将真实的粗 Toeplitz 参数按坐标置零。

## 1. 记号和命题

设 $U=\lfloor d/n\rfloor\ge64,\ K=\lfloor d/U\rfloor$，故 $n\le K\le2n$。原样本为 $n$ 个独立 $N(0,T_{SS})$，$S$ 是 $p$ 点完整尺。$T=T_0+T(\delta)\succ0$ 为实对称 Toeplitz 矩阵，$\|T(\delta)\|_{\rm op}\le r\le1$，$T_0$ 同 v14。令
$$
 L\in[\lceil(1/2+\epsilon)U\rceil,U],\quad
 w_s=(1-|s|/L)_+,\quad a_k=(2-\mathbf1_{k=0})(d-kU)
$$
其中 $\epsilon>0$ 固定。给定要删除的非负细滞后集合 $E$，令
$$
 b_k=\sum_{|s|<L:\ |kU+s|\notin E}\frac{w_s^2}{m_{|kU+s|}},
 \qquad Z=\sum_{h\in E}\frac1{m_h},\qquad
 F=\sum_{h\in E}\frac{d-h}{m_h}.
$$
对非负向量 $b$，$G(b)$ 表示下列两种极小极大风险之和。参数分别为实对称和纯虚反对称的 $K$ 阶 Hermitian Toeplitz 矩阵，其算子范数至多 $r$。在各自独立实系数上加高斯噪声，方差 $b_k/n$。纯虚部不含零阶，损失为 $\sum_k a_k|\Delta v_k|^2$。零方差表示精确读数。

若
$$
 Z\log(2n)\le C_0 n r^2,                                           \tag{1}
$$
则原实验风险满足
$$
 \boxed{\quad \mathcal M_S\lesssim_{\epsilon,C_0}
 G(b)+F/n+dr^2/n .\quad}                                           \tag{2}
$$
当 $L=U,\ E=\varnothing$，$b_k$ 至多为原提议的 $U/\rho_k^+$，故由单调性得到原上界。$n$ 为有界小整数时中心估计已足，以下均分为两批，每批样本数 $\asymp n$。只需 $\|T_{SS}\|_{\rm op}\le3$ 及正定，不用谱下界。

## 2. 压缩、归一化和读回

在第 $j$ 个完整块的前 $L$ 点放向量 $(e^{\mathrm i t\theta}/\sqrt L)_{0\le t<L}$，其余位置零。不同块正交，压缩位移为算子范数至多 $r$ 的 Hermitian Toeplitz 矩阵，非负滞后为
$$
 v_k(\theta)=\sum_{|s|<L}w_s\delta_{|kU+s|}e^{\mathrm i s\theta}.
$$
$k=0$ 时负频率同样计入。实部与纯虚部分别是矩阵与其共轭的半和、半差，算子范数分别至多 $r$。将 $v_k=g_k+e_k$ 分成保留项与删除项。

以 $X_h=\sqrt{(2-\mathbf1_{h=0})m_h}\delta_h$ 为坐标，$X$ 由观测协方差减中心后对 Frobenius 正交基取系数。对固定 $\theta$，读 $g_k/(2\sqrt{b_k})$ 的实部或者虚部都是从观测协方差位移出发的线性收缩。确实逐行 Cauchy 给 $|g_k|^2\le b_k\sum_{s\ {\rm retained}}|X_{|kU+s|}|^2$，每个细滞后计入的 $(k,s)$ 至多四个，含绝对值折叠。$b_k=0$ 行恒为零，略去。也可增大 $b_k$。

取 $2L-1$ 个等距角，分别估计整张粗表。对 $0\le h\le(K-1)U+\lfloor U/2\rfloor$ 取最近中心 $kU$，反演有符号频率 $s=h-kU$。$w_s\ge2\epsilon/(1+2\epsilon)$，且 $d-h\le(3/2)(d-kU)$。这些频率在同一行内无混叠，Parseval 使原风险至多常数乘各角度粗风险的平均。余下滞后用零估计位移，$d-h<3U/2$ 且 $\sum_h\delta_h^2\le r^2$ 由第一列得到，故损失 $\lesssim Ur^2\le dr^2/n$。

## 3. 先导及异常项

第一批用样本二阶矩减中心对归一化基求系数。取上节的保留归一化读数样本均值作为先导中心 $y_0$。因维度 $\le K\le 2n$，由[小投影引理第 4 节](audit-projection.md)的球面网二次型界，以失败概率 $\le e^{-cn}$，中心距真读数不超过固定 $R$。无需对反演角取并集。

同批样本按原式直接估计 $e_k$ 为 $\widehat e_k$。记 $\Delta_k=\widehat e_k-e_k$。以观测协方差白化的样本二次型方差上界给出
$$
 \mathbb E\sum_k a_k|\Delta_k|^2
 \lesssim\frac1n\sum_k(d-kU)
       \sum_{|s|<L:\ |kU+s|\in E}\frac{w_s^2}{m_{|kU+s|}}
 \lesssim F/n .
$$
最后一步用 $(d-kU)w_s\le d-|kU+s|$，因 $d-kU\ge U\ge L$，并按重叠数求和。这里不能直接把 $d-kU$ 当作 $d-h$ 的常数倍，因为最外层细滞后可能极靠近 $d$。

对 $\Delta$ 的 Hermitian 符号多项式 $\Delta_0+2\Re\sum_{k>0}\Delta_k e^{\mathrm i kx}$，固定 $x$ 时，这是第一批中心化二次型均值，滞后 $h$ 的未归一化系数绝对值至多八。其白化矩阵的平方 Frobenius 范数 $\lesssim Z$，故算子范数 $\lesssim\sqrt Z$。$Z>0$ 时尾界为
$$
 2\exp[-cn\min(t^2/Z,t/\sqrt Z)].
$$
多项式导数上界为自身上确界乘 $O(K^2)$，取 $O(K^2)$ 个网点损失常数。由 (1)，取 $t=C(C_0)r$ 得到 $\|T_K(\Delta)\|_{\rm op}\le C'r$，失败概率至多 $n^{-2}$。确实指数两个分支下界分别为常数乘 $C^2\log(2n)/C_0$ 和 $C\sqrt{n\log(2n)/C_0}$。$Z=0$ 时无需此步。与先导良好事件不必独立。

## 4. 替换与回代

良好事件上，目标改为 $g+\widehat e=v+\Delta$，分别落在放大固定倍数的两类粗球中。条件于第一批，第二批用小投影引理替换以 $y_0$ 为中心的归一化保留读数上的平移规则。恢复尺度时先加回 $y_0$，各行再乘 $2\sqrt{b_k}$，最后加 $\widehat e_k$。这样平移输入的均值恰为修改后的目标，各行噪声方差为 $C'' b_k/n$，$C''$ 是统一固定常数。零行直接传入已知的 $\widehat e_k$。共同球半径和标准差同时放大固定倍数只使风险乘同倍数的平方，单独增大风险也可由参数集包含与独立加噪界住。因此良好事件上对修改后目标的条件平方风险 $\lesssim G(b)$。

真实输出最后投影到**原始**粗球（用 $a_k$ 加权内积）。它只减小相对 $v$ 的损失。良好事件上先按三角不等式补回 $\Delta$，平均额外代价 $O(F/n)$。坏事件上损失 $\lesssim dr^2$，因为原始粗球的第一列二范数至多 $r$。故每个角度总风险 $\lesssim G(b)+F/n+dr^2/n$。反演完成 (2)。

## 5. 可操作的弱化条件

假设另稿已证 $\mathcal M_B\gtrsim G(b^-)$，其中
$$
 b_k^-=\frac{U^2}{\sum_{|s|<u}m_{|kU+s|}},\qquad u=\lfloor U/4\rfloor .
$$
只需找到满足 (1) 的 $E$ 及某个允许的 $L$，使
$$
 b_k\le C b_k^-\ \text{对所有 } k,\qquad
 F/n\lesssim d\min(r^2,d^2/(np^2)).                                  \tag{3}
$$
则 (2)、高斯噪声单调性及 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v14/main.md) 给 $\mathcal M_A\lesssim\mathcal M_B$。若下界带谱依赖常数，比较相应保留该依赖。纯粹采用完整窗且不删除时退化为原局部乘积检验。若 $d=j^8,n=\lceil j^{5/2}\rceil,p\le j^7,r=1$，任何总倒数和 $Z=O(j^2)$ 的例外集都符合费用限制，因为 $F\le dZ$。例如可删除 $O(j^2)$ 个重数一的例外点，再核对保留表上各行的乘积。没有证明所有可实现表都符合 (3)，也未宣称该检验是必要条件。

另一种可组合的放宽是在粗实验中选实偶 Fourier 乘子 $\lambda_k$，由全变差有常数上界的测度给出。对应的逐滞后乘法为对角酉共轭的积分，所以仍把两种粗球送入固定倍数球。若 $\lambda_k^2 b_k\le C b_k^-$，对 $|\lambda_k|\ge c$ 的粗坐标可先乘、加噪、估计、除回，用 $O(G(b^-))$ 控制其风险。其余坐标在原粗平移实验直接读出，代价至多 $\sum_{|\lambda_k|<c}a_k b_k/n$，若能用下界吸收也足够。这一步允许共同估计器依赖整张粗表，不直接假设删去某些观测无害。
