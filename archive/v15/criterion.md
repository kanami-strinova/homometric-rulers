# 新检验点上的可检验充分条件

2026 年 12 月 17 日，v14 后草稿。本稿用 [小半径矩阵比较](matrix-ball.md) 处理可随样本数增长的重数。它涵盖下述一部分设计，不要求连续距离带。尚未证明所有重数表都满足条件。

## 1. 判据

用 [v14 的模型](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md)，取 $a=0,r=1$，$n\ge C\log(4d)$。令 $A,B$ 为有序完整同差尺对，$m_h$ 为共同重数，$m_h(H)$ 为 $H\subseteq A$ 中的重数。设存在滞后分割 $I\sqcup J=\{0,\dots,d-1\}$ 和预先固定的 $H\subseteq A$，使
$$
 \sum_{h\in I}1/m_h\le C_0 n/\log(4d),\qquad
 \max_{h\in J} m_h\le C_0 n,                                      \tag{1}
$$
$$
 m_h(H)\ge\gamma m_h\quad(h\in J),\qquad
 \sum_{h\in I:\,m_h(H)>C_0 n}\frac{m_h(H)}{m_h}\le C_0 n^2,          \tag{2}
$$
其中 $C_0\ge1$ 和 $\gamma>0$ 为固定常数，空集按零计。则
$$
 \boxed{\mathcal M_A(n)\lesssim_{C_0,\gamma}\mathcal M_B(n)}.       \tag{3}
$$
无须对 B 端的点对分布加其他假设。若两尺均有合格的 $H$，可交换顺序。一个较粗的充分条件是 $|H|\sum_{h\in I}1/m_h\lesssim n^2$。这里允许 $|J|$ 远多于 $n^2$。在 $d=j^8,n=j^3,p\le j^7$ 时可取 $m_h$ 在 $J$ 上达 $O(j^3)$，而 (2) 中的加权和可达 $O(j^6)$。

## 2. 预备估计

将前 $N=\lfloor n/2\rfloor$ 份 A 样本作逐距离乘积平均，得所有 $t_h$ 的无偏估计 $\widehat t_h$。写 $x_h=\sqrt{c_h}(t_h-\mathbf1_{h=0})$，$c_h=(2-\mathbf1_{h=0})m_h$，令 $\widehat x$ 为对应估计。单样本坐标向量的协方差算子至多 $8I$，因对称基正交归一，真实观测谱至多二。以下写 $E$ 为完整 Toeplitz 位移映射，$D_S(x)=E(x)_{SS}$，下标 $I,J$ 表示零延拓。令 $x'=(\widehat x_I,x_J)$。以概率至少 $1-C/n$ 同时有
$$
 \|E(x')\|\le K,\qquad
 \|D_H(x)-W_H\|_F^2\le K n,\quad \|W_H\|\le1.                      \tag{4}
$$
$K$ 只依赖固定常数，$W_H$ 仅用预备样本定义。

第一条，将 $E(\widehat x_I-x_I)$ 嵌入 $2d$ 阶循环矩阵。每个特征值是独立高斯二次型的样本平均，白化后系数的 Frobenius 范数至多 $C\sqrt{\sum_I1/m_h}$。对实对称矩阵对角化，使用标准正态平方的矩母函数，得除去 $O((4d)^{-4})$ 概率，最大特征值绝对值至多
$$
 C\sqrt{\sum_I1/m_h}\big[\sqrt{\log(4d)/N}+\log(4d)/N\big].
$$
这里先取 $n\le d$，更大样本数直接用 v14 结论，有限个小维数可调整常数。由 (1) 得第一条。

第二条，令 $P=\{h\in I:m_h(H)>C_0 n\}$。将 $D_H(\widehat x_P)$ 按 Frobenius 距离投影至对称算子单位球，称为 $W_H$。真值 $D_H(x)$ 在球内。忽略的坐标在 $H$ 上的总能量至多 $2C_0 n$，因完整位移第一列平方和至多一。对其余坐标，令 $Z$ 为单样本中心化坐标估计乘对角权 $\sqrt{m_h(H)/m_h}$，只计 $P$。设协方差为 $V$，由 (2) 有 $\|V\|\le8,\ \operatorname{tr}V\le C n^2$。各标量是中心化高斯二次型，四阶矩至多二阶矩平方的绝对常数倍。故 $E\|Z\|^4\lesssim(\operatorname{tr}V)^2$。对 $N$ 份均值 $\bar Z$，
$$
 E\|\bar Z\|^2=\operatorname{tr}V/N,\qquad
 \operatorname{Var}\|\bar Z\|^2\le
 N^{-3}E\|Z\|^4+2N^{-2}\operatorname{tr}(V^2)\lesssim n .
$$
最后一个不等式由独立性展开平方和得到。切比雪夫不等式给 $\|\bar Z\|^2\le C n$，失败率 $O(1/n)$。它恰是 $P$ 坐标在 $H$ 上的估计误差平方。投影不增距离，得到 (4)。

## 3. 用 A 端剩余样本实现 B 端规则

以下固定预备观测，在 (4) 上分析。实际规则不依赖好事件。令 $L_H$ 从 $H$ 上的实对称矩阵读取 $J$ 的各项，按各距离的指示阵作 Frobenius 投影，再乘 $\sqrt{m_h/m_h(H)}$。因此 $L_HD_H(x)=x_J$ 且 $\|L_H\|\le1/\sqrt\gamma$。在 [小半径比较](matrix-ball.md) 式 (1) 取基点 $I_H+W_H$，信号 $D_H(x)-W_H$，线性映射 $\sqrt\gamma L_H$，其两种范数均有 (4) 所需的控制。加回已知位移并除以 $\sqrt\gamma$，可替换以
$$
 Y_J=x_J+\sigma g/\sqrt n
$$
为输入的任意有界规则，$\sigma$ 为固定大常数。只使用剩余 A 样本在 $H$ 上的原始坐标。未在投影后的低维坐标上错误地假设样本仍为无噪声的协方差观测。

令 $W_B$ 为 $D_B(\widehat x_I)$ 到对称算子半径 $K$ 球的 Frobenius 投影，$D_B(x')$ 在这个球内。于是
$$
 \|W_B-D_B(\widehat x_I)\|_F\le\|D_B(x_J)\|_F\le\sqrt{2 C_0 n}.
$$
最后一步仍由第一列及 (1) 得出。故 $\Delta=D_B(x')-W_B$ 满足 $\|\Delta\|\le2K,\ \|\Delta\|_F^2\le8C_0 n$。此步骤避免把遮罩后的 $D_B(x_J)$ 当作算子有界矩阵。

选固定小 $\alpha$，$\alpha K\le1/4$。B 上取真值 $I_d+\alpha E(x')$，相应的协方差为 $I_B+\alpha W_B+\alpha\Delta$。以 $V=I_B+\alpha W_B$ 白化，得到 $I_B+2\alpha X$，其中
$$
 X=V^{-1/2}\Delta V^{-1/2}/2 .
$$
$X$ 是 $x_J$ 的已知仿射函数，线性部分为 Frobenius 收缩，常数部分记作 $X_0$。为使用 [小半径比较](matrix-ball.md) 式 (2)，对 $Y_J$ 施加该仿射映射，再加独立高斯，补齐为对称矩阵空间各正交坐标方差 $\sigma^2/n$。此时可直接取恒等映射和参数 $X$，无需对 $X_0$ 单独控制算子范数。先固定 $\sigma$，再把 $\alpha$ 取得足够小。

对 B 的近最优规则减去中心，投影到半径 $\sqrt d$ 的球，目标为 $\alpha E(x')$。按上段用平移数据替换其白化后的样本，并将所得规则投影回同一球。再按本节第一段将平移观测替换为 A 端剩余样本。所得规则除以 $\alpha$，目标改为 $E(x')$，风险为 $O(\mathcal M_B+d e^{-cn})$。这套规则只需已知模型和预备观测，概率积分和多项式截断可取统一的已知常数。最后投影至半径 $\sqrt d$ 的球，对真实目标 $E(x)$ 考察误差。坏事件贡献至多 $O(d/n)$，由 [v14 定理 2](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md) 可吸收。

## 4. 预备误差的价格

目标位移的预备误差满足
$$
 E\|E(x'-x)\|_F^2\lesssim\sum_{h\in I}\omega_h/(nm_h),
 \qquad \omega_h=(2-\mathbf1_{h=0})(d-h).
$$
这项也由 $\mathcal M_B$ 控制。对 $h\in I$ 加独立符号乘 $\epsilon/\sqrt{nm_h}$，其余滞后为零，在中心 $I_d$ 上作扰动。由 (1)、循环嵌入和有界独立和尾界，选 $\epsilon=\epsilon(C_0)$ 足够小可使至少 $15/16$ 的符号扰动算子范数至多 $1/2$。坏点改为中心。沿任一坐标翻转，至少 $7/8$ 的边两端都好。好边上的单次观测协方差之差的 Frobenius 范数至多 $2\sqrt2\epsilon/\sqrt n$，两端协方差均支配 $I/2$。故相对熵至多 $C\epsilon^2$，总变差至多一半。逐位判断估计的符号，每次判错代价至少 $\omega_h\epsilon^2/(nm_h)$，按好边累加即得结论。与第 3 节合并证明 (3)。

**范围。** (1) 不要求 $J$ 只有有限个距离或每个重数被绝对常数控制。(2) 仍依赖 A 的几何。如果 $I$ 的倒数和过大，预备误差的证明也会失败。因此不能把 (3) 升格为对所有重数表的结论。
