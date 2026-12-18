# 后验只重抽一块噪声时的逆向比较

v16 后独立补充。使用的后验运输量与 [v16 式 (A9)](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/novelty-addendum.md) 的真值块条件先验有区别。下文证明一个充分条件，不断言所有完整尺有满足条件的近最不利先验。

## 1. 条件

沿用 [v16 双角实验](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-poincare.md) 的归一化坐标。任取闭球内有限先验 $\pi$，$Y=X+\sigma g/\sqrt n$，$t_1=n/\sigma^2$，$\mu_Y=\mathcal L(X\mid Y)$。令 $w_h=(d-h)/m_h$，$B_\pi=\mathbb E\|X-\mathbb E(X\mid Y)\|_w^2$。把坐标分为不相交块 $I_i$，各块 $l_i\le w_h\le 2l_i$。对每块，把这块观测等价地拆成独立的先导精度 $t_0$ 和追加精度 $\Delta=t_1-t_0\ge t_1/2$。可取 $t_0=0$ 省略先导。仅将该块的追加噪声在同一个 $X$ 下独立重抽，再合并得 $Y^{(i)}$。定义
$$
 T_\pi=\sum_i l_i\,\mathbb E W_2^2(\mu_Y,\mu_{Y^{(i)}}).
$$
运输代价在整张归一化坐标上用普通欧氏平方，不加权。设 $\mathcal M_B$ 为尺 $B$ 的真实完整球极小极大风险，$\beta=((1+r)/(1-2|a|+r))^{3/2}$。对任意 $0<\alpha\le1/4$，
$$
 B_\pi\lesssim\alpha^{-2}\mathcal M_B+\alpha^2\sigma^2\beta T_\pi
 \quad\Longrightarrow\quad
 B_\pi\lesssim\mathcal M_B+\sigma\sqrt{\beta\mathcal M_B T_\pi}.       \tag{1}
$$
若对某个达到平移极小极大风险 $G$ 固定正比例的先验有 $T_\pi\le C G$，则 $G\lesssim_C(1+\sigma^2\beta)\mathcal M_B$。反之若固定 $\sigma$ 且 $G/(\beta\mathcal M_B)\to\infty$，则对每个这样的近最不利先验，必有 $T_\pi/G\gtrsim G/(\sigma^2\beta\mathcal M_B)$。例如按可比权重块独立时，各块以外后验完全不动，块内可取两个独立后验样本，经共同真值连接，$T_\pi\le8 B_\pi$。

## 2. 条件信息证明

固定一块，记 $P=X_{I_i}+g_i/\sqrt\Delta$，其余观测和该块先导合称 $S$。另有任意依赖 $X$ 的通道 $Q$，给定 $X$ 后与 $Y$ 独立。给定 $P,S$ 独立抽后验副本 $X'$，再以相同通道独立产生 $Q'$。设 $a=f_i(Q)$、$b=f_i(Q')$ 为同一有界块估计。记它们相对 $X_{I_i}$ 的欧氏平均平方损失为 $R_a,R_b$，块内后验均方误差为 $B_i$。则
$$
 B_i\le R_b\le2 R_a+(8/\Delta) I(P;Q'\mid X,S).
 \tag{2}
$$
事实上 $b$ 与 $X$ 在给定 $P,S$ 后独立，且 $a,b$ 条件同分布，故 $B_i\le R_b$ 且 $\mathbb E\|b-P\|^2=\mathbb E\|a-P\|^2$。由于 $a$ 给定 $X$ 后与观测噪声独立，
$$
 R_b-R_a=2\mathbb E\langle b-X_{I_i},P-X_{I_i}\rangle.
$$
给定 $X,S$，$P$ 为协方差 $\Delta^{-1}I$ 的高斯。再给定 $Q'$ 后的条件分布相对原分布的熵至少为均值偏移的欧氏平方乘 $\Delta/2$，这是线性函数的熵变分界。故上式右端至多 $2\sqrt{2R_b I(P;Q'\mid X,S)/\Delta}\le R_b/2+4I(P;Q'\mid X,S)/\Delta$，即得 (2)。

取 $P'$ 为给定 $X,S$ 后的独立观测副本。给定 $X,S,P$ 时，$Q'$ 的律是混合 $\int Q_z\,d\mu_{S,P}(z)$。相对熵对第二个变量凸，再对两份后验的任一耦合用联合相对熵的边缘化，得到
$$
 I(P;Q'\mid X,S)\le
 \mathbb E\inf_{\gamma\in\Pi(\mu_{S,P},\mu_{S,P'})}
                     \int D(Q_z\Vert Q_{z'})\,d\gamma(z,z').
 \tag{3}
$$
有限先验时右侧为有限运输线性规划。这里 $\mu_{S,P}=\mu_Y$，因为合并后的高斯观测充分。

取 $Q$ 为双角通道。其两种完整协方差为 $T_0+3rI_d/4+\alpha E(C_\theta z)$，$\theta=\varphi,2\varphi$，$\varphi$ 独立均匀且公开，$C_\theta$ 乘以余弦系数。共同下界为 $(T_0+rI_d)/2$。高斯相对熵沿线段以 $-\log\det$ 的二阶导数积分，按双角实验式 (3) 的全方向信息界，得
$$
 D(Q_z\Vert Q_{z'})\le Cn\alpha^2\beta\|z-z'\|_2^2.
$$
同一条真实尺规则乘回双角比例，按块独立读取其输出，故 $\sum_i l_i R_{a,i}\lesssim \alpha^{-2}\mathcal M_B$，其中可令近最优误差趋零。将 (2)、(3) 乘 $2l_i$ 后逐块求和，再优化 $\alpha$，得 (1)。

## 3. 信息与调整精度的区别

记 $S_0$ 为块外观测，$P_t=\sqrt t X_{I_i}+g_i$，令 $v_i(t)$ 为从 $S_0,P_t$ 估计该块的最小欧氏均方误差，$v_i(t;Q)$ 为再给出 $Q$ 的对应误差。由给定 $S$ 时 $X-P-X'-Q'$ 的马尔可夫性、$(P,S,Q')$ 与 $(P,S,Q)$ 同分布、[向量 I-MMSE 恒等式](https://arxiv.org/abs/cs/0412108)，有
$$
\begin{aligned}
 I(P;Q'\mid X,S)
 &= I(P;Q\mid S)-I(X;Q'\mid S)\\
 &=\tfrac12\int_{t_0}^{t_1}[v_i(t)-v_i(t;Q)]\,dt-I(X;Q'\mid S),\\
 I(P;X'\mid X,S)
 &=\tfrac12\int_{t_0}^{t_1}v_i(t)\,dt-I(X;X'\mid S).
\end{aligned}
$$
确实 $I(P;Q\mid S)=I(P;X\mid S)-I(P;X\mid S,Q)$，两项都是给定侧信息时从先导精度加到总精度的互信息增量。若 $Q$ 恰是块上独立的附加高斯平移、精度为 $\eta$，则 $v_i(t;Q)=v_i(t+\eta)$，从而可用精度变化的风险差积分控制第一式。对一般辅助协方差通道，不可直接替换。

**一个反例。** 取 $t_0=0,t_1=1$，无侧信息，$X$ 等概率取 $\pm a$。则 $v(t)=a^2-ta^4+O(a^6)$ 在 $[0,1]$ 上一致，因后验均值为 $a\tanh(a\sqrt t P_t)$，且 $\tanh^2 z=z^2+O(z^4)$ 既可在零邻域又可在整个实轴使用。$X/a$ 与 $X'/a$ 的相关系数 $\rho=1-v(1)/a^2=a^2+O(a^4)$。两个边际均为公平符号，所以
$$
 I(X;X')=\tfrac12[(1+\rho)\log(1+\rho)+(1-\rho)\log(1-\rho)]=O(a^4).
$$
因此 $I(P;X'\mid X)=a^2/2+O(a^4)$，而 $v(0)-v(1)=a^4+O(a^6)$。直接用精度变化的风险差来上界完整复制信息，无法得到统一常数。此例在原模型也可只取一个归一化滞后坐标并把幅度充分缩小。它没有否定以较弱的 $Q'$ 或式 (3) 作为控制对象。
