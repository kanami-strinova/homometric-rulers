# 加入一批高斯噪声以消除困难距离的干扰

2026 年 12 月 17 日，v15 后的正向比较草案。主结论允许困难距离与其余距离使用同一批端点。本文依赖[后验复制稿](rev-info.md)第 1、2 节的引理，以及 [v14 全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md)第 3 节。与后验复制稿第 5 节不同，这里的共享侧信息保留实际原始样本。辅助试验只提供一批**已知如何加入现有样本**的高斯噪声和一份困难距离的平移。

## 1. 命题

沿用后验复制稿的坐标、记号与假设。以 $A$ 表示实际的正向设计，$D(x)=D_A(x)=\sum_h V_h x_h$ 为从标准化距离到观测矩阵的线性 Frobenius 等距，$C=(T_0)_{AA}$，$\Sigma=C+D(x)$。有 $\|D(x)\|_{\rm op}\le r\le1$，$\|\Sigma\|_{\rm op}\le3$。损失权重是 $w_h=(d-h)/m_h$，$w_*=\max_h w_h$，$\Lambda=\operatorname{diag}(w_h)$。把距离分成 $I$ 与 $E$，写 $D=D_I+D_E$，两个映射分别只读同名距离。$I$ 上要求 $w_h\ge w_*/\Gamma$，其中 $\Gamma\ge1$ 固定。

存在绝对常数 $c_0>0$、$C_0<\infty$。若
$$
           b_E=\max\{1,\|\textstyle\sum_{h\in E}V_h^2\|_{\rm op}\}
                     \le c_0 n,\qquad
           n\ge C_0\log^2(4dn),                                    \tag{1}
$$
则对某个固定 $\sigma=\sigma(\Gamma)$，
$$
         \boxed{\qquad \mathcal M_A(n)
                  \le C_\Gamma \mathcal G_\sigma(n).\qquad}          \tag{2}
$$
这里 $I$ 本身可以任意高负载，无须找到消灭 $I$ 且保留 $E$ 的行投影。也不要求 $\|D_I(x)\|_{\rm op}$ 或 $\|D_E(x)\|_{\rm op}$ 单独一致有界。若只知道投影后 $E$ 的平方和小，本文不作断言。若 $d\le K n^L$，第二个条件可以去掉，常数再依赖 $K,L$。结合[后验复制稿](rev-info.md)式 (5)、(6) 即得这个范围内的 $\mathcal M_A\lesssim H^3\mathcal M_B$，两端的分组可以不同。

## 2. 一批先导样本

令 $m=\lfloor n/4\rfloor$，独立用 $m$ 份观测取未中心化样本二阶矩 $\widehat\Sigma$。置
$$
 U=\sum_{h\in E} V_h\langle V_h,\widehat\Sigma-C\rangle_F .
$$
存在绝对常数 $K_0$，使得
$$
 \Pr_x\big(\|U-D_E(x)\|_{\rm op}>K_0\big)\le (4dn)^{-4}.            \tag{3}
$$

这是[一步随机中心](fwd-cubic.md)式 (8) 的简单情形，直接证明如下。写 $Bz=\sum_{h\in E} z_hV_h$，$\mathcal L_G z=(Bz)G$，$s=\lceil 10\log(4dn)\rceil$。由 [v14 高斯乘法矩界](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/chaos.md)第 4 节，对实标准高斯向量 $g$ 和 $p\times m$ 矩阵 $G$ 有
$$
 \|\|Bg\|_{\rm op}\|_{L^{2s}}\lesssim \sqrt{b_E}+s,\qquad
 \|\|\mathcal L_G\|\|_{L^{2s}}\lesssim\sqrt m+\sqrt{b_E}+s .
$$
第二式也可用[矩形设计矩界](fwd-rectangular.md)式 (1) 取指数二。对 $\mathcal L_{\Sigma^{1/2}G}$，补独立高斯到 $\sqrt3 G$ 的分布并用 Jensen 即可。

对 $\widehat\Sigma-\Sigma$ 用独立副本及 Jensen，把两组高斯作正交旋转，差写成
$$
        \Sigma^{1/2}(G_1G_2^\top+G_2G_1^\top)\Sigma^{1/2}/m.
$$
因 $V_h$ 实对称，两项作用相同。给定 $G_1$，所得系数为实高斯向量，协方差算子至多
$$
       \frac{4\|\Sigma\|_{\rm op}}{m^2}\,
       \|\mathcal L_{\Sigma^{1/2}G_1}\|^2 I .
$$
补高斯后再用 Jensen 得到
$$
 \|\|U-D_E(x)\|_{\rm op}\|_{L^{2s}}
   \lesssim m^{-1}(\sqrt m+\sqrt{b_E}+s)(\sqrt{b_E}+s)\lesssim1 .
$$
取足够大的固定 $K_0$ 并用 Markov 即为 (3)。这里真实协方差包含所有困难距离，先导没有预先剔除它们。

## 3. 保留原始样本，另给一批可相加的噪声

固定任意有限先验。另取 $m$ 个独立原始向量 $Y_1,\ldots,Y_m$，将
$$
                    S=(U,Y_1,\ldots,Y_m)
$$
作为复制引理中的侧信息。剩余 $k=n-2m\ge n/2$ 份原始观测作为 $P$。令 $\Pi$ 为实对称矩阵按 Frobenius 距离到算子范数至多 $1+K_0$ 的球的投影。给定 $x,S$，辅助试验 $Q$ 由两部分构成，按条件独立产生且与 $P$ 条件独立。

* 给一份 $x_I+\sigma g_I/\sqrt n$，只在 $I$ 的坐标上。
* 给 $m$ 个实中心高斯向量 $Z_j$，独立同分布，协方差为
  $$
              J(x,U)=I_p-\varepsilon\Pi[D_I(x)+U].                 \tag{4}
  $$

取 $\varepsilon>0$ 足够小，使 $\varepsilon(1+K_0)\le1/4$。对同一个 $S$ 值和任意 $x,x'$，两噪声协方差均在 $[3/4,5/4]$。高斯相对熵公式、$-\log\det$ 的 Hessian 界及凸投影不扩张性给
$$
 D_{\rm KL}(Q_{x,S}\|Q_{x',S})
 \le \left(\frac n{2\sigma^2}+C m\varepsilon^2\right)
                             \|x_I-x'_I\|^2 .                     \tag{5}
$$
所以先取充分小的 $\varepsilon=\varepsilon(\Gamma)$，再充分增大 $\sigma$，便满足[后验复制稿](rev-info.md)式 (4)，其中该文的样本参数取 $k$。由其引理，实际 $(S,P)$ 的 Bayes 风险至多 $2$ 倍任一 $(S,Q)$ 规则的风险。式 (5) 对任意先导值成立，未对好事件作条件化。

给定 $x,U$，在 (3) 的好事件上有 $\|D_I(x)+U\|_{\rm op}\le1+K_0$，因而 (4) 内的投影不起作用。于是
$$
   W_j=Z_j+\sqrt\varepsilon\,Y_j,\qquad
   \operatorname{Cov}(W_j\mid x,U)
      =I_p+\varepsilon(C-U)+\varepsilon D_E(x).                  \tag{6}
$$
此处条件只固定 $x,U$。给定这两者，$Z_j$ 的条件律与 $Y_1,\ldots,Y_m$ 无关，所以 $W_j$ 独立同分布，且与 $I$ 平移独立。协方差算子范数至多 $5/4+3\varepsilon$。已知仿射常数 $I_p+\varepsilon(C-U)$ 即使自身不正定也可用于多项式平移，只在真实协方差点求风险。

## 4. 反演其余距离与极小极大过渡

在 (6) 取 $l=\lfloor m/2\rfloor$，对标准圆对称复高斯 $p\times l$ 矩阵 $G$，仍用 $\mathcal L_G z=(Bz)G$。由 (1) 与 v14 高斯乘法矩界，缩小 $c_0$、增大 $C_0$ 后，
$$
               \Pr(\mathcal L_G^*\mathcal L_G\succeq l I/2)
                         \ge1/2 .
$$
好设计上取左逆 $R_G$，$\|R_G\|\le\sqrt{2/l}$。对整锥矩阵变量 $M$ 使用仿射映射
$$
      M\longmapsto
        \varepsilon^{-1}R_G\{[M-I_p-\varepsilon(C-U)]G\}.
$$
在 (6) 处值逐个设计恰为 $x_E$。因 $2l\le m$、$l\asymp n$、真实协方差算子范数有固定上界，按 [v14 全锥反演](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v14/universal-A.md)第 3 节，对足够大的固定 $\sigma=\sigma(\varepsilon,\Gamma)$，$2l$ 份样本可替换 $x_E+\sigma g_E/\sqrt n$ 上的任一有界平方损失规则，风险至多固定常数倍。具体是在零点截断平移平滑后的 Taylor 多项式，经上述仿射映射代入，再对好设计条件平均后作整锥无偏反演。正阶导数的代价中 $\varepsilon^{-1}$ 计入了 $\sigma$，无须对 $U$ 取逆或对 $U$ 的大小作统一假设。真实点的平移输入 $x_E$ 不依赖 $U$，所以逼近误差也可以按真实点一致控制。

将该步骤用于整张表的近最优平移规则，固定 $I$ 平移后反演 $E$，最后积分 $I$ 平移。此处也允许任意 $0<w'_h\le w_h$，把 $w_*$ 及 $I$ 的条件改成针对 $w'$ 的同样条件，损失、两种风险也使用 $w'$。记 $c_h=(2-\mathbf1_{h=0})m_h$。第一列范数给 $\sum_h x_h^2/c_h\le r^2$，故目标相对中心的加权平方范数至多 $R_0^2=r^2\max_h w'_h c_h$。因此可把所有输出投影到这个闭球。规则不需知道先导好事件，坏事件的损失至多 $4R_0^2$。为明确可测性，固定有限先验后可先按 $I$ 平移的有限可测划分逼近平移规则，再对有限个有界 $E$ 规则取共同 Taylor 阶数。整锥反演在固定多项式次数下是系数上的固定线性映射，系数关于 $U$ 可测。令逼近误差趋零后，由第 3 节得到
$$
 \operatorname{mmse}(x\mid S,P;\operatorname{diag}w')
    \lesssim \mathcal G'_\sigma + R_0^2(4dn)^{-4} .                 \tag{7}
$$

空 $I$ 或空 $E$ 时，直接略去空坐标的相应平移或反演。最后一项可由平移两点检验吸收。取达到 $\max_h w'_h c_h$ 的 $h$，以 $T_0+rI_d/2$ 为起点，将该滞后增加 $r/(8\sqrt{nc_h})$。单滞后 0–1 矩阵算子范数至多二，两点均合法。标准化坐标距离为 $r/(8\sqrt n)$，故 $\mathcal G'_\sigma\gtrsim_\sigma R_0^2/(2dn)$，因为 $c_h\le2d$。按[有限先验过渡](https://github.com/kanami-strinova/homometric-rulers/blob/v15/v11/posterior.md)第 4 节取上确界得到 (2)。在 $d\le K n^L$ 下若 (1) 的第二项不满足，则 $n,d$ 均有固定上界，同一个两点检验结合中心估计即足够。

本方法所用 $Q$ 是 Bayes 比较中的辅助试验，实际样本没有额外信息，也不需要知道 $x_I$ 以生成 (4)。关键是复制引理只对给定侧信息的 $Q$ 收取相对熵代价，故可以让 $Q$ 加入由真实困难距离决定的独立高斯噪声。式 (6) 在实样本上精确消去困难距离，随后复设计从一开始就不接触该组。
