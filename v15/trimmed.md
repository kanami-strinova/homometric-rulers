# 逆向比较只需检查删去低重数后的谱

2026 年 12 月 17 日。由 [总体比较](global.md) 第 3 节和 [v14 跨块引理](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/cross.md) 组合得到。依赖已审查的上游证明。

## 1. 充分条件

沿用总体比较的记号。给定固定 $K>0$，在分母尺 $S$ 上令
$$
 I=\{h:m_h>K n/r^2\},\quad N_I=\sum_{h\in I}V_h^2,\quad
 u_I=\max_j\min\{j,\lambda_j(N_I)\}.
$$
若
$$
 n\ge C_K\{\log^2(4d)+u_I\},                                      \tag{1}
$$
则 $\mathcal G_\sigma\lesssim_K\eta^{-2}\mathcal M_S$，常数也允许依赖预先固定的 $\sigma$。因此在总体证明中可用 (1) 替代 $n\gtrsim r\sqrt p+\log^2(4d)$。

写 $B_h=WV_hW$ 为总体稿中的收缩白化。由特征值比较，
$\lambda_j(\sum_I B_h^2)\le\lambda_j(N_I)$。按 $\sum_I B_h^2$ 的前 $k=\min(p,\lfloor c n\rfloor)$ 个特征向量分高低两块，$c>0$ 为小常数。则低块的 $I$ 系数平方和范数至多 $u_I$，因 $k<p$ 时 $k+1>u_I$。整个信号 $B(x)$ 的算子范数至多 $r$。

把平移观测生成三份独立平移，噪声倍数乘 $\sqrt3$。在协方差端，用 [v14 合成稿](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/comparison.md) 式 (3) 的三个独立实验，分别承载高主块、低主块和两个转置跨块。注意这里先拆分**全部真实矩阵**，所以高主块和跨块不作滞后遮罩，仍有算子范数上界。

* 高主块维数至多 $cn$。用 [矩阵比较](matrix-ball.md) 式 (2) 代替其数据，因 Frobenius 平方至多 $k r^2$。也可直接使用 v14 高块证明。
* 跨块的短边至多 $k\le n$。由 Frobenius 收缩，可在施加小倍数的跨块映射后补独立噪声达到 [跨块引理](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/cross.md) 的模型。取固定全局缩放足够小。
* 仅在低主块内部用 [总体稿](global.md) 第 3 节的三项分解。再将该份平移复制成三个独立输入。$I$ 端平方和范数至多 $u_I$，由 (1) 保证预估的算子误差及似然核设计。其余坐标的完整白化矩阵 Frobenius 平方至多 $2Kn$，压缩到低块后仍成立。该块内用一次已知投影、低负载核和矩阵比较即可。

每一步投影到已知目标球，独立替换的次数有固定上界。真实协方差信号统一缩小一个足够小的固定倍数后再恢复目标，按总体稿吸收 $O(dr^2/n)$ 项。这里每个常数只依赖固定参数，缩放可以在全部噪声倍数确定后再选。

## 2. 只依赖点和重数的检查

定义 $w_i^{(K)}=\sum_{j\in S:\,|i-j|\in I}m_{|i-j|}^{-1}$。若至多 $c n$ 个点满足 $w_i^{(K)}>c n$，则压到其余行列的 $N_I$ 的算子范数至多 $cn$，由极小极大原理有 $u_I\le cn$（也可把右侧改为 $cn+1$）。取 $c$ 足够小即可。

在 $d=j^8,n=j^3,a=0,r=1$ 时，若正向比较已在分子尺上成立，而一列有序真实风险比趋于无穷，则对每个固定 $K$，分母尺上至少有 $c_K n$ 个点，各自的截断行费用超过 $c_K n$。每个合格邻点的贡献至多 $1/(Kn)$，故每个上述点至少要连到 $c_K K n^2$ 个合格邻点。这是排除反例的必要条件之一，并不保证反例存在。[大重数频带例](bands.md) 的 $u_I/n\to\infty$ 对每个固定 $K$ 都成立，其真实风险比依然有界。
