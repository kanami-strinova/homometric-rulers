# 待验证与开放问题

[首页](../README.md) · [已有核验记录](../reviewed/README.md) · [历次原稿](https://github.com/kanami-strinova/homometric-rulers/blob/v18/README.md)

## 需要继续核对的论证

* [先验信息量判据](information.md)给出任意同差尺的必要条件。先导误差与条件互信息的整条比较取 $n\ge4$，还依赖 [v15 矩阵球](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v15/matrix-ball.md)和 [v16 余数组白化](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/rev-eta.md)。[数值核算](../reviewed/checks.txt)仅检查部分恒等式。
* [固定主对角的补充推导](../reviewed/referee.md)与[两点检验简证](../reviewed/prior-decision.md)来自复核过程。请分别检查原样模拟、衰减模拟和半正定估计的条件。
* [有限样本一般相图](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v16/sharp.md)、[多重数混合](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v17/multiscale-mixture.md)、[模乘重排](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v18/modular.md)有部分审读，整套证明仍待核验。在使用 [v17 小投影引理](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v17/audit-projection.md)时须保留 $\sigma\ge\max(64,16R)$。

## 尚未解决

在单位阵中心、半径一、$d=j^8$、$p\le j^7$、$n=\lceil j^{5/2}\rceil$ 时，目前的完整球最坏风险比界为 $1\le\mathcal R\le C(1+\log j)$。不能由精确模拟的障碍、辅助实验分离或特制凸子集上的反例推出这个比值发散。

## 按主题找原论文

| 研究稿 | 阅读入口 |
|---|---|
| 同差尺与 Toeplitz 联合信息 | [主稿](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v5/paper/main-review.pdf) · [谱零点增补](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v5/paper/addendum-review.pdf) |
| 局部极小极大风险 | [统计推广](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/minimax/output/pdf/minimax.pdf) · [小样本逼近](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v7/output/pdf/small-sample.pdf) · [距离增量](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v8/output/pdf/comparison.pdf) |
| 稀疏均值与线性恢复 | [稀疏均值](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v9/sparse-mean/output/pdf/main.pdf) · [凸集线性恢复](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v9/linear-recovery/output/pdf/main.pdf) |
| 有限样本同差比较 | [Toeplitz 稿](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v10/output/pdf/main.pdf) · [四区间](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v11/output/pdf/four-regimes.pdf) · [次数下界](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v12/README.md) · [递推比较](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v13/README.md) |

上表按稿件列出。各文中的部分命题另有[验证证据](../reviewed/README.md)。其余档案中的推导若没有明确的核验范围，均按待验证处理。
