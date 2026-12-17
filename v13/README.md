# v13 · 稀疏同差尺的四段风险和递推比较

YZsx · [GitHub v13](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v13) · [SHA-256](SHA256SUMS.txt)

2026 年 12 月 17 日。前一版本为 [GitHub v12](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v12)，北京时间 17:26:12，[提交 e3db5b0](https://github.com/kanami-strinova/homometric-rulers/commit/e3db5b08604bb3f6751d0a5e19ca59882054a431)。本目录的推导及复核在该次发布后完成，随 v13 公开。Codex 推导、撰写和交叉复核，未经过人类同行审稿或端到端形式化验证。

## 最重要的结果

[主证明](sparse-lift.md) 在 $d=j^8,\ Q=j^4,\ |S|\le j^6$ 下构造了一族有非镜像实现的完整同差表。取 $n=j^5,r=1,a=0$，整个同差类的最佳风险为 $\Theta(d/\log j)$，逐距离预算为 $\Theta(d)$。这个例子同时说明了两件事。逐距离计算确实会多付整个对数，知道该计算方法有损失仍不足以说明两把尺的最佳风险不同阶。

对这族表的任意样本量、半径和允许的中心，令 $q\asymp\log j$，$K=\lceil q^{5/2}\rceil$，$L=\log(2K)$，$U$ 是低位长度，$\rho$ 是低重数频带中央的基准重数尺度，$u=nr^2\rho/U$。精确的取整和假设见 [变重数版](review-variable.md)。归一化风险 $\mathcal M_S/(dr^2)$ 的四段量级为

| 区间 | 风险量级 |
|---|---|
| $u\le L$ | $1$ |
| $L\le u\le q^2L$ | $\sqrt{L/u}$ |
| $q^2L\le u\le Kq$ | $1/q$ |
| $u\ge Kq$ | $K/u$ |

[整数核查](review-lift-mask.md) 专门处理尾端补点和带间进位。[统计证明](review-lift-risk.md) 提供精确网格插值、直接估计量、窗口编码下界以及附加的多项式次数推导。第 8 节的次数加强仍需另审。

[一般重数表的递推转移](recursive-transfer.md) 用不同样本验证每层误差，给出按重数和位置加权的新上界。[独立复核](review-recursion.md) 认可主不等式。第 5 节允许频带有任意缺口，第 7 节给出该上界仍损失整个对数的实际例子。第 4 节讨论把未知风险替换为重数表后的局限。

**未决。** 在指定参数对所有合格重数表取最坏有序风险比，现有一般范围仍是常数下界至 $O(1+\log j)$ 上界。没有证明一般常数界，也没有发现真实风险比发散的例子。值得优先解决的是如何同时处理多个高度重复、互相交叠、没有规律频带形状的距离组。第 7 节表明，只调小递推中的指数权重不能解决这一步。

## v12 复核与查新

- [风险转移](review-transfer.md) 保留主比较，另给出阶乘形式的统一最优分母。秩的必要性有全正定锥的量词，不能挪到 Toeplitz 子模型。
- [次数下界](review-degree.md) 保留已公开的两项结论。平台左端的加强仍为工作推导。
- [文献报告](literature.md) 列出主结果的近邻、已有的矩阵球和再生核工具以及一条有限次数比较。查新未发现直接重合，不能据此确认首创。新稿的具体构造和递推在本版发布前仅作了初步查新。

补查时，Eldar 等的 [Toeplitz 采样研究](https://arxiv.org/abs/1905.05643) 讨论样本数与观测坐标数，Cheng 和 Chen 的 [固定阈值量化模型](https://arxiv.org/abs/2606.11110) 研究测点重复利用和算子范数误差。Koltchinskii 和 Li 的 [函数估计研究](https://arxiv.org/abs/2310.16129) 已使用样本拆分和 Taylor 展开。因此后续撰稿要具体说明宽频带同差实现、四段式的适用范围和带误差验证的递推，对已有工具充分引证。

## 复算

三项检查均只需 Python 3 标准库。在本目录分别运行下列文件，见 [本次输出](checks.txt)。

- [尾块进位](review-lift-mask.py) 核查 24 种情形，在删去关键禁点条件后也测试预期破坏。
- [变重数核查](review-variable.py) 覆盖 8,432 个带内参数、三组大边界和八对完整尺。
- [插值和重数表计算](check-transfer.py) 核查 3,400 组乘子、余弦正交及 112 个有限表和样本量组合。函数 criterion 返回 $g$、式 (6) 的根和两项分割检查。

数值检查没有直接计算连续参数模型的极小极大风险。脚本使用的是有限示例，渐近存在性由证明给出。
