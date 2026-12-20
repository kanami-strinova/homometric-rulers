# 同差采样与 Toeplitz 协方差估计

两把尺测得的每种距离出现次数完全相同，采样位置还能改变统计推断吗？

**[下载当前合并稿](https://github.com/kanami-strinova/homometric-rulers/archive/refs/heads/main.zip)** · **[有限先验论文（PDF）](pending/finite-priors.pdf)** · **[三滞后分离论文（PDF）](pending/three-lags.pdf)** · [研究摘要](reviewed/summary.md) · [Lean 证明与核验](reviewed/lean/README.md) · [已有验证或复核](reviewed/README.md) · [待验证与开放问题](pending/README.md)

| 核心成果 | 结论与证据 |
|---|---|
| 三滞后分离 | 任意两把非全等同差尺都能双向分离。计入主对角，最坏情形恰需三个滞后。[证明与最优常数](pending/three-lags.pdf) · [早期复核](reviewed/referee.md) |
| 联合 Fisher 信息 | [Lean 矩阵定理](reviewed/lean/MA/Global.lean)给出 MA(1) 联合逆信息比的同阶上下界。谱零点处为 $Q^{3/5}$，完整极小极大风险比较仍待证明。 |
| 有限先验与完整风险 | [19 页修订稿](pending/finite-priors.pdf)给出单位阵中心、距离重数均衡时，达到任意固定风险比例所需的最小先验支撑数阶。推论 1.4 的两个极限来自本项目早期稿。[查新与复核范围](reviewed/README.md) |
| 信息预算与风险 | 在 $\log 2\le J\le n^2$ 内，定理 1.1 将三种预算下的最坏风险与同一局部高斯平移风险比较。信息量约束可延至 $0<J<\log 2$。第 4 节说明该预算范围可能只覆盖完整风险的一小部分。[早期推导](pending/information-curve.md) |
| 完整矩阵的估计风险 | [先验信息量判据](pending/information.md)限制了风险比发散的可能机制。任意重数表上的统一常数比较尚未证明。 |

## Lean 证明与复核

[本轮四项进展](reviewed/lean/Results.md) · [逐条核验表](reviewed/lean/claims.tsv) · [编译日志](reviewed/lean/logs)

[25 点图](reviewed/lean/Elimination/Certificate25.lean)和 [18 点图](reviewed/lean/Elimination/Certificate18.lean)的 Cholesky 最优性已通过内核核验。25 点图的最少填充方案至少需 759 次运算，全局最少为 742 次。[强正则图](reviewed/lean/Regular/ShortDimension.lean)的短初段维数定理也已通过。[三模型小样本分离定理](reviewed/lean/Measured/CounterTheorem.lean)已覆盖真实高斯积分和所有可测估计器。[矩阵球替换](reviewed/lean/Measured/Degree.md)已验证逐阶似然配对、给定张量条件的正向有限阶估计器及反向单阶能量界。两条统计替换引理仍为部分验证。

## 查新和修订

修订稿补引图 1 的六点尺来源，说明哪些结论来自早期稿，并补充矩阵比较和信息论方法的文献。三份查新针对[此前的 18 页稿](https://github.com/kanami-strinova/homometric-rulers/commit/d5e811b3fb239c0fa11626cfd52e4297dc112fad)，不能据此认定首创。一般风险比的对数缺口仍未解决。

## 下载与复现

当前合并稿随主分支更新。[有限先验资料包](reviewed/finite-priors.zip)包含修订稿、LaTeX 源码、中文导读、四份数学复核、三份查新报告、一份方法笔记和五套核验程序。在解压后的 finite-priors 目录中运行 `python -B verify.py` 即可核对文件与输出。

信息预算研究包括[定理草稿](pending/information-curve.md)、[三种方法的局限](pending/method-limits.md)和[验证程序](reviewed/information-curve-check.py)。

[三滞后论文源码与历史快照](https://github.com/kanami-strinova/homometric-rulers/releases/download/v19/homometric-complete.zip)中的 `paper-source/` 提供论文源码、验证程序和预期输出，`audits/` 收录独立 AI 审读及查新笔记。仅在需要旧稿时解开 `history.zip`，其中保留 v19 发布时的全部 557 个文件。独立论文和补充审读在原发布后加入，以该附件的上传时间为准。

[历史发布与公开时间](https://github.com/kanami-strinova/homometric-rulers/releases) · [复跑记录](reviewed/checks.txt) · [文件校验值](SHA256SUMS.txt)

主分支只维护一套按主题整理的成果。历史资料通过固定标签访问。已复核条目分别标明形式化范围、独立 AI 审读和有限计算的证据。其余证明按待验证处理。

YZsx · OpenAI Codex 深度参与推导、写作、代码和核查。研究草稿尚未经人类同行评审。
