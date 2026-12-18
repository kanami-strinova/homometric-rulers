# 同差采样与 Toeplitz 协方差估计

两把尺测得的每种距离出现次数完全相同，采样位置还能改变统计推断吗？

**[下载当前合并稿](https://github.com/kanami-strinova/homometric-rulers/archive/refs/heads/main.zip)** · **[有限先验论文（PDF）](pending/finite-priors.pdf)** · **[三滞后分离论文（PDF）](pending/three-lags.pdf)** · [研究摘要](reviewed/summary.md) · [已有验证或复核](reviewed/README.md) · [待验证与开放问题](pending/README.md)

| 核心成果 | 结论与证据 |
|---|---|
| 三滞后分离 | 任意两把非全等同差尺都能双向分离。计入主对角，最坏情形恰需三个滞后。[证明与最优常数](pending/three-lags.pdf) · [早期复核](reviewed/referee.md) |
| 联合 Fisher 信息 | [Lean 证明及边界](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/lean/README.md)覆盖 MA(1) 谱零点处的 $Q^{3/5}$ 下界。 |
| 有限先验与完整风险 | [独立论文](pending/finite-priors.pdf)给出均衡重数表在单位阵中心下、达到任意固定风险比例的最小支撑数阶。推论 1.4 给出任意完整同差尺风险比趋于 1 的两个充分条件。[源码、复核与验证包](reviewed/finite-priors.zip) |
| 信息预算与风险 | [一般比较及反例](pending/information-curve.md)给出 $0<J\le n^2$ 时的共同高斯基准。在一族完整尺上，达到固定比例最坏风险所需的新增信息达到 $d$ 阶。[有限支撑加强](pending/support.md) · [有限核查](reviewed/information-curve-check.txt) |
| 完整矩阵的估计风险 | [先验信息量判据](pending/information.md)限制了风险比发散的可能机制。一般情形的对数缺口仍然开放。 |

## 下载与复现

当前合并稿随主分支更新。[有限先验论文资料包](reviewed/finite-priors.zip)内有中文导读、LaTeX 源码、四份独立 AI 审查和五套程序。在解压后的 finite-priors 目录中运行 `python -B verify.py` 即可核对文件与输出。论文尚待人工审查。

信息预算研究包括[定理草稿](pending/information-curve.md)、[三种方法的局限](pending/method-limits.md)和[验证程序](reviewed/information-curve-check.py)。

[三滞后论文源码与历史快照](https://github.com/kanami-strinova/homometric-rulers/releases/download/v19/homometric-complete.zip)中的 `paper-source/` 提供论文源码、验证程序和预期输出，`audits/` 收录独立 AI 审读及查新笔记。仅在需要旧稿时解开 `history.zip`，其中保留 v19 发布时的全部 557 个文件。独立论文和补充审读在原发布后加入，以该附件的上传时间为准。

[历史发布与公开时间](https://github.com/kanami-strinova/homometric-rulers/releases) · [复跑记录](reviewed/checks.txt) · [文件校验值](SHA256SUMS.txt)

主分支只维护一套按主题整理的成果。历史资料通过固定标签访问。已复核条目分别标明形式化范围、独立 AI 审读和有限计算的证据。其余证明按待验证处理。

YZsx · OpenAI Codex 深度参与推导、写作、代码和核查。研究草稿尚未经人类同行评审。
