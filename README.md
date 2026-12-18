# 同差采样与 Toeplitz 协方差估计

两把尺测得的每种距离出现次数完全相同，采样位置还能改变统计推断吗？

**[研究摘要](reviewed/summary.md)** · [已有验证或复核](reviewed/README.md) · [待验证与开放问题](pending/README.md)

| 核心成果 | 结论与证据 |
|---|---|
| 三滞后分离 | [数学复核](reviewed/referee.md)和[最优性例证](reviewed/prior-cone.md)给出两把非全等同差尺的局部正定检验为何互不包含。最坏情况下需要三个滞后。 |
| 联合 Fisher 信息 | [Lean 证明及边界](https://github.com/kanami-strinova/homometric-rulers/blob/v18/v6/lean/README.md)覆盖 MA(1) 谱零点处的 $Q^{3/5}$ 下界。 |
| 完整矩阵的估计风险 | [先验信息量判据](pending/information.md)限制了风险比发散的可能机制。一般情形的对数缺口仍然开放。 |

## 下载与复现

[原始资料完整快照](https://github.com/kanami-strinova/homometric-rulers/archive/refs/tags/v19.zip) · [历史发布与公开时间](https://github.com/kanami-strinova/homometric-rulers/releases) · [复跑记录](reviewed/checks.txt) · [文件校验值](SHA256SUMS.txt)

主分支只维护一套按主题整理的成果。历史资料通过固定标签访问。已复核条目分别标明形式化范围、独立 AI 审读和有限计算的证据。其余证明按待验证处理。

YZsx · OpenAI Codex 深度参与推导、写作、代码和核查。研究草稿尚未经人类同行评审。
