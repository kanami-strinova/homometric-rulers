# 同差采样与 Toeplitz 协方差估计

两套传感器测出的每种距离连出现次数都相同，能否互相替代？本仓库分别研究观测模拟、估计风险和计算验证。

| 从这里开始 | 收录范围 |
|---|---|
| [已有验证或复核](reviewed/README.md) | Lean 定理和验证范围、独立 AI 数学复核、精确枚举与有限测试 |
| [待验证与开放问题](pending/README.md) | 尚需核验的证明、依赖早期引理的新推导、未解的对数缺口 |
| [原始研究档案](archive/README.md) | 旧论文、源文件、代码、审查意见和日志，保留 v1 至 v18 的原目录 |
| [公开时间记录](https://github.com/kanami-strinova/homometric-rulers/releases) | 各次发布的 GitHub 服务器时间、标签和附件 |

**目前的主线。** [三滞后分离](archive/v18/direct-obstruction.md)给出两把非全等同差尺不能精确模拟对方观测的一般证明。[最优性例证](reviewed/prior-cone.md)说明，最坏情况下，区分两侧正定性需要计入主对角在内的三个滞后。完整矩阵平方误差之比是否会发散仍然开放。[新信息量判据](pending/information.md)限制了可能造成发散的先验。

**核验标识。** 形式化只覆盖明确列出的 Lean 命题。独立 AI 审读、有限计算与人类同行评审分别记载。其余证明按待验证处理，旧档案保留研究发生时的表述。

[本轮研究摘要](reviewed/summary.md) · [复跑记录](reviewed/checks.txt) · [文件校验值](SHA256SUMS.txt)

YZsx · OpenAI Codex 深度参与研究推导、程序、文献核对与写作。稿件为研究草案。

## English guide

[Reviewed claims and evidence](reviewed/README.md) · [Pending claims and open questions](pending/README.md) · [Original research archive](archive/README.md)

An obstruction to exact simulation of Gaussian data can coexist with comparable minimax risks for estimating a full matrix. Our notes distinguish these questions. The archive has the same Git tree as the public v18 snapshot. The original releases and their timestamps remain available.
