# 同差尺的对数缺口 · 2026 年 12 月 17 日

**YZsx · v11** · [GitHub Release](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v11) · [SHA-256](SHA256SUMS.txt)

This research draft gives a four-regime law for a constructed family. The coordinatewise proxy can lose a full logarithmic factor while optimal risks within these classes stay comparable. The general homometric risk-ratio problem remains open. OpenAI Codex developed the proofs and text. Independent human review and formal verification are pending.

**研究结论**　一般风险比的对数缺口仍然开放。在一个扩大的预算范围内可以去掉对数。另有一族完整同差类给出四段相配的上下界，说明即便粗略的单尺公式高估整整一个对数因子，两把尺之间的真实风险比仍可以保持有界。

本目录由 OpenAI Codex 推导、撰写并作内部复核。有限计算只检查指定的代数关系。没有独立人类同行评审、端到端形式化证明或完整的优先权核查。

## 先读什么

1. [五页独立中文稿](output/pdf/four-regimes.pdf) 与 [TeX 源文件](four-regimes.tex) 给出一个特定同差类的完整四段风险。模型、造尺、加权频率引理、直接可行估计量、稀疏检验与符号下界都在文内。以此稿为准。可用 XeLaTeX 或 Tectonic 编译。无外部图件。
2. [一般界、已解决的参数区间和未解决的示例](phase.md) 是最直接针对原问题的研究记录。标准化谱下界固定为正时，若 $p=O((d/r)^{2/3})$，对全部样本数及所有同差完整尺给出常数比较。只需 [满秩推导](transfer/full_rank.md) 和 v10 的小样本界。更细的随 $n$ 变化的界用到 [随机子尺](transfer/thinning.md)。
3. [三块及多块比较](joint.md) 说明在两侧都用样本协方差的中心进行标准化，能排除 [一侧线性方法的障碍例](geometry/obstruction.md)。另见 [多步差分和配对](geometry/pairing.md)、[后验分块重组](lower/recombination.md) 和 [转移证明目录](transfer/README.md)。

## 为什么有多份推导

[近对数例](lower/budget-gap.md) 用无短关系频率。[完整对数例](full-log.md) 用随机频率和截断熵，取 $d=12B^6$。[第二种截断核查](lower/full-log-reduction.md) 改用二阶矩。[对所有系数的加强](all-coefficients.md) 允许系数集中，进而得到 [四段风险的另一条上界证明](lower/four-regimes.md)，这里和五页稿取更短的 $d=12BK^{12}$。不能混用两个维数。四段稿的上界使用后验差，五页稿直接给出估计量，两者可互相检验。不同文件中的局部字母有不同定义。

## 核验

- [四段稿核查](check_four.py) 与 [输出](check_four.txt) 检查加权更新、离散插值和因子结构。缩小的截断门槛用于压力测试，不代表原命题的渐近参数。
- [联合度量与原频率核查](check.py) 与 [输出](checks.txt) 覆盖 2545 组矩阵比较、Parseval 等式和权重递推。没有直接计算极小极大风险。
- [转移核查](transfer/verification.txt) 与 [差分核查](geometry/verification.txt) 各有同目录脚本。另有 [矩展开核查](lower/moments.py)。

五页稿可独立阅读。研究记录还引用本仓库的 v7 至 v10 和随附的后验差背景材料。公开基线为 [GitHub v10](https://github.com/kanami-strinova/homometric-rulers/tree/v10)。
