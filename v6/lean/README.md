# MA(1) 谱零点处的联合 Fisher 信息比下界

无署名验证材料，2026-12-16。对应 [v5 增补稿](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v5) 中的 MA(1) **下界**，另有一个为极小极大推广保留等间隔滞后的定理。为了把存在性证明写进 Lean，本版固定了一组宽松的绝对常数。常数只用于大预算存在性，不能拿来预测实际需要的样本量或矩阵维数。

## 先看最终声明

[EndToEnd.lean](proofs/EndToEnd.lean) 最后两个定理的输入中没有布置、模板、掩码或逆矩阵存在性假设。

- `Lower.three_fifths` 给出与维度和预算无关的实常数 $Q_0\ge1,C>0$。每个整数维度 $d$ 和每个实预算 $Q_0\le Q\le d$ 都存在一个有序同差尺对，满足 $Q^3\le C(F_A/F_B)^5$。由于 $Q>0$，这等价于 $F_A/F_B\ge C^{-1/5}Q^{3/5}$。使用五次幂以避开实幂库。
- `Lower.joint_lower` 更强。若 $0\le\delta\le1$，$X\ge0$，$X^5\le Q$ 且 $\delta X^2\le1$，则存在尺对使 $X^3\le L F_A/F_B$。可取 $X=\min(Q^{1/5},\delta^{-1/2})$，零点时取第一项。两种相关系数符号共用同一尺对和逆信息对角线。
- [Progression.lean](proofs/Progression.lean) 的 `Lower.arithmetic_design` 对足够大的 $X$ 给出 $M\asymp X$、$p=100(6M+6)$、$pM^4\le d$ 和至少 $d/(Kp)$ 个正滞后 $h\le d/2$。这些 $h$ 都是 $p$ 的倍数，尺 A 上所有相关端点孤立，恰有 $M-2$ 对，单个信息对角元 $J_{hh}=M-2$。尺 B 同时满足 $pM^4 F_B\le C' d^2$。这一步把新统计证明需要的结构与原有信息比结论分开。

## 如何核对数学含义

| 入口 | 所检查的对象 |
|---|---|
| [DirectPair.Valid](proofs/DirectPair.lean) | 两尺都在整数区间 $[0,d-1]$ 且包含两端、涵盖全部滞后、每个普通整数距离的重数相同、两把尺的点数平方均不超过 $Qd$。 |
| [maCov](proofs/Covariance.lean) | 单位对角线，一阶非对角线为 $-(1-\delta)/2$。代入 $2-\delta$ 翻转符号。有限维压缩、正性与求逆分别见 LowerModel、Positive、Invert。 |
| [Gaussian.trace](proofs/GaussianScore.lean) 与 [Information](proofs/TransferInfo.lean) | $K$ 满足 $\Sigma K=I$，$Z$ 满足 $JZ=I$，其中 $J_{ij}=\tfrac12\operatorname{tr}(D_i K D_j K)$，$D_i$ 为距离 $i$ 的全部矩阵位置。实方阵的右逆唯一。$u_i=Z_{ii}$，方差坐标 0 一起估计。 |
| [total](proofs/Aggregation.lean) | $F=du_0+2\sum_{h=1}^{d-1}(d-h)u_h$。FisherPair 还明确要求分母正。 |
| [Fisher](proofs/Fisher.lean)、[Minimizer](proofs/Minimizer.lean) | 有限约束二次型的最优值可达，配对协方差核、得分系数和信息矩阵两种表示相容。 |
| [BudgetMask](proofs/BudgetMask.lean)、[Mask](proofs/Mask.lean)、[LowMask](proofs/LowMask.lean)、[Filler](proofs/Filler.lean) | 选取同一整数尺度，同时获得掩码、填充颜色和预算内的放置参数。 |
| [Blueprint](proofs/Blueprint.lean)、[PlanProof](proofs/PlanProof.lean)、[TileProof](proofs/TileProof.lean)、[AuxProof](proofs/AuxProof.lean) | 分别给出接口和三个存在性证明。包括整数取整、余相、直接和唯一性、短距离与末端覆盖。 |
| [Tracks](proofs/Tracks.lean)、[Bad](proofs/Bad.lean)、[Combine](proofs/Combine.lean)、[RawGrid](proofs/RawGrid.lean) | 分离各个副本，计数并排除辅助和同类差距，证明目标窗口没有额外点，合成 Sectors。 |
| [Assembly](proofs/Assembly.lean)、[Reduction](proofs/Reduction.lean)、[FullRange](proofs/FullRange.lean) | 得到足量孤立滞后、反射后的连续窗口和滤波方差界，再提升到全部足够大的实预算。`Pack.build` 已经证明 FullRange 中的 Build 条件。 |

## 复现

需要 Python 3.9 或更高版本、Lean 4.19.0，以及与之匹配的、已编译的 mathlib4 v4.19.0 和依赖包。解压后在本目录运行。外部安装请显式设置环境变量，例如在 PowerShell 中运行

```powershell
$env:LEAN_EXE = 'C:\path\to\lean-4.19.0\bin\lean.exe'
$env:MATHLIB4 = 'C:\path\to\mathlib4-4.19.0'
python -X utf8 verify.py
```

Linux/macOS 同样可设置这两个变量后运行 Python。若 Lean 已在 PATH 中，可用 `LEAN_EXE=lean`。MATHLIB4 指向含有 .lake/build/lib/lean 的项目根目录。原工作区使用既有的 Lean 及 mathlib 缓存，另含已编译的数学库依赖目录。显式指定 MATHLIB4 时忽略本机补充路径。分发包不携带外部工具链、编译缓存或安装脚本。

[verify.py](verify.py) 检查模块清单，在新建空目录中仅复制本项目 Lean 源码，分批编译，启用 `-DwarningAsError=true`，核对关键声明和公理白名单，并校验编译期间源文件未变化。[verification.txt](verification.txt) 记录源文件哈希与逐项检查。最终运行通过 51 个模块、253 个不同声明，最终定理只依赖 propext、Classical.choice、Quot.sound。统计的是明确执行公理检查的声明数，包含中间引理。复核原包完整性时应在重跑脚本前检查 SHA256SUMS.txt，重跑会覆盖 verification.txt。

## 边界

本项目从实高斯的标准迹公式和配对核开始，验证离散构造以及有限矩阵不等式。没有从概率测度重新推导高斯密度和 Wick 定理。包内也含原上界的若干引理，本文完整性声明仅指 MA(1) 联合信息比下界。谱隙部分、允许任意估计器的极小极大推广和论文中其他全部陈述没有因此获得端到端验证。
