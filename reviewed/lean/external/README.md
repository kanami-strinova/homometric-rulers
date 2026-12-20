# 计算证书如何接受核验

[25 点最终定理](../Elimination/Certificate25.lean)　[18 点最终定理](../Elimination/Certificate18.lean)　[全部内核检查记录](../logs/Elimination.txt)

## 检查内容

[原图](../Elimination/Block25.lean)及 [18 点图](../Elimination/SmallData.lean)以邻接掩码给定。每个消元子集 T 的三个候选标签分别对应 e、F、17e+F 的累计代价。对每个尚未消去的顶点 x，以当前度数 d 检查

```text
L(∅) = 0
L(T ∪ {x}) ≤ L(T) + f(d)
```

从空集逐步应用即得完整消元序列的下界。检查末端标签后，再用两条原图上的实际轨迹取等。表中间的数不必正好等于最优值。生成器即使给出错误结果，也必须满足正式定理中的全部条件才能得到证明。

[SliceMask](../Elimination/SliceMask.lean) 证明子集、低位索引及高位块之间的对应和跨块转移。[SliceGraph](../Elimination/SliceGraph.lean) 证明按掩码递推邻接关系等价于消元后的残余图，度数与存活邻居数相等。[SliceArithmetic](../Elimination/SliceArithmetic.lean) 证明逐位进位、乘法和比较。[SliceSound](../Elimination/SliceSound.lean) 把每个块的零错误掩码转换成 [Bellman](../Elimination/Bellman.lean) 不等式。

25 点图以高 6 位分 64 块，每块 2^19 个子集。Blocks0 至 Blocks7 每个模块含八块，均使用内核归约，覆盖 33,554,432 个状态的 419,430,400 条合法转移。18 点图只有一块，覆盖 262,144 个状态和 2,359,296 条合法转移。外部程序给出的相同最小值保留在 [costs.txt](costs.txt) 作对照。

## 数据与复现

labels.bin 和 short.bin 是未受信任的候选数表。仓库以 labels.bin.xz.0 和 labels.bin.xz.1 保存第一份表的压缩数据。复编脚本按编号拼接、解压和校验 SHA-256，在临时目录还原原始表。它们分别按三类标签、高位块、从低到高的二进制位平面排列。每个平面按子集低位索引小端打包。两个文件分别使用 7、11、12 位和 7、9、11 位。[LabelData](../Elimination/LabelData.lean) 和 [SmallData](../Elimination/SmallData.lean) 的读入代码只产生自然数字面量。声明和证书的逻辑依赖均受审计。内核核验不运行 C++。

要独立重建数据，可在此目录下运行以下 PowerShell 命令。两份文件写到当前目录，不影响 Elimination 下的原文件。

```powershell
g++ -std=c++20 -O3 -march=native generate.cpp -o generate.exe
Get-Content graphs.txt | ./generate.exe
Get-FileHash labels.bin,short.bin -Algorithm SHA256
```

本轮重建的散列与内核检查所用的两份输入完全一致。

```text
33bff95fc0fd39c9df4e40f8f57f8fbfa92018c4a44b8ea350facf1c76246d17  labels.bin
bd77ea36b969973c012f56a84238284f4c54afa4309bc35e01356a1c95fa898f  short.bin
```

反向测试 [CorruptTest](CorruptTest.lean) 将 25 点图子集 {0} 的 e 标签第 6 位翻转，增加 64。原标签文件没有改动。Lean 证明从空集消去顶点 0 时，错误掩码的第 0 位会亮起。该项为独立测试，不计入论文定理统计。测试时将文件复制到已复编 Elimination 的工作目录，在相同 LEAN_PATH 下运行 lean -DwarningAsError=true CorruptTest.lean。

复编命令见[本轮说明](../Results.md)。标准复编脚本会把数表复制到隔离工作目录，限制消元组并行作业数以减少内存占用。
