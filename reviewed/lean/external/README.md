# 消元问题的补充核验

在 Lean 4.19.0 中使用原始掩码定义实际的无向图。下列文件位于 Elimination 目录，逐文件通过警告视作错误的编译检查。

* ReplayBlock.lean 与 Block25.lean 中的 Chol.Cert.parameters、witnesses、port_certificates 从原图逐步补边、消元，得到无环对称、最大度恰为 4、度数和 94。两条消元轨迹的弦补边数和 FLOPs 分别为 (104,759)、(105,742)，原图有 47 条边。两种轨迹都能把端口 0 或 11 置于首位，得到对应的 Port 证书。
* ForkTest.lean 与 ThreeConnected.lean 中的 Chol.Cert.connected 验证删去至多两个顶点后仍然连通。证书提供三个锚点。任意顶点到每个不同锚点有直接边，或有三条内点互斥的路径。至少一个锚点存活，每个存活顶点均可与它连通。
* Universal.lean 中的 Chol.Universal.ratio 对任意对称图和真实消元序 u、v，在 u 的填充数不多于 v 时证明 (r−1/2)F(u) ≤ n F(v)，其中 r²=2n。取正根得到原研究笔记的通用上界。
* Bellman.lean 与 Solver.lean 中的 Chol.Bellman.optimum 证明任意对称图、任意可加度成本的子集动态规划达到全局最优。Chol.Bellman.block_iff 严格证明原图的单块最优性等价于三个成本 e、F、17e+F 的最小值分别为 104、742、2527，其中 e 包含原边。

## 仍有缺口

上述三个整数的实际计算尚未由 Lean 内核执行。任意长链的接合、端口证书传递和参数计数也未全部形式化。不能声称 Lean 已证 759/742 为该实例的比值。18 点图只做外部计算。

## 外部复算

本目录的 independent.cpp 使用另一种递推。按数值从小到大深度优先访问掩码，每次把新消去顶点的邻点掩码并入邻点行，所有原始顶点的行均保留。对每个状态和每个可能的末点，直接读取该行在未消去集内的位数，利用的是 row_read 中证明的等式。该程序与原脚本的连通分量法不同，Lean 未验证 C++ 实现。编译并运行的命令如下。

~~~
g++ -std=c++20 -O3 -march=native independent.cpp -o independent.exe
Get-Content graphs.txt | ./independent.exe
~~~

原始输出见 costs.txt。
