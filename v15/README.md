# v15 · 同差采样的极小极大风险比较

YZsx · [GitHub v15](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v15) · [SHA-256](SHA256SUMS.txt)

2026 年 12 月 17 日。[上一版 v14](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v14) 于北京时间 18:45:34 发布。本目录的研究增量随 v15 公开。推导、文献核对和分项审查由 Codex 完成，尚无外部同行评审或端到端形式化验证。

## 先读哪些结论

1. [全样本比较](global.md) 给出模型、两个方向的样本量条件及全样本推论。固定正半径时，对任意完整同差尺，只要点数 $p=O(d^{4/5})$，两者最优风险的比值在所有样本量上一致有界。对应预算 $p^2\le Qd$ 下的充分范围是 $Q=O(d^{3/5})$。这个预算指数与谱零点问题的风险增长指数含义不同。没有证明这个范围最优。
2. [有限次移动中心](global-A-iterated.md) 加强了上文第 4 节的正向结论。对固定 $K$ 和 $0<\varepsilon<1$，当 $d\le Kn^{3-\varepsilon}$，可对所有尺用同一高斯平移问题的最优风险控制原风险，另加可吸收的余项。初稿标记待复核的部分已有[独立复算](audit-iterated.md)，复算所依赖的上游结果见该文首段。
3. [逆向谱判据](trimmed.md) 给出删去低重数后可用的充分条件。[检验点与反例必要条件](window.md) 合并两个方向，专门考察 $d=j^8,\ p\le j^7,\ n=j^3,\ a=0,\ r=1$。两步迭代已覆盖所有分子尺。若风险比达到对数量级，分母尺必须在 $j^3\log j$ 与 $j^4/\log j$ 之间的重数区间内同时满足点数、邻点数与不同距离数的下界，区间端点允许固定常数倍。满足这些计数条件能否导致发散仍然未知。
4. [大重数频带](bands.md) 和 [增长重数例子](growing-example.md) 展示不同充分条件的边界。第一族即使超出两条判据，同一张表的所有实现仍有同阶风险。该文的逐距离预算 $G$ 与主稿的高斯平移风险 $\mathcal G_\sigma$ 是不同对象。

## 证明和审查索引

- 基线为 [v14 主定理](https://github.com/kanami-strinova/homometric-rulers/blob/v14/v14/main.md)，核查分为[正向](audit-forward.md)与[逆向](audit-backward.md)。
- [分拆截断](shape.md) 依赖 [Schur 支撑](schur-support.md) 和 [核计算](schur-kernel.md)。另见[分拆核查](audit-shape.md)、[小半径矩阵比较](matrix-ball.md)和[混合导数](shape-mixed.md)。
- [正向复算](audit-global-A.md) 和 [逆向复算](audit-global-B.md) 分别检查全样本推论的两个方向。正向迭代的后续复算另列于上文。
- [子尺判据](criterion.md) 有[配套核查](audit-criterion.md)。[混合转移](forward-hybrid.md) 和 [分组尝试](split-options.md) 记录中间路线。遇到阶段性的未解决标记，以后续专门稿件为准。
- [v14 文献对照](literature.md) 与 [分拆方法查新](literature-shape.md) 划分已有工具和可能的新贡献。文献对照中的补充推导独立于主推论。查新没有排除所有相关工作，尤其最新的迭代和窗口结论仍需专项查新。

## 有限验证

使用 Python 3 和 NumPy，在本目录依次运行七个名称以 check- 开头的脚本，输出见 [checks.txt](checks.txt)。核查范围包括整数分拆、混合导数、中心递推、行列分割、两个构造的缩小实例和距离重数。有限核查无法覆盖渐近常数、全部整函数极限或一般尺的逆向比较。

压缩包内的 SHA256SUMS.txt 逐项列出校验值。包中引用旧稿的路径已改为指向 GitHub v14 标签的链接，独立复核文档所记哈希前缀对应复核当时的原始文件。
