# 合稿参考文献与 MSC2020 核验

补丁见 [ref_patch.tex](ref_patch.tex)。前一块放在摘要之后、普通关键词之前。其余条目按作者姓氏插入文末，保留现稿的引用键。新增的 haight 和 turmonmiller 只在正文实际引用时收入。

## 附件所列四项

1. **allpass**　Andrews、Davis、Breidt 的论文已刊于 *The Annals of Statistics* 35(2), 844–869，年份为 2007。2006 年 9 月 7 日是旧稿日期。[期刊 DOI](https://doi.org/10.1214/009053606000001316) 与 [作者存档中的刊载信息](https://arxiv.org/abs/0708.1929) 一致。
2. **banakh**　期刊为 *Journal of Algebra and Its Applications* 18(5)，2019 年 5 月。1950081 是文章编号。[出版记录](https://doi.org/10.1142/S0219498819500816) 和 [Crossref 元数据](https://api.crossref.org/works/10.1142/S0219498819500816) 给出作者名 Taras O. Banakh 和 Volodymyr M. Gavrylkiv。补丁按此补上中间名首字母。[2017 年预印本](https://arxiv.org/abs/1702.02631) 的署名略短。
3. **nathanson**　按书章著录。剑桥大学出版社 2018 年出版的 *Connections in Discrete Mathematics* 第 10 章，页码 173–186，编者为 Steve Butler、Joshua Cooper 和 Glenn Hurlbert。使用[书章 DOI](https://doi.org/10.1017/9781316650295.011)，[出版方页面](https://www.cambridge.org/core/books/abs/connections-in-discrete-mathematics/haightruzsa-method-for-sets-with-more-differences-than-multiple-sums/B0A4BD461BE7D1D0883E6A5490F7BA6F) 可核对章节和页码。
4. **turmon**　保留技术报告。作者的[文献目录](https://www.turmon.org/papers.html) 将报告与合著论文分别列出。[报告首页](https://www.turmon.org/Papers/cov-est-crlb.pdf) 给出单一作者、Cornell University 的 School of Electrical Engineering、Ithaca 和 1994 年 6 月，未见报告编号。另以 **turmonmiller** 收录[两人合著的期刊论文](https://doi.org/10.1109/78.295210)，*IEEE Transactions on Signal Processing* 42(5), 1074–1086，1994 年 5 月。按[期刊论文扫描件](https://www.turmon.org/Papers/ieee-sp.pdf) 与 DOI 元数据使用涉及 complex sinusoids 的正式题名，避免沿用作者目录中较长的另一表述。该文可以支持复高斯信号的极大似然估计与 Cramér–Rao 界比较。

## Ruzsa 和差集史料

**ruzsa**　[Ruzsa 的原始记录](https://arxiv.org/abs/1601.04146) 题名为 *More differences than multiple sums*，2016 年 1 月 16 日提交。[Nathanson 书章的参考文献第 9 项](https://doi.org/10.1017/9781316650295.011) 亦按该预印本著录。此次按准确题名核验未确认正式刊载版本，故保留 arXiv 标识。另补列 [Haight 1973 年原文](https://doi.org/10.1112/S0025579300003685)，*Mathematika* 20(1), 109–118。两者支持满差集与小和集的研究背景，合稿所需的差基规模、和集占比和进位控制仍由文内构造证明。

## MSC2020

[MSC2020 使用说明第 3 页](https://msc2020.de/MSC_2020.pdf#page=3) 以及 [MathSciNet 使用说明](https://mathscinet.ams.org/mathscinet/msc/useMSC.html) 解释了 MR 和 zbMATH 索引中每项采用单一主分类的惯例。补丁沿用附件给出的四个有效代码，将 62H12 改列次分类。具体投稿期刊可另有版式约定。

| 级别 | 代码 | 对应内容 |
|---|---|---|
| 主 | 62M10 | 时间序列及自相关估计 |
| 次 | 62H12 | 多元分析中的估计 |
| 次 | 05B10 | 差集的组合性质 |
| 次 | 62B10 | 信息论问题的统计方面 |

分类依据为 [MSC2020 完整表](https://msc2020.de/MSC_2020.pdf) 中的 05B、62B、62H 和 62M。LaTeX 片段使用随稿 imsart.sty 提供的 MSC2020 类和 kwdgroup 分组命令。
