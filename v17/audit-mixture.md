# v16 混合先验定理的独立复核

2026 年 12 月 18 日。核查 [v16 原文](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture.md) 及 [KL 推广](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v16/trial-mixture-kl.md)，提交版本 2e83a341f5a9d891866bc039aa247043a223ed57。此为 Codex 独立复算，未作人工同行评审、全链形式化验证或优先权判断。

**建议小修。** 未发现推翻平移上界、两种观测共同下界、选频、构造计数或 KL 推广的实质性错误。真实协方差上界需要该稿第 5 节式 (4) 的逐先验比较。以下仅检查参数代入和从有限先验取极限，不认证该比较的上游反演证明。第 7 节列出文字上应明确的事项。另见[推广及简化](mixture-entropy.md)。

## 1. 重新核对几何构造

以下 $j$ 为充分大的整数。记 $q=\lfloor(\log j)/20\rfloor,\ K=\lceil q^{5/2}\rceil,\ L=\log(2K)$。$d=j^8,\ n=\lceil j^{5/2}\rceil,\ \rho=j^3,\ U=\lfloor n\rho/L\rfloor,\ H=\lfloor d/(4U)\rfloor-1$。故
$$
 \frac{n\rho}{U}\sim L,\quad H\sim j^{5/2}L/4,\quad
 \frac{KU}{j^7}=O\left(\frac K{j^{3/2}L}\right),\quad
 \frac{K^2\lceil e^{12q}\rceil}{H}=O\left(\frac{K^2}{j^{19/10}L}\right).
$$
后两式都趋零。$K^{21}/H\to0,\ (\log H)/K^{13}\to0$。这些足够复用 [v13 粗尺](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v13/sparse-lift.md) 第 2 节及 [v15 两满块](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v15/bands.md) 第 2 节的构造。v15 单独要求 $\rho/j^3\to\infty$ 来考察若干失效判据，v16 没有使用这一结论。

**选频条件。** 已重查 [v11 的全系数引理](https://github.com/kanami-strinova/homometric-rulers/blob/v16/v11/all-coefficients.md)。记 $W_0=\lceil e^{12q}\rceil$。在 $W_0$ 点离散圆周上，对已揭示部分确定的 $f$，均匀随机 $b$ 和 $\ell=1,2$ 有
$$
 \mathbb E_b|\langle f e^{2\pi\mathrm i\ell kb/W_0}\rangle|^2
 \le 2\langle|f|^2\rangle/W_0.
$$
正交求和时每个 $\ell k\bmod W_0$ 有至多两个原像，不需要 $W_0$ 是素数。截断使六个检查函数绝对值均不超过 $e^{2q}$，单步条件失败概率至多 $12q^{12}e^{4q}/W_0\le e^{-7q}$。长度 $i$ 的索引、系数、网格权重的前缀数不超过 $q^{14i}$，选失败位置再用逐步条件概率，超过 $4i\log q/q$ 次失败的所有前缀概率合计至多 $\sum_i (2q^{-14})^i$。这一步先对所有前缀并集，才可使用按绝对值排序的整向量选择权重。失败项绝对值和的相对损失至多 $4\log q(1+\sqrt{K/q})/q=o(1)$。网格权重向零取整损失至多 $Kq^{-5}=o(1)$，权重平方和至多 $q/16$，成功步删除前二阶矩至多 $(1+2Kq^{-6})e^{q/16}\le e^{q/8}$。因而累计被删除分数至多 $K^2e^{-7q/8}$，与累计误差 $2Kq^{-6}$ 一同为 $o(1)$。余弦平方分解给每步正贡献至少 $\lambda_i y_i/5$，总贡献至少常数倍 $A_q(y)$。最后的向量离散化统一误差为 $O((K+q+\sqrt{qK})q^{-5})$。这些界允许同一组频率处理所有实向量。

**粗尺与低位。** 以 $e_i=\lfloor2H/3\rfloor+16K^2 b_i$ 和 $x=\lfloor H/4\rfloor$，禁用粗差为 $e_i,e_i+1$。首尾强制各 $K^{20}$ 点，除特殊点 $x,x+e_i,x+e_i+1$ 外还有中央一段普通点。额外禁止全部 $H-1-v$，其中 $e_i-3\le v\le e_i+2$。度数不超过 $4K$，保留无已选邻点的独立标记点。非禁差 $v$ 在 $H-v\le K^{20}$ 时全部候选均由首尾保证。否则，$H-v<H/40$ 时两端近首尾不被特殊点或其邻域删除，较大时删除 $O(K^{21})=o(H)$ 个候选。剩余期望至少 $c(H-v)/K^2$，改一标记至多影响 $O(K)$ 个候选，相关标记数 $O(K(H-v))$。有界差分与并集给失败概率至多 $H\exp(-cK^{13})=o(1)$。中间强制段可在最后另加，不触发禁边。

普通低位尺 $R$ 用 $O(\sqrt U)$ 个点的完备骨架与概率 $1/(40j)$ 的独立标记并成。由于 $j/\sqrt U\to0$，点数可同时在 $[cU/j,U/(10j)]$ 内。每个正差可取至少一半点对互不交，故 $U-b\ge Cj^2\log d$ 时所有 $m_b(R)\gtrsim(U-b)/j^2$ 同时有正概率。其余用完备性，倒数和 $O(j^2\log d)$。总点数 $p$ 的下界由中央普通段给出，上界
$$
 p\le 3[HU/(10j)+(2K+4)U+\rho]\le(3/40+o(1))j^7.
$$

**进位核查。** 普通块的基点局部位置是 $4R$，首块放满，末块从 $4U(H-1)$ 开始，最后一个规则格点移至 $d-4$。当 $j$ 奇数时 $d\equiv1\bmod4$，正是最后格点右移一单位。尾部跨度小于 $12U-4$，禁用起点排除了进入指定带的其他代表。两个掩码均有差零三次和 $\pm1,\pm2,\pm3$ 各一次。两相邻的指定右块必须放满，这使每个 $b\in[0,U]$ 与每个左端低位 $u\in[0,\rho-1]$ 对应唯一右端 $b+u\in[0,2U-1]$。带内四的倍数重数为 $3\rho$，其他为 $2\rho$，端点无截断。带首各代表左端在 $(1/4+o(1))d$，反射后在 $(1/12+o(1))d$，故非镜像。

带外写 $s=4(Uv+b)+r'$。在普通粗差上用普通低差 $b$。当 $v=e_i+1$ 越过带尾时，改用 $v+1$ 和 $b-U$。若 $b=0,r'>0$，必须改为 $1-U$ 和掩码差 $r'-4$。变换对每个新组合的复用次数有绝对上界。末段与首块配对的重数至少按从 $U$ 降至 1 的阶梯变化，最后至多 7 个距离用末点和掩码补齐。于是 $S_0\lesssim K^2j^2\log^2 d+\log U$，乘 $\log d/n$ 后为 $o(1/L)$。

## 2. 平移上界的独立推导

令 $Y_t=\sqrt t X+g$，$t\in[n/(2\sigma^2),n/\sigma^2]$，$c_s=(2-\mathbf1_{s=0})m_s$，$w_s=(d-s)/m_s$。归一化向量平方损失权重恰为 $w_s$。已知标签先固定其值，则 $X$ 对数凹。后验两独立复制的半差除以 $\sqrt{c_s}$ 得 $Z_s$，故贝叶斯风险为 $2\mathbb E\|T(Z)\|_F^2$。后验协方差界可直接由
$$
 L(y)=\int e^{-\|y-\sqrt t x\|^2/2}\,P(dx),\qquad
 \nabla^2\log L(y)=t\operatorname{Cov}(X\mid y)-I\preceq0
$$
得到。这里 $L$ 对数凹用 [Prékopa 边缘定理](https://arxiv.org/pdf/1404.5886#page=13)，在先验仿射支撑上积分即可。无需假定密度在全空间处处正。每个 $X'-Y_t/\sqrt t$ 无条件具有 $N(0,I/t)$ 分布，对单个实线性形式用并集即得半差的无条件高斯尺度尾界。不能据此宣称给定 $y$ 后残差是高斯向量。

**取出带内坐标。** 置 $C_0=4U\lfloor2H/3\rfloor$，载波间距 $H'=64UK^2$。以单位复指数向量测试 Toeplitz 半差得到系数 $(1-s/d)Z_s$ 的正频部分。用 $V_B=2F_{2B}-F_B$，$B=\lfloor d/8\rfloor$，中心移至 $\lfloor 2d/3\rfloor$ 滤波，再将频率平移 $-C_0$。零频与负频消失，指定频带乘子为一。带外项 $N$ 用 $8d$ 点插值，上确界至多网格最大值三倍，故 $\mathbb E\|N\|_\infty^2\lesssim_\sigma S_0\log d/n$。去掉带外项后再在 $\theta+(x+2\pi\ell)/H'$ 处乘 $V_{4U}((x+2\pi\ell)/H')$ 平均。因 $0\le b\le4U, |s'|<8U$，整除 $H'\mid b+s'$ 当且仅当 $s'=-b$。于是精确得到 $\sum_i e^{\mathrm i b_i x}z_i$，含端点 $b=0,4U$。对 $x,-x$ 平均，实部和虚部各用一次选频引理，得到 $A_q(v)\le C M$，其中 $M=1+\|N\|_\infty$。

**排序可简化。** 对每一 $v_i$，条件律是对称对数凹一维分布。若 $a_i=\mathbb E_y|v_i|$ 非零，尾概率由在 $2a_i$ 的 Markov 界和半轴上的对数凹性得到 $\Pr_y(|v_i|>s)\le 2^{-s/(2a_i)}$ 对 $s\ge2a_i$ 成立。因此 $\mathbb E_y v_i^2\le C a_i^2$。由后验协方差，上界 $\max_i a_i\lesssim\sqrt{U/(t\rho)}\lesssim_\sigma L^{-1/2}$。定义范数
$$
 D_q(v)=\sup_{\|u\|_\infty\le1,\ \|u\|_2\le\sqrt q}\langle u,v\rangle.
$$
有 $D_q\le A_q\le2D_q$。前者由分段 Cauchy 得到。对后者，前 $q$ 项以符号向量达到。若尾部最大值不超过尾二范数除以 $\sqrt q$，用尾部归一化方向达到第二项，否则第一项已支配第二项。因而 $A_q(a)\le2\mathbb E_y A_q(v)$。这是原稿 $K_q$ 论证的等价替代。于是
$$
 \sum_i\mathbb E_y v_i^2\lesssim
 \|a\|_\infty A_q(a)+A_q(a)^2/q
 \lesssim_\sigma L^{-1/2}\mathbb E_y M+q^{-1}\mathbb E_y M^2.
$$
对数据和角度积分，Parseval 及全带 $1-s/d\ge1/4$ 给带内风险 $O_\sigma(d/\sqrt L)$，带外直接估计至多 $C_\sigma d S_0/n$。

## 3. 未知标签

令 $u_s(t)$ 和 $u_s^+(t)$ 是不知道、知道 $W$ 的第 $s$ 坐标 MMSE。由 [Guo、Shamai、Verdú 向量 I-MMSE 定理](https://arxiv.org/abs/cs/0412108)及 $W-X-Y_t$，取 $t_0=n/\sigma^2$ 便有
$$
 \int_{t_0/2}^{t_0}\sum_s(u_s(t)-u_s^+(t))\,dt
 \le 2 I(X;W)\le2h.
$$
连续标签时也先逐条件积分，再取平均。各坐标的误差差非负。$u_s(t)$ 非增即可得到带内加权损失
$$
 \sum_{s\in D}w_s u_s(t_0)
 \le \frac2{t_0}\int_{t_0/2}^{t_0}\sum_{s\in D}w_s u_s^+(t)\,dt
 +\frac{4h} {t_0}\max_{s\in D} w_s .
$$
不要求误差差本身非增。最大带内权重至多 $d/(2\rho)$，因而中间区间积分只付一次 $O_\sigma(dh/(n\rho))$。所有常数对同一固定 $\sigma$ 下的 $j,h$ 一致。中心估计再给 $d$。

## 4. 非对数凹分量的 KL 扰动

令真实和参考后验分别为 $\mu,\nu$。对数凹参考在高斯平移后具有模量 $t$ 的强对数凹性。若 $p$ 是参考后验在其仿射支撑中的密度，强凸性在中点给出
$$
 p((x+y)/2)\ge\sqrt{p(x)p(y)}\exp(t\|x-y\|^2/8).
$$
取 $f(x)-g(y)\le t\|x-y\|^2/4$，应用 Prékopa–Leindler，得到 $\log\int e^f d\nu\le-\log\int e^{-g}d\nu\le\int g d\nu$。熵变分和运输对偶给 $W_2^2(\mu,\nu)\le4D(\mu\Vert\nu)/t$，常数正确。有限平均条件 KL 保证真实后验几乎处处绝对连续于参考后验。链式法则给平均后验 KL 至多先验的条件 KL。

固定 $(w,y)$ 取最优耦合，独立复制后做半差，半差之差的平方均值至多 $W_2^2/2$。记实部实际和参考分别为 $v_i,v_i'$，$e_i^2=\mathbb E_{w,y}|v_i-v_i'|^2$。令 $a_i=\mathbb E_{w,y}|v_i|$，则
$$
 \|\ v_i\ \|_{L^2(w,y)}\le e_i+C\mathbb E_{w,y}|v_i'|\le C'(e_i+a_i).
$$
这里 $L^2(w,y)$ 指固定条件下的二阶矩范数。$e_i\ge a_i/2$ 的指标只需 $O(e_i^2)$，其余 $a_i\le2\mathbb E_{w,y}|v_i'|\lesssim_\sigma1/\sqrt L$。用第 2 节排序法只在后一子集上操作，$M$ 保留真实样本的带外项。虚部同理。对角度积分后两部分额外平方误差之和至多
$$
 \sum_{s\in D}\mathbb E_{w,y}|V_s-V_s'|^2/(2m_s)
 \le C D(\mu\Vert\nu)/(t\rho),
$$
其中 $V,V'$ 是归一化坐标的半差。重要的是这里先积分角度再取 $w,y$ 的平均，避免多付一个频带长度，也无需耦合对参数联合可测。配合第 3 节即得 KL 推广。

## 5. 两种实验下的共同下界

令 $J=\lfloor(U-1)/2\rfloor$。用 v16 第 6 节的非负实偶 Fejér 窗口，各行和至多 $1/2$，因为所选 $\pm\ell$ 模 $U$ 各不相同。正带中心 $h_i$ 附近的位移系数为
$$
  t_{h_i+s}(\gamma)=\frac{\lambda}U(1-|s|/U)_+
       \sum_{\ell=1}^J\gamma_{\ell i}\cos(2\pi\ell s/U),\quad |s|<U.
$$
只取 $s=-\lfloor U/2\rfloor,\ldots,\lceil U/2\rceil-1$。余弦列互相正交，平方和 $U/2$，乘子至少 $1/2$，加上带内目标权重至少 $d/2$，得全表平方距离下界 $d\lambda^2/(16U)$ 乘编码平方距离。该界对任意实表成立，所以正交投影后取逆，对连续编码也成立，不能把窗口误看作相互独立的观测。

只改一格 $\Delta$，归一化向量差和观测协方差差的平方范数相同，均至多 $12\rho\lambda^2\Delta^2/U$。真实协方差两端点谱下界为 $3/4$，用 $-\log\det$ 的二阶展开，KL 至多 $16n\rho\lambda^2\Delta^2/(3U)$。平移实验 KL 至多 $6n\rho\lambda^2\Delta^2/(\sigma^2 U)$。

* 对一个分量，置 $k=\lceil\sqrt L\rceil$，用前 $k$ 列独立均匀连续编码，$\lambda=c/k$。给出其余格子和该格小数部分后，除零测端点外有相差一的两个等概率候选。KL 至多常数乘 $c^2 L/k^2$，选 $c$ 小使总变差至多 $1/2$，则每格均方误差至少 $1/16$。累加 $Jk$ 格得到 $\gtrsim d/\sqrt L$。
* 对混合项，取 $m=\min(J,\lfloor h/\log K\rfloor)$ 行，每行独立均匀随机选一列置一，$\lambda=c$。删除目标行的参考分布仍合法。给出其余行后，相对该参考的 KL 上界为 $O_\sigma(c^2 L)$，故该行条件互信息亦然。Fano 给出固定正错误率。不同列单位向量相距 $\sqrt2$，每行最近点误判损失至少 $1/2$。得到 $\gtrsim dm/U$。当 $h\ge\log K$ 时，$\lfloor h/\log K\rfloor\ge h/(2\log K)$ 且 $J\asymp U$，其余 $h$ 已被首项覆盖。

两先验可分开取上确界。在限制分量数 $N$ 的版本，$K^m\le N$。连续标签版和 KL 版都包含这些有限标签。非限制贝叶斯风险和极小极大风险通过取 $m=J$ 和中心规则双向夹紧，无需交换上确界与下确界。

## 6. 真实协方差上界的接口

$v16$ 第 5 节的 $w'_s$ 在带内等于 $w_s$，上下界 $d/(12\rho),d/\rho$ 正确，且 $\sum_{s\notin D}\|V_s^2\|_{\rm op}\le 4S_0=o(n)$。有限先验过渡可直接用全变差连续性与有界估计规则。设 $X^{(k)}$ 为文中有限逼近，真值几乎处处正定且 $X^{(k)}\to X$。两模型的样本分布对该序列均按全变差连续。先将输出投影至同一有界球，线性目标连续，故对全部决策的期望损失差有共同的趋零上界。对任意先验保留 $O(d(4dn)^{-4})$ 后再取极限。逼近不必保持标签限制。这里只审查 (4) 在上下文中的使用，依赖另一份独立报告审核其反演链。

## 7. 建议修改与复现

1. 主稿宜明示一般标签的条件律仍要求几乎处处对数凹，标签和观测在给定 $X$ 时条件独立。若只限制 $I(X;W)$ 而丢掉条件律要求，取常量 $W$ 对所有先验都允许 $h=0$，直接与定理矛盾。
2. 式 (4) 中应改成“存在仅依赖比较引理固定常数的 $\sigma_*$，对所有 $j$ 充分大、所有实现和先验同时成立”。逐先验选 $\sigma_*$ 不保证一致常数。原文给出的 $\Gamma=12$ 正是为此。第 6 节投影前应说明对总矩阵输出先减去 $I_d$。
3. 结果涉及同一设计在不同先验类别下的最坏贝叶斯风险。这里没有得到任意两把同差尺的真实极小极大风险比发散，也没有证明 $j$ 较小时数值差距显著。
4. [独立脚本](audit-mixture-check.py)在 Python 3 和 NumPy 运行。使用不同于 v15 的小型计数构造、整数位集自相关，796 对非镜像尺的 3,901,786 个非负滞后和 42,776 个带内重数均通过。$U=3,\ldots,35$ 的截窗及提取核检验，最小 $8U$ 倍限制 Gram 特征值为 1，最大提取误差约 $4.34\times10^{-12}$。附证的熵等式用 200 个分段常数实例检验，残差小于 $9\times10^{-16}$。缩小尺寸只检验代数及进位，不代替渐近证明。
5. 脚本依赖 Python 3.10 或更高版本、NumPy 和 SciPy。附证第 1 节另验了 64 个三行字串对应的 4,096 个有序内分点，全部互异。以每坐标半宽 0.15 的盒代替球，400 个对角高斯参考律的概率平方根和最大约 0.99999943。这里盒子的有序内分集仍因坐标分离而互不相交。
