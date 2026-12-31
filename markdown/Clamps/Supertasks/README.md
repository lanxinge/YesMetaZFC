# 标准模型中的无穷反转

[晨间报告](Morning.zh.md) · [逐项指定长度的纸面推导](PrescribedNorms.zh.md) · [夹子的研究总纲](../README.md) · [标准 Lean 入口](../../../YesMetaZFC/Model/SetTheory/Supertasks.lean) · [逐个模块](../../../YesMetaZFC/Model/SetTheory/Supertasks/README.md)

这里固定普通自然数、实数时间与可数序列。核心问题是，有限阶段保证了什么，哪些保证可以原样带到极限。表中列出验证反转所需的关键检查。

| 例子 | 每一步成立 | 跨到无限时需要再检查 |
|---|---|---|
| 罗斯–利特尔伍德罐子 | 净增九只球 | 是否有一个固定编号始终留下 |
| 希尔伯特旅馆 | 每个房间都有住客 | 给定房间的住客编号是否逃出每个有限集合 |
| 雅布洛方程 | 前任意多条都可同时满足 | 对每个假句，能否固定真后继的搜索界 |
| 芝诺 | 每步还差一点 | 极限存在与终点检验是否连续是两个问题 |
| 汤姆孙灯 | 每步状态确定 | 轨迹是否收敛，起点能否连续移动，时钟如何取权重 |
| 公平抛币树 | 有限层均值恒定 | 大值是否能集中到概率趋零的事件上 |

## 从悖论到可以检验的问题

1. [一只球能藏下多少个无限问题](OneBall.zh.md) 从逐项期限的充要条件到解析非 Borel 的具体例子。只允许第十、百、千等轮次例外即可保留全部复杂度，每次提前一轮则日程唯一。
2. [同一开关日程，三种终点](Clocks.zh.md) 讨论罐子、灯与旅馆的直接对应，以及芝诺、变速时钟、平均值和路径的分离。
3. [计时、定向删减与恢复一条无限消息](Masks.zh.md) 研究哪些差异会互相抵消、可数次自适应测试的盲区，以及最少固定掩码数与星覆盖数的精确对应。
4. [哪些问题只要一张期限表](Trichotomy.zh.md) 证明不可逆的有限见证任务有闭集、可数闭并和解析集三种表示层次。
5. [只能修改预定轮次](Editing.zh.md) 给出任意基准日程的终态容量公式。只要清空与否有一次歧义，就能嵌入全部解析问题。
6. [一条真实历史可以模仿多少目标](Imitation.zh.md) 比较各目标自带时刻表和自由选择时刻的差异。即使所有日程有完全相同的永久球集合，在有正比例可选轮次时仍能编码二进制列。
7. [球号跟着时间放大时看见什么](Profiles.zh.md) 讨论全部子列分布、整列收敛的凹性及随机取球的极限。这一篇以纸面证明为主。

## 有限步骤可以把和集变得多复杂

[任意重排下的 Hilbert 空间和集](HilbertRange.zh.md) 研究 [2023 年综述](https://www.mdpi.com/2075-1680/12/8/760) 例 2 之后的 Borel 问题。[Lean 证明](../../../MathlibBridge/HilbertComplete.lean) 给出实 $\ell^2$ 中解析完全、非 Borel 的完整和集。局部二值级数、跨层一致性和整层方差控制都在文中给出。

[直线截面定理](Line.zh.md) 在三段限制下把隐藏坐标的极限预先全部固定为零。同一条直线上，逐坐标读法得到单位闭区间，范数读法可恰好得到任意解析子集。[Lean 总定理](../../../MathlibBridge/LineComplete.lean) 验证存在解析完全的完整和集。

## 用两个或三个区间读树

[两坐标圆弧判据](Arc.zh.md) 将可见坐标从四个降至两个。取任意解析集 $A$ 和包含它的闭集 $B$。可数坐标仍共用同一个排列，逐坐标极限在圆弧上恰能读出 $B$，统一范数极限恰能读出 $A$。固定一条例子就能使平面投影达到解析完全。[总定理](../../../MathlibBridge/PeakComplete.lean) 和[一般上界](../../../MathlibBridge/PeakRates.lean) 已在 Lean 中实现。

[三段与解析集](TreeReadout.zh.md) 给出一条取值于 $c_0$ 的级数。两段时只有零，三段时能否出现非零极限，恰好等价于给定的自然数树是否有无穷分支。还可将任意解析集读成极限前四个坐标对一条三次曲线的命中集。这里要求所有坐标在同一排列下按范数收敛，完整归约是纸面结果。

## 固定所有有限结果，只改变读出次序

[双信封与级数重排的统一例子](Tagged.zh.md) 使用一张固定的概率表。金额、每个带标签结果的概率、局部条件收益都相同。把这些原子按不同顺序列出，却能模拟所有项趋零的发散实级数在全体 $\Lambda$ 下的和集。见[通用性定理](../../../MathlibBridge/Tagged.lean)。

## 双信封和圣彼得堡悖论

[边界贡献与例外概率](Envelopes.zh.md) 给出每个固定金额的交换条件收益都为一，但每个有限截断的平均收益都为零的整数例子，并精确分类可实现的例外概率。[无限配对网络](EnvelopePaths.zh.md) 把所有分支压到一条严格上升的路径，给出能否同时实现各点最低收益的充要条件。两篇都区分了纸面推广和已验证声明。

## 同一条级数可以见到几种无限结果

[共同极限英文稿](../../../output/pdf/CommonLimits.pdf) · [TeX](CommonLimits.tex) · [四种读出要求](Products.zh.md) · [对偶的排列族](Dual.zh.md)

1. [保持收敛性的重排](Velleman.zh.md) 构造一条发散实级数，原序部分和的聚点集为 $[0,1]$。所有固定有限段数上界下可达的和取并仍只有 $0$。[实数形式化](../../../MathlibBridge/Velleman.lean) 直接使用有序前缀的极限。
2. [每一步都只有有限段](Growing.zh.md) 在同一例子上证明，任何预先指定且趋于无穷的段数上限都能得到全体实数。[一般跟踪定理](../../../MathlibBridge/Growing.lean) 同时适用于可数多条轨迹。
3. [精确区间数与稀疏检查](Lag.zh.md) 证明到达区间外的稳定值至少需要几段。纸面给出同时达界的构造，以及只在稀疏时刻检查时的完整区间。
4. [多少条观测能共用一个排列](CommonSums.zh.md) 给出[三分定理](../../../MathlibBridge/Bounding.lean)。最小失败族或者只有一个成员，或者有 $\mathfrak b$ 个成员，或者不存在失败族。[有限投影与共同子列](Products.zh.md) 进一步区分 $\mathfrak b$ 和 $\mathfrak d$ 的作用。
5. [限制能提前多久取项](Rearrangements.zh.md) 以另一种约束分类单点、两个方向的闭半直线及全体实数，讨论交错调和级数的阈值。
6. [两个和之间能否插值](Interpolation.zh.md) 给出按精度限制起伏次数时的充分条件，并指出一般证明还缺的单调性。

## 三个文献问题

| 问题 | 本地结果 | 独立短稿 |
|---|---|---|
| [Velleman 的重排问题](https://arxiv.org/abs/2507.20062) | [单点和集](Velleman.zh.md) 给出全体 $\Lambda$ 下的反例。主库、独立的实数版与 [复验程序](check_velleman.py) 均位于本分支 | [英文 PDF](../../../output/pdf/Velleman.pdf) · [TeX](Velleman.tex) |
| [Nies 报告第 9 页](https://www.birs.ca/cmo-workshops/2019/19w5064/files/Andre%20Nies%201.pdf#page=9) 的两种严格分离 | [下密度零端点](Gamma.zh.md) 同时给出 $\mathfrak d(0)=\mathfrak d(p)$ 和 $\mathfrak b(0)=\mathfrak b(p)$，其中 $0<p<1/2$。不推出可计算性对应题 | [英文 PDF](../../../output/pdf/DensityEndpoints.pdf) · [TeX](DensityEndpoints.tex) |
| [Klinga、Nowik、Wąsik 的问题 4.5](https://arxiv.org/pdf/2512.07711#page=10) | [上多孔性](UpperPorosity.zh.md) 在任意向下闭族上等价于一次统一重排后每个成员的连续段长度各自有界 | [英文 PDF](../../../output/pdf/UpperPorosity.pdf) · [TeX](UpperPorosity.tex) |

三组结论均有独立的 Lean 推导，作者优先权未确定。密度端点形式化核验有理阈值的指标族等价，实数阈值和基数算术在纸面转换。上多孔性采用原文定义 4.3 的二进制柱集形式。四篇 PDF 使用 [构建脚本](render_notes.py) 将 TeX 正文与页眉页脚合成。

## 有限清单完全相同，无限答案仍可分化

[同时覆盖的完整分类](GammaSpectrum.zh.md) 固定同一组可数参照列。即使见证族能处理所有有限目标组，哪些无穷组还能由一个成员共同处理，仍可精确指定为任意包含所有有限集的向下封闭族。最小代价为逐个覆盖数与指定族共尾数的最大值。

[按位置筛选的区间与零一分界](GammaWindow.zh.md) 固定起点时给出能改出的全部答案。允许选择起点时，只要可改位置足以改变一次下密度零判定，就能从同一序列上任意指定全部参照列的结果。位置权限的上下密度还不足以判定这一点。

文中逐项说明 Lean 核验范围与纸面推导。标准入口不依赖非标准模型。另行导入 [PairUrn](../../../YesMetaZFC/Model/SetTheory/Supertasks/PairUrn.lean) 可把奇数步边界接到[模型内部编号的分类](../Spectra.zh.md)。

## 重放检查

从分支根目录运行以下两条命令。第二条单独加载[公理审计](CheckAxioms.lean)，遍历标准入口实际引入的本专题定理，包括私有定理和自动生成的等式引理。只接受 `propext`、`Classical.choice`、`Quot.sound`，同时检查入口没有导入力迫或复宇宙应用。计数是声明数量，不等于独立研究结论数。

```powershell
lake --wfail build
lake env lean --trust=0 -DwarningAsError=true markdown/Clamps/Supertasks/CheckAxioms.lean
```
