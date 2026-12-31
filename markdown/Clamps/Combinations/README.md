# 力迫的组合实验

[81 页合订本](../../../output/pdf/CombinedForcing.zh.pdf) · [中文导读](Guide.zh.md) · [上一辑](../Forcing/README.md) · [研究总纲](../ResearchProgram.zh.md)

2026 年 12 月 27 日。本辑为纸面研究稿，尚无独立审稿或完整的首创性核查。下表按合订本的物理页码索引，各篇内部独立编号。

| 页码 | 研究稿与源码 | 优先核对 |
|---|---|---|
| 2–6 | [中文导读](Guide.zh.md) | 组合实验的变化量和适用范围 |
| 7–21 | [同一棵类树，增加一种观察之后](ClassHorizons.zh.md) | 第 12–15 页，给观察者多一层类记录，原树的稠密子树变为序数初段坍塌 |
| 22–35 | [非平稳支撑与中间模型](../../../output/pdf/NonstationarySupports.pdf) · [TeX](NonstationarySupports.tex) | 第 26–30 页，有限翻转、全二阶理解、重新选取、对角并和非单生成 |
| 36–51 | [相干树上的分支与特殊化](../../../output/pdf/CoherentTrees.pdf) · [TeX](CoherentTrees.tex) | 第 44–46 页，后续保基数力迫能否加分支。第 49 页，五种状态 |
| 52–67 | [俱乐部与独立特殊化](../../../output/pdf/ClubTests.pdf) · [TeX](ClubTests.tex) | 第 54–56 页，在 CH 下构造两两远的树族。第 64–67 页，支撑和旧平稳集 |
| 68–81 | [两条共尾序列可以读出什么](../../../output/pdf/CofinalReadings.pdf) · [TeX](CofinalReadings.tex) | 第 71–75 页，块长编码与 Namba 平方。第 76–79 页，单份力迫的边界 |

## 续篇　干预读表以后，还能看见什么

以下为合订本之后的纸面工作，未计入上面的页码。原五篇的[纸面审查和文献先例](Review.zh.md)单列。下列续篇没有做 Lean 形式化或新颖性核查。

**先读[干预区域与类选择](InterventionRegions.zh.md)。** 固定一个读表，每个控制位都能决定一片区域读左还是读右。只问这些区域在任意晚的时候能否再被少量区域覆盖，就能区分三种选择和生成现象。第 5 节列出三组例子。

| 想看什么 | 纸面推导 |
|---|---|
| 一次干预如何交换此后所有读数 | [前史换边](SwitchingRows.zh.md) · [恢复全枝所需的份数](MultipleReadings.zh.md) |
| 把稳定性当作筛选条件，能否单独读每行却不能合并 | [每行一个控制位](StableRows.zh.md) |
| 限制一个观察者能否任意混合坐标，有什么差别 | [单生成上界与双正交闭包](TailSupports.zh.md) · [两个临界长度](TailLengths.zh.md) |
| 固定分块的表达到底有多强 | [块内等价关系、有限翻转与最小输入规模](BlockReadings.zh.md) |
| 把这些操作加回非平稳支撑模型 | [稳定上界被迫多看见的那一列](StableEnvelopes.zh.md) |

**下一问。** 如果有限修改只保证新旧输出能相互重建，能否换一个生成元，使每次有限修改只改变有界多个输出位？由分块判准，这等价于问每个稳定单生成类域是否都容许固定分块表示。

## 候选反例的强度

[Antos、Friedman 与 Gitman 的问题 5.8](https://victoriagitman.github.io/files/BooleanCompletions.pdf#page=25) 问受序数链条件限制时，KM 加类选择的中间模型定理是否成立。[Antos 与 Gitman 的问题 8.6](https://victoriagitman.github.io/files/ClassForcing.pdf#page=13) 从能否失败的方向提问。这两个题号对应同一个问题。本辑提出一个从强不可达基数出发的相对反例。构造先在外部预备树，随后对内部模型使用满足序数链条件的树力迫。中间模型还满足全序数长度的历史依赖类选择。这里没有断言强不可达基数假设最优。

[Fischer 等人的问题 5.7](https://www.logic.univie.ac.at/~vfischer/fresh_function_spectra.pdf#page=17) 在本辑中仍未一般解决。乘积中读出的新鲜子集不能当作单份力迫的见证。

## 独立核验

[SupportChoice.lean](../../../tmp/ClampCombinationsCheck/SupportChoice.lean) 位于本机工作树的临时检查目录，不属于主库。从工作树根目录运行

~~~powershell
lean --trust=0 -DwarningAsError=true tmp/ClampCombinationsCheck/SupportChoice.lean
~~~

Lean 4.37.1 已通过。文件仅导入 Init。四条主要定理的公理检查合计只使用 propext、Classical.choice 和 Quot.sound。

- adaptive_iff 在良序及前缀有同规模枚举的条件下，将模有界共同支撑与任意自适应截断问题等价起来。
- solve 在局部见证的支撑代价已给定时，处理后续请求依赖此前所有选择的递归。
- diagonalSolve 使用显式的对角并闭性给出整段历史的共同支撑。
- localize 对有限翻转不变和正负判决互斥的树节点，证明相同投影不能产生相反判断。

核验不包括树的存在性、名字的二阶满足关系、见证引理的强迫语义或完整中间模型结论。文中其他部分也没有作整篇形式化。
