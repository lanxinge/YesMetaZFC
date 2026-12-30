# PA 的内部算术与非标准模型

[算术模型](../README.md) · [一阶归纳模式](../../../Logic/Arithmetic/PA/Axioms.lean) · [标准系统与 WKL₀](../RCA0/README.md)

对任意模型，先区分给定的是内部数、标准数码的值，还是宿主的自然数。`Induction` 解释对象理论中的归纳模式，`Overspill` 额外讨论真截面。两类结论对允许的谓词和参数有不同要求。

## 数域中的运算

| 任务 | 从哪个文件开始 |
| --- | --- |
| 校验公理与序 | [Induction](Induction.lean)、[Operations](Operations.lean)、[Cancellation](Cancellation.lean)、[LinearOrder](LinearOrder.lean) 和 [Minimum](Minimum.lean)。如只具备较弱归纳片段，先查具体声明的模型前提。 |
| 在整个数域构造反配对 | [PairingBounds](PairingBounds.lean) 处理覆盖性，[Unpairing](Unpairing.lean) 处理唯一性，[PairingProvability](PairingProvability.lean) 取得对象推导。 |
| 编码内部有限历史 | [FiniteRange](FiniteRange.lean) 给出值域界，[Division](Division.lean) 和 [BetaModuli](BetaModuli.lean) 支持余数编码，[BetaSequence](BetaSequence.lean) 与 [HistoryUniqueness](HistoryUniqueness.lean) 处理前缀和延长。 |
| 需要句法可证性 | [Provability](Provability.lean) 和 [BetaProvability](BetaProvability.lean) 接收相应的任意模型结论。 |

## 标准迹、可计算性与自嵌入

[NonstandardModel](NonstandardModel.lean) 构造真实算术的可数非标准初等模型。[StdBit](StdBit.lean) 和 [StdTrace](StdTrace.lean) 说明如何用模型数读取标准迹。给定一个一元类型，先查 [TypeRealization](TypeRealization.lean) 中的有限实例条件。

[Scott](Scott.lean) 的 `scott_iff_m` 把可数 Scott 集与可数非标准 PA 模型的标准系统联系起来。可从 [Tree](Scott/Tree.lean)、[Witness](Scott/Witness.lean)、[Completion](Scott/Completion.lean) 和 [StandardSystem](Scott/StandardSystem.lean) 分别查看树、见证、完备化和标准系统。

运算的可计算性限制见 [Tennenbaum](Tennenbaum.lean) 和 [TennenbaumMul](TennenbaumMul.lean)。[`friedman_m`](Friedman.lean) 在给定非标准性和外部可数枚举时，构造像有界且向下闭的自嵌入。

## 需要核对局部构造时

[有界连接词](Bounded/Connectives.lean) 处理有界表达式的变元换名和语义。[有限闭包的模型解释](FiniteClosure/Model.lean) 将算术项接入闭包证书。[Friedman/Transfer](Friedman/Transfer.lean) 在给定见证界下处理向前与回返步骤。
