# 有限公式的 Lévy 反射

[集合论模型](../README.md) · [导入入口](../LevyReflection.lean) · [内部初等图](../Embedding/README.md)

先确定需要反射的公式族和参数。反射给定公式在两个载体之间的真值，还需要跟踪赋值和量词范围。涉及整个子结构的初等性时，请另行核对初等图的前提。

| 目标 | 入口 |
| --- | --- |
| 相对化原公式 | [Relativization](Relativization.lean) 处理有限子公式闭包，[Arguments](Arguments.lean) 与 [Parameters](Parameters.lean) 约束实参，[Decode](Decode.lean) 还原载体内的满足关系。 |
| 构造反射层 | [Collection](Collection.lean) 给出见证界，[Step](Step.lean) 构造增长步，[Closure](Closure.lean) 对内部 $\omega$ 取闭包，[Bounded](Bounded.lean) 读取有界证书。 |
| 指定传递壳或额外谓词 | [SmallModel](SmallModel.lean)、[PredicateHull](PredicateHull.lean)、[PredicateRestriction](PredicateRestriction.lean) 和 [Pair](Pair.lean)。需要 KP 时另看 [Hereditary](Hereditary.lean) 与 [Admissible](Admissible.lean)。 |
| 追踪首个移动点 | [SmallImage](SmallImage.lean) 与 [InnerImage](InnerImage.lean) 说明逆坍塌的像，[Critical](Critical.lean) 和 [Derived](Derived.lean) 分别追踪临界点与派生测度。 |
| 从共尾性提升初等性 | [GaifmanTransfer](GaifmanTransfer.lean) 比较反射层，[Gaifman](Gaifman.lean) 汇合共尾有界初等图的条件。 |

[Selection](Selection.lean) 定义 `Lr_choices_d`。实际的逐项请求和全定义性见 [SelectionRequests](SelectionRequests.lean) 与 [SelectionGraph](SelectionGraph.lean)。
