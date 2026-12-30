# 一阶推导与公式操作

[逻辑导览](../README.md) · [聚合入口](../FirstOrder.lean) · [形式系统编码](FormalSystem/README.md)

通常导入 `YesMetaZFC.Logic.FirstOrder`。只需要推导规则时从 [Derivation](Derivation.lean) 进入。闭句理论与[局部上下文](Context/Basic.lean) 分开传入，逐步检查当前假设和变量所属的排序。

| 任务 | 模块 |
| --- | --- |
| 查看推导核和 Hilbert 规则 | [Derivation/Core](Derivation/Core.lean)、[Hilbert/Translation](Hilbert/Translation.lean)、[Hilbert/Equivalence](Hilbert/Equivalence.lean) |
| 重排假设或消去假设 | [Structural](Derivation/Structural.lean)、[Propositional](Derivation/Propositional.lean)、[Classical](Derivation/Classical.lean)、[Consistency](Derivation/Consistency.lean) |
| 处理绑定、实例化和替换 | [FreshVariable](FreshVariable.lean)、[BoundRenaming](BoundRenaming.lean)、[Quantifier](Derivation/Quantifier.lean)、[QuantifierBlock](Derivation/QuantifierBlock.lean)。自由变量替换见 [Substitution/Basic](Derivation/Substitution/Basic.lean)、[Algebra](Derivation/Substitution/Algebra.lean) 与 [ClosedTransport](Derivation/Substitution/ClosedTransport.lean)。 |
| 引用元定理 | [Metatheory/Basic](Metatheory/Basic.lean) 和 [Propositional](Metatheory/Propositional.lean) 提供基本推导。等号见 [Equality](Metatheory/Equality/Basic.lean)，量词见 [Closure](Metatheory/Quantifier/Closure.lean)、[Reordering](Metatheory/Quantifier/Reordering.lean)、[Prenex](Metatheory/Quantifier/Prenex.lean)。 |
| 检查复杂度 | [FormulaComplexity](FormulaComplexity.lean)、[FunctionFreeDelta0](FunctionFreeDelta0.lean)、[LevyHierarchy](LevyHierarchy.lean) |
| 实例化具体理论 | [Nonlogical](Nonlogical/BasicSetTheory.lean) 导出[集合论的非逻辑公理和推导](Nonlogical/BasicSetTheory/README.md)。算术另见 [Arithmetic](../Arithmetic/README.md)。 |

对模型中的满足性、解释和真值传输，转到 [Model/FirstOrder](../../Model/FirstOrder.lean)。需要把语法对象编码到模型内部时用 [FormalSystem](FormalSystem/README.md)。
