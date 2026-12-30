# 定义原子与 Project 集合论

[集合论](../README.md) · [定义消元说明](../../../markdown/ELIMINATION.md) · [语义接口](../../Model/SetTheory/README.md)

[Definitional.lean](../Definitional.lean) 汇集定义原子语言、公式和理论。[Language](Language.lean)、[ClosedFormula](ClosedFormula.lean) 和 [Theory/Basic](Theory/Basic.lean) 处理一般的定义层。项目固定签名和公式构造从 [Project](Project.lean) 进入。

| 使用场景 | 文件 |
| --- | --- |
| 构造原公式并核对参数 | [Project/Syntax](Project/Syntax.lean)、[Definitions](Project/Definitions.lean)、[ClosedEnv](Project/ClosedEnv.lean) 和 [Predicate](Project/Predicate.lean) |
| 类、序与平坦配对 | [类语法](Project/Class/Syntax.lean)、[类的读法](Project/Class.lean)、[序数语法](Project/Ord/Syntax.lean)、[序关系](Project/Order.lean) 和 [平坦配对](Project/FlatPairing.lean) |
| 公式的层级与代入 | [Hierarchy/Syntax](Project/Hierarchy/Syntax.lean)、[Substitution](Project/Hierarchy/Substitution.lean)、[Levy](Project/Hierarchy/Levy.lean) |
| 进入普通推导核 | [Project/Derivation](Project/Derivation.lean) 处理内在类型的一阶翻译，[PureLift](Project/PureLift.lean) 处理纯成员公式的提升。 |

需要检查定义展开与纯隶属语言的关系时，显式导入 `YesMetaZFC.SetTheory.Definitional.Audit`。纯语言见 [Audit/Pure](Audit/Pure.lean)，展开、语义对应和旧片段上的比较见 [Audit.lean](Audit.lean)。原子层的语义解释与定义消元后的句法推导应分别引用。
