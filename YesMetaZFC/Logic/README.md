# 逻辑与一阶元数学

[源码地图](../README.md) · [聚合入口](../Logic.lean) · [公式的模型解释](../Model/README.md)

[Signature](Signature.lean) 固定排序和符号的元数。[Syntax/Core](Syntax/Core.lean) 与 [Syntax](Syntax.lean) 给出内在类型的项、赋值位置和公式。[FreeVariableSupport](FreeVariableSupport/Basic.lean) 追踪自由变量支持，[Theory](Theory/Basic.lean) 用闭句组织理论。

| 目的 | 入口 |
| --- | --- |
| 在局部上下文中证明公式 | [FirstOrder](FirstOrder/README.md) 的 `Derives`、换名、替换、量词与等号规则 |
| 直接使用集合论公理做推导 | [Nonlogical/BasicSetTheory](FirstOrder/Nonlogical/BasicSetTheory/README.md) 的集合运算与关系图 |
| 把公式和推导作为编码对象 | [FormalSystem](FirstOrder/FormalSystem/README.md) 的自然数编码、内部检查器和自指构造 |
| 对象算术与反推数学 | [Arithmetic](Arithmetic/README.md) 的签名、公理、算术项图和理论间翻译 |
| 使用更高阶语法 | [HigherOrder/Signature](HigherOrder/Signature.lean)、[HigherOrder/Syntax](HigherOrder/Syntax.lean)，语义见 [Model/HigherOrder](../Model/HigherOrder.lean) |
| 连接深嵌入语法和浅语义 | [Shallow/Bridge](Shallow/Bridge.lean) 给出 `BridgeSpec`，[Shallow/Soundness](Shallow/Soundness.lean) 核对求值与满足性。使用外部定理时另见[浅反射战术](../Tactic/Shallow/README.md)。 |
