# 一阶形式系统与内部编码

[一阶逻辑](../README.md) · [形式系统入口](../FormalSystem.lean) · [自然数证书说明](../../../../markdown/NAT_DECODING.md)

要对一个给定的 Lean 语法树求码，先读第一行。要在任意一阶模型中谈论证明，需要再把编码关系表示成对象公式。模型内部的自然数不预设外部标准性。

| 目标 | 模块与使用范围 |
| --- | --- |
| 计算外部编码 | [LanguageEncoding/Term](LanguageEncoding/Term.lean)、[ExpressionEncoding](ExpressionEncoding.lean)、[LogicalRuleEncoding](LogicalRuleEncoding.lean)、[ProofCode](ProofCode.lean) 处理项、表达式、逻辑规则与 Hilbert 证明序列。 |
| 解释语法与真值 | [SemanticInterpretation](SemanticInterpretation.lean)、[TarskiTruth](TarskiTruth.lean) |
| 从 Project 语法进入内在编码 | [QuineEncoding/Project](QuineEncoding/Project.lean) 和 [FormalSystem](QuineEncoding/FormalSystem.lean) 给出嵌入和签名实例。结构正确性见 [StructuralCorrectness](QuineEncoding/StructuralCorrectness.lean)、[FormulaStructuralCorrectness](QuineEncoding/FormulaStructuralCorrectness.lean)。 |
| 对象层数码、证明图与反射 | [Arithmetic](Arithmetic/README.md) 构造模型内部的算术证书、核验公式和不动点。 |
| 检查证明行并取得元定理 | [Metatheory](Metatheory.lean) 汇集 [FiniteSequence](Metatheory/FiniteSequence.lean)、[DefinitionContracts](Metatheory/DefinitionContracts.lean) 和 [ProofT](Metatheory/ProofT/README.md) 的相关接口。纯语言定理见 [ProofT/ZFC](Metatheory/ProofT/ZFC/README.md)。 |

调用已有的纯隶属语言自指结果时，从 [PureQuotation](Metatheory/ProofT/ZFC/PureQuotation.lean) 核对编码对象。支撑语言与纯语言的定义消元关系见[说明](../../../../markdown/ELIMINATION.md)。
