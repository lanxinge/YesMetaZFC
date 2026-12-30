# 证明码的对象算术

[形式系统](../README.md) · [证书装配](../Metatheory/ProofT/README.md)

这里把数码运算、证明树核验和对角代入表达成对象理论可以使用的公式。需要研究 Q、PA 或二阶算术理论本身时，请查 [Logic/Arithmetic](../../../Arithmetic/README.md)。

| 检查顺序 | 入口 |
| --- | --- |
| 码域与比较 | [NaturalProofPresentation](NaturalProofPresentation.lean) 限制证明图的码域，[NaturalRosserSemantics](NaturalRosserSemantics.lean) 解释两侧证明码的比较。 |
| 给定数码的运算 | [ObjectNumeralEvaluation](ObjectNumeralEvaluation.lean)、[ObjectNumeralOrder](ObjectNumeralOrder.lean)、[ObjectNumeralComparison](ObjectNumeralComparison.lean) |
| 从节点恢复证明树 | [ObjectProofNodePresentation](ObjectProofNodePresentation.lean)、[ObjectProofNodeSemantics](ObjectProofNodeSemantics.lean) 和 [ObjectProofTreeSpec](ObjectProofTreeSpec.lean) 分别处理节点公式、语义与检查器规格。 |
| 把已检查轨迹反射回对象理论 | [ObjectCheckedReflection](ObjectCheckedReflection.lean)、[ObjectNumeralTraceReflection](ObjectNumeralTraceReflection.lean)、[ObjectPositiveReflection](ObjectPositiveReflection.lean)。对有界全称量词另查 [ObjectBoundedReflection](ObjectBoundedReflection.lean)。 |
| 对角代入 | [ObjectCodeSubstitution](ObjectCodeSubstitution.lean) 和 [ObjectParameterDiagonal](ObjectParameterDiagonal.lean) 处理代入与参数。固定点见 [ObjectDiagonalFixedPoint](ObjectDiagonalFixedPoint.lean)，应用见 [Löb](ObjectLoebFixedPoint.lean) 和 [Tarski](ObjectTarskiFixedPoint.lean)。 |

使用反射定理前要核对码域、轨迹和对应的原公式。具体数码的求值结果与量化所有内部自然数的性质具有不同的适用范围。
