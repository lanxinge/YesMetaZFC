# 纯隶属模型的阶段扩张

[ZFC 模型](../README.md) · [聚合入口](../Pure.lean) · [定义消元说明](../../../../markdown/ELIMINATION.md)

给定 [PureModel](PureModel.lean) 的纯隶属模型，目标是解释支撑语言的关系和函数图，并在最终扩张里验证原规格。只需要最后的模型性时，从 [`support_models`](PureSupportModels.lean) 开始。需要查看每个符号的定义和唯一性时，沿下表回查。

| 问题 | 位置 |
| --- | --- |
| 最早的函数图怎样进入同一扩张 | [PureRoundOneRelations](PureRoundOneRelations.lean)、[PureRoundOneSpecifications](PureRoundOneSpecifications.lean)、[PureSetStage](PureSetStage.lean) |
| 同一对象在后续阶段怎样读取 | [PureRoundTwoStage](PureRoundTwoStage.lean) 与 [PureStageTwoSemantics](PureStageTwoSemantics.lean) 分别给出扩张和原规格。映射与坐标的细节见 [PureMappingSpecifications](PureMappingSpecifications.lean)、[PureCoordinateSpecifications](PureCoordinateSpecifications.lean)。 |
| 内部自然数归纳能用哪些公式 | [PureNaturalInduction](PureNaturalInduction.lean) 与 [PureNaturalDifferenceStage](PureNaturalDifferenceStage.lean) 说明实际归纳背景。算术递推和加乘幂规格分别见 [PureArithmeticRecurrence](PureArithmeticRecurrence.lean)、[PureArithmeticSpecifications](PureArithmeticSpecifications.lean)。 |
| 语法、变换与逻辑公理如何解释 | [PureSyntaxStage](PureSyntaxStage.lean)、[PureTransformStage](PureTransformStage.lean)、[PureLogicalSchemaStage](PureLogicalSchemaStage.lean)、[PureAllSchemaStage](PureAllSchemaStage.lean) |
| 最终如何满足支撑理论 | [PureCompletedStage](PureCompletedStage.lean) 给出 `expansion` 和 `realizes`，[PureSupportModels](PureSupportModels.lean) 验证支撑理论的模型性。 |

跨阶段使用一个原有结论时，核对旧关系的保持、函数图的唯一性和公式翻译方向。若要在纯语言中取得 Rosser 句、可证明性条件或固定点的推导，请从 [ProofT/ZFC](../../../Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/README.md) 选对应的句法接口。
