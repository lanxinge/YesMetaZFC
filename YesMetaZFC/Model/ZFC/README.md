# ZF 秩模型、ZFC 模型与纯语言解释

[模型导览](../README.md) · [Zermelo 树模型](../Zermelo/README.md) · [纯语言元数学](../../Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/README.md)

本目录有几条独立的使用路线，按目标文件导入。例如 `import YesMetaZFC.Model.ZFC.ConsistencyModels`。

## 从集合树到 ZFC

[ZF/Semantics](../ZF/Semantics.lean) 定义树高与秩层，[Materialize](../ZF/Materialize.lean) 为可定义见证取界，[Collection](../ZF/Collection.lean) 处理任意纯公式族的收集。[Axioms](../ZF/Axioms.lean) 汇集秩初段的 ZF 公理，[Quotient](../ZF/Quotient.lean) 处理外延商。用 [ZF.lean](../ZF.lean) 中的 `rk_project_zf` 将结论读作 Project 隶属结构的模型性。

[Rank](Rank.lean) 在良基树秩模型中使用 Jensen 内模型获得 ZFC 模型。若需要良基有根小图的双模拟商，查 [SmallGraph/ZFC](../SmallGraph/ZFC.lean)。若给定完备布尔代数，查 [Boolean/ZFC](../Boolean/ZFC.lean)。这几种模型载体及其满足关系不同。

## 纯隶属结构如何解释支撑语言

[Pure.lean](Pure.lean) 汇集各阶段解释，查找具体声明见[阶段扩张导览](Pure/README.md)。首先在 [PureModel](Pure/PureModel.lean) 上固定基础理论，再按需要追踪下列步骤。

| 对象 | 文件 |
| --- | --- |
| 基础集合构造和第一批函数图 | [PureSetStage](Pure/PureSetStage.lean)、[PureRoundOneSpecifications](Pure/PureRoundOneSpecifications.lean) |
| 序列、算术与原规格 | [PureSequenceStage](Pure/PureSequenceStage.lean)、[PureArithmeticStage](Pure/PureArithmeticStage.lean)、[PureArithmeticSpecifications](Pure/PureArithmeticSpecifications.lean) |
| 扩张阶段和保留旧解释 | [PureRoundTwoStage](Pure/PureRoundTwoStage.lean)、[PureStageTwoSemantics](Pure/PureStageTwoSemantics.lean)、[PureSyntaxStage](Pure/PureSyntaxStage.lean)、[PureTransformStage](Pure/PureTransformStage.lean) |
| 汇合模式和完成解释 | [PureAllSchemaStage](Pure/PureAllSchemaStage.lean)、[PureCompletedStage](Pure/PureCompletedStage.lean) 的 `realizes`。有关推导层面的关系，见[定义消元说明](../../../markdown/ELIMINATION.md)。 |

## 一致性句的模型

[ConsistencyModels](ConsistencyModels.lean) 的 `sg_models_con_m` 和 `exists_model_not_con_m` 分别处理一致性句及其否定。后一模型中的证明码要按其内部自然数解释。检查非标准码的具体性质时，读同文件的 `nonstandard_code_m` 与 `nonstandard_proof_m`。
