# 纯隶属语言 ZFC 的元数学入口

[ProofT](../README.md) · [形式化成果表](../../../../../../../markdown/TROPHIES.md) · [定义消元](../../../../../../../markdown/ELIMINATION.md)

使用前先核对背景理论。`Reduced*` 文件处理带支撑定义的工作理论。`Pure*` 文件给出纯隶属语言的相应结果。两种语言中编码的公式可以不同。

| 问题 | 入口 |
| --- | --- |
| 需要哪个 Rosser 句 | [ReducedRosser](ReducedRosser.lean) 给出支撑理论实例。[PureRosserTransfer](PureRosserTransfer.lean) 说明回传条件，[PureRosserComplete](PureRosserComplete.lean) 的 `PureRosser.independent` 在一致性假设下给出双侧不可导。[PureRosserDelta0](PureRosserDelta0.lean) 处理有界公式的边界。 |
| 如何对纯公式自身编码 | [PureQuotation](PureQuotation.lean) 和 [PureQuotationFaithful](PureQuotationFaithful.lean) 给出 AST 编码及其忠实性。[`fixed_point_m`](PureFixedPoint.lean) 保留参数。 |
| D1、D2、D3 从哪里来 | [PureProvability](PureProvability.lean) 提供 `necessitation_m`、`distribution_m`、`introspection_m`。有关内部数码和已检查步骤的反射见 [InternalNumeralTraceDecision](InternalNumeralTraceDecision.lean)、[InternalCheckedStepReflection](InternalCheckedStepReflection.lean)。 |
| Löb 与第二不完备性 | [PureLoeb](PureLoeb.lean) 区分内部公式和元层规则。[PureSecondIncompleteness](PureSecondIncompleteness.lean) 在一致性前提下排除自身一致性句的推导。 |
| 真不可定义性比较了哪些码 | [PureTarskiSource](PureTarskiSource.lean) 保留源编码，[PureTarski](PureTarski.lean) 使用纯公式自身的编码。支撑语言版本见 [ReducedTarski](ReducedTarski.lean) 和 [ReducedTarskiParameters](ReducedTarskiParameters.lean)。 |

检查模型对各阶段解释的满足性，请转到 [Model/ZFC](../../../../../../Model/ZFC/README.md)。证明器代码与模型内部所表示的证明谓词要分别核对。
