# ProofT 的公式、证明行与证书

[形式系统](../../README.md) · [ZFC 实例](ZFC/README.md) · [公共引理](../../../../../../markdown/ENGINEERING.md)

路径中包含 `Metatheory/ProofT`。声明使用的命名空间以具体文件的 `namespace` 为准。以下按证书缺少的部分选文件。

- **编码对象。** [IntrinsicQuotation](IntrinsicQuotation.lean) 给出内在 AST 的编码和单射性。[IntrinsicQuotationDecode](IntrinsicQuotationDecode.lean) 和 [IntrinsicQuotationEvaluation](IntrinsicQuotationEvaluation.lean) 处理解码与求值。纯隶属公式自身的编码见 [PureQuotation](ZFC/PureQuotation.lean)。
- **码域与有限列。** [CodeDomain](CodeDomain.lean) 与 [SuccessorCodeDomain](SuccessorCodeDomain.lean) 给出局部码域。[FiniteSequenceConstruction](FiniteSequenceConstruction.lean)、[FiniteSequenceGraph](FiniteSequenceGraph.lean) 和 [FiniteSequenceExtensionality](FiniteSequenceExtensionality.lean) 分别处理构造、关系图和唯一性。
- **公理与检查行。** [AxiomEncode](AxiomEncode.lean)、[AxiomDecode](AxiomDecode.lean) 处理公理编码的两个方向。逻辑行、理论行和模式实例分别见 [IntrinsicLogicalLine](IntrinsicLogicalLine.lean)、[IntrinsicTheoryLine](IntrinsicTheoryLine.lean) 和 [IntrinsicSchema](IntrinsicSchema.lean)。
- **装配证明。** [IntrinsicCheckedLine](IntrinsicCheckedLine.lean) 与 [IntrinsicCheckedSequence](IntrinsicCheckedSequence.lean) 连接单行和完整序列。[IntrinsicCertificateTable](IntrinsicCertificateTable.lean) 给出 `checked_verifier`，[IntrinsicKernel](IntrinsicKernel.lean) 汇合支撑条件。证明树呈示和重放见 [ProofTreePresentation](ProofTreePresentation.lean) 与 [ProofTreeReplay](ProofTreeReplay.lean)。
- **可证明性。** [ProvabilitySemantics](ProvabilitySemantics.lean)、[IntrinsicRosserAssembly](IntrinsicRosserAssembly.lean) 和 [SecondIncompleteness](SecondIncompleteness.lean) 提供一般构造。要核对最终的理论和公理前提，继续读 [ZFC 实例](ZFC/README.md)。
