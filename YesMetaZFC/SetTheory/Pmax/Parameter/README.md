# 实数集参数与遗传可数层

[返回 Pmax](../README.md) · [参数迹的纸面证明](../../../../markdown/PMAX_PARAMETER_TRANSFER.md) · [扩壳](../Hull/README.md)

这里的 $HC$ 在相应模型内部解释。比较时先固定实数域、成员图和参数谓词的读法，再把对实数码的判断送回迭代行。

| 手上的资料 | 从哪里读 |
| --- | --- |
| 实数码及其根 | [HCRealObject](HCRealObject.lean) 与 [HCRealValidity](HCRealValidity.lean) 给出编码和合法性。[HCRealAtomSyntax](HCRealAtomSyntax.lean) 比较两份码，[HCRealCollapse](HCRealCollapse.lean) 给出实际坍塌。 |
| 有限公式或内部程序 | [HCFormula](HCFormula.lean) 编译带守卫的隶属公式，[HCNativeFormula](HCNativeFormula.lean) 处理小模型内部的公式和满足关系，[HCProgramTruth](HCProgramTruth.lean) 处理内部有限程序。 |
| 实数量词和树 | [TemplateBoundedTree](TemplateBoundedTree.lean) 给出两列检查树，[TemplateWitness](TemplateWitness.lean) 从正枝取得子模板见证，[TemplateCorrectness](TemplateCorrectness.lean) 给出阶段真值。 |
| 两棵树的同一实数坐标 | [PairedTreeRank](PairedTreeRank.lean) 与 [PairedTreeTransport](PairedTreeTransport.lean) 分别构造并搬运排斥秩。 |
| 两个模型中的 $HC$ | [HCLR](HCLR.lean) 比较共用实数的满成员模型，[PreparedStage](PreparedStage.lean) 处理准备行的大小模型，[HCElementarity](HCElementarity.lean) 的 `kc_hc_stage_l` 给出迭代行上的初等性。 |

最终用于最大性的有界矩阵定义在 [BoundedMatrix](BoundedMatrix.lean)。在 [WitnessMaximality](../Closure/WitnessMaximality.lean) 的 `Co_pmax_max_d` 中，矩阵在扩张的 $H(\omega_2)$ 上取值，使用该扩张的非平稳理想和原参数的像。
