# Lévy 坍缩、MA 迭代与半适当反射

[返回 Pmax](../README.md) · [力迫迭代](../../../Model/Forcing/ITERATION.md) · [两步准备的应用](../Condition/README.md)

这里构造准备偏序的分量并分析它们对基数和预稠密族的影响。要直接取得两步扩张的证书，可从 [LevyMAExtension](../Condition/LevyMAExtension.lean) 和 [PreparationPrecipitous](../Condition/PreparationPrecipitous.lean) 反查。

| 任务 | 阅读顺序 |
| --- | --- |
| 坍缩与分解 | [LevyCollapse](LevyCollapse.lean) 定义 $\operatorname{Coll}(\omega_1,{<}\eta)$ 和分解。[LevyChainCond](LevyChainCond.lean) 给出链条件，[LevyCardinals](LevyCardinals.lean) 处理基数和尾段。 |
| 把 MA 请求编码到迭代中 | [MASyntax](MASyntax.lean) 与 [MASuccCarrier](MASuccCarrier.lean) 约化载体。[MAIterand](MAIterand.lean) 定义单步偏序，[MABookkeeping](MABookkeeping.lean) 排定任务。 |
| 读取迭代扩张 | [MAExtension](MAExtension.lean) 证明任务得到满足。连续统的下界与上界分别见 [MAContinuum](MAContinuum.lean) 和 [MAContinuumUpper](MAContinuumUpper.lean)。[MAPrepRel](MAPrepRel.lean) 把所需条件写成一阶关系。 |
| 处理坏壳和可数族 | [Semiproper](Semiproper.lean)、[SemiproperLift](SemiproperLift.lean)、[SemiproperStationary](SemiproperStationary.lean) 依次处理捕壳、提升和联合捕获。 |
| 把预稠密性送到较小层 | [WoodinSemiproperArray](WoodinSemiproperArray.lean) 编码好名字族，[WoodinSemiproperFactor](WoodinSemiproperFactor.lean) 处理坍缩分解，[WoodinSemiproperBudgetPredense](WoodinSemiproperBudgetPredense.lean) 处理可闭不可达层的预稠密性。 |

单独的 MA 迭代给出 MA 和连续统计算。要取得真实非平稳理想的陡峭性，还要接入 Woodin 反射和 [`co_lcoll_precipitous_l`](../Condition/PreparationPrecipitous.lean)。
