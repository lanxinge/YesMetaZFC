# $\mathbb P_{\max}$ 源码导览

[最大性证明](../../../markdown/PMAX_MAXIMALITY.md) · [证明依赖图](../../../markdown/PMAX_DAG.md) · [平稳塔](../Stationary/README.md) · [理想与陡峭性](../Ideal/README.md)

主命名空间是 `YesMetaZFC.SetTheory.Pmax`。主包的默认入口没有导入这条证明线。只需最大性时，直接导入 [WitnessForced](Closure/WitnessForced.lean)。

```lean
import YesMetaZFC.SetTheory.Pmax.Closure.WitnessForced
```

## 从目标选定理

终端定理在外部良基的 ZFC 模型 $M$ 中工作，显式要求 `WellFounded M.mem`。给定内部序数 $\omega<\Lambda<m$，$\Lambda$ 以下 Woodin 基数无界，$m$ 可测。$\Omega$ 是 $M$ 中 $\omega$ 的 Hartogs 数。偏序在 $L(\mathbb R)$ 中构造，泛型扩张及其非平稳理想在扩张自己的语义下读取。

| 目标 | 声明和用法 |
| --- | --- |
| 构造偏序、读取闭性 | [`co_pmax_forcing_lr_l`](Closure/ForcingOrderLR.lean)。从偏序的具体集合和加强图出发，继续查 [ExtensionHC](Closure/ExtensionHC.lean) 的保持结果。 |
| 在扩张中使用 ZFC | [`co_pmax_zfc_lr_l`](Closure/ExtensionChoice.lean) 对每个实际泛型给出扩张的 ZFC 证书和地面嵌入，识别 $\omega$、$\Omega$ 和实数域。需要幂集参数时查 [PowersetExtension](Closure/PowersetExtension.lean)。 |
| 识别末理想 | [`co_pmax_generic_ideal_lr_l`](Closure/GenericIdealTrace.lean) 把泛型末行的理想迹接到扩张中真实的 $\mathrm{NS}_{\omega_1}$。 |
| 只知道小偏序的秩界 $\xi<\Lambda$ | [`co_pmax_max_local_l`](Closure/WitnessForced.lean) 选出一份参数解释 `d`，使 $\xi<d.\eta$ 且在该解释下，某个非零条件迫使 W2 就足以得到最大性。 |
| 已固定参数树和准备资料 | [`co_pmax_max_l`](Closure/WitnessForced.lean) 接受给定的 [`Co_family_budget_d`](Condition/FamilyBudget.lean)，要求偏序载体和关系在相应秩层内，并且 $\xi<d.\eta$。显式提供名字的界时可查 [`co_pmax_max_forced_l`](Closure/WitnessMaximality.lean)。 |

最大性结论的完整量词见 [`Co_pmax_max_d`](Closure/WitnessMaximality.lean)。实数集参数 $A_0$ 属于 $L(\mathbb R)$。小力迫一侧用选定的树解释该参数，Pmax 扩张一侧读地面像 $j(A_0)$ 和真实非平稳理想。`Co_matrix_m 2` 是作用于两个变量的有界矩阵。

## 从构造读到应用

| 目录 | 先解决的问题 |
| --- | --- |
| [Prep](Prep/README.md) | 怎样选择 Lévy 坍缩和 MA 尾项，并取得半适当反射所需的预稠密族？ |
| [Hull](Hull/README.md) | 怎样让大小壳在同一次传递坍塌中读取相同的树投影、遗传片段和参数？ |
| [Iteration](Iteration/README.md) | 怎样从原关系历史得到实际后继、极限和外部良基性？ |
| [Parameter](Parameter/README.md) | 怎样用实数码在不同迭代行之间传递带谓词的 $HC$ 公式？ |
| [Condition](Condition/README.md) | 怎样判断条件资格与加强，构造带参数的准备行？ |
| [Closure](Closure/README.md) | 怎样取得下界、泛型末行和实际见证，最后推出选择与最大性？ |

只检查终端模块可用 `lake --wfail build +YesMetaZFC.SetTheory.Pmax.Closure.WitnessForced`。要覆盖整个目录及独立分支，使用 `python scripts/lean_cache.py build --scope YesMetaZFC.SetTheory.Pmax`。
