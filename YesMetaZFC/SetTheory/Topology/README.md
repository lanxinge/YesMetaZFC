# 内部拓扑与 Vietoris 超空间

[集合论](../README.md) · [拓扑入口](../Topology.lean) · [组合论](../Combinatorics/README.md)

[Basic](Basic.lean) 固定模型中的空间、开闭集和连续映射，[Closure](Closure.lean) 处理闭包。若需要自然数列上的柱集、前缀和树，另查 [Descriptive/Topology](../Descriptive/Topology/README.md)。

## 由几乎不交族得到超空间

1. [Psi](Psi.lean) 构造 Isbell–Mrówka 空间。[Vietoris](Vietoris.lean) 在非空闭集上定义超空间，[VietorisBasis](VietorisBasis.lean) 将有限括号邻域和上下子基联系起来。
2. [PsiDense](PsiDense.lean) 处理有限自然数点。[PsiAccumulation](PsiAccumulation.lean) 通过块列的指标迹检查聚点，[FiniteSequenceCriterion](FiniteSequenceCriterion.lean) 从不交块列过渡到一般有限集列。
3. 使用强有限交性质时查 [PsiFiniteIntersection](PsiFiniteIntersection.lean)。使用滤极限时先看 [VietorisFilter](VietorisFilter.lean) 的上下条件，再读 [AccumulationUltrafilter](AccumulationUltrafilter.lean) 和 [PsiUltrafilter](PsiUltrafilter.lean)。
4. 比较共同正交选择器时，按 [SelectorIdeal](SelectorIdeal.lean)、[SelectorMaximal](SelectorMaximal.lean)、[SelectorUltrafilter](SelectorUltrafilter.lean) 查阅。尾部与中心块迹分别见 [BlockCofiniteSelector](BlockCofiniteSelector.lean)、[CenteredBlockTrace](CenteredBlockTrace.lean)。

## 另外两条路线

- **实数值函数的有界性。** [RealDyadic](RealDyadic.lean)、[RealCuts](RealCuts.lean) 和 [RealOrder](RealOrder.lean) 从二进有理数构造切割及序拓扑。[RealExhaustion](RealExhaustion.lean) 给出整数闭区间穷尽，[Intervals](Intervals.lean) 与 [BoundedImage](BoundedImage.lean) 处理有界性。
- **$\omega^*$ 的 Novák 数。** [OmegaStar](OmegaStar.lean) 以自由超滤子给出空间，[OmegaStarTrace](OmegaStarTrace.lean) 处理限制迹。闭无处稠密覆盖的表述见 [OmegaStarNovak](OmegaStarNovak.lean)，下界与上界所用的不同前提见 [OmegaStarNovakBound](OmegaStarNovakBound.lean) 与 [NovakUpper](NovakUpper.lean)。
