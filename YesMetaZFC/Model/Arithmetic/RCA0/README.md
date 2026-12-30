# RCA₀ 的扩张、保守性与分离

[算术模型](../README.md) · [语法公理](../../../Logic/Arithmetic/RCA0/Axioms.lean) · [PA 标准系统](../PA/README.md)

先确定要比较的是对象理论的推导、任意数域上的模型，还是 $\omega$ 模型。三个层次各有单独的入口。

## 在给定数域上构造扩张

- [DeltaDefinitions](DeltaDefinitions.lean) 与 [DeltaElimination](DeltaElimination.lean) 处理可定义集的表示和消去。[DeltaExpansion](DeltaExpansion.lean) 构造扩张，[DeltaMinimality](DeltaMinimality.lean) 刻画最小性。
- [Conservativity](Conservativity.lean) 对应 RCA₀ 与 IΣ₁ 的纯数推导。[ParameterConservativity](ParameterConservativity.lean) 处理带集参数的算术矩阵，推广前应对照 [ParameterSeparation](ParameterSeparation.lean) 中的限制。
- [BoundedMinimum](BoundedMinimum.lean)、[SigmaCollection](SigmaCollection.lean) 和 [SigmaSections](SigmaSections.lean) 分别提供带参数最小数、收集和截面编码。

## 标准数域与 WKL₀

[IdealModel](IdealModel.lean) 和 [OmegaClassification](OmegaClassification.lean) 从图灵理想和 Scott 集组织模型。[RecursiveModel](RecursiveModel.lean) 给出递归模型，[WKLSeparation](WKLSeparation.lean) 的 `wkl_independent_m` 使用反模型说明独立性。[StandardSystem](StandardSystem.lean) 连接非标准 PA 模型的标准系统。

对标准数域上的等价刻画，可分别查看 [SeparationScheme](SeparationScheme.lean) 和 [CantorSentence](CantorSentence.lean)。[OmegaConservation](OmegaConservation.lean) 的 `pi11_omega_iff_m` 比较 $\Pi^1_1$ 闭句的 $\omega$ 模型有效性。涉及任意数域的一阶推导时要回到上一节。

## 与 ACA₀ 的区别

[ACASeparation](ACASeparation.lean) 给出值域闭句在 WKL₀ 上的独立性。值域理解的等价推导和 ACA₀ 中的弱 König 引理见 [RangeComprehension](../ACA0/RangeComprehension.lean) 与 [WeakKoenig](../ACA0/WeakKoenig.lean)。
