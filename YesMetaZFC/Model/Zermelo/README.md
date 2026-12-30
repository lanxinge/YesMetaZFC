# Zermelo 集合论的稳定树模型

[模型导览](../README.md) · [入口与公理断言](../Zermelo.lean) · [可信依赖说明](../../../markdown/UNIFIED_VERIFICATION.md)

只需 Zermelo 集合论的一致性时，从 [Model](Model.lean) 的 `z_consistent` 开始。结论是 `Project.fo_theory SetTheory.Z` 在空上下文中的推导一致性。它使用稳定真值模型和经典 Hilbert 规则的可靠性。

1. [Tree](Tree.lean) 给出集合树和非平凡性，[Semantics](Semantics.lean) 定义稳定语义及推导规则的解释。
2. [Project](Project.lean) 的 `formula_correct` 把原 Project 公式和这套解释联系起来。
3. [Model](Model.lean) 汇合全部 Z 公理及模式，给出 `models_z` 和 `z_consistent`。[Zermelo.lean](../Zermelo.lean) 逐项检查 `model`、`rules`、`models_z`、`z_consistent` 的宿主公理依赖。

## 从局部范围到升层

[Scope](Scope.lean)、[Collection](Collection.lean) 与 [Feedback](Feedback.lean) 处理公式所需的量词范围和共享见证池。[Hull](Hull.lean) 与 [HullProof](HullProof.lean) 在闭包内重放证明。判断一种升层是否保留所需真值，先看 [GuardedLift](GuardedLift.lean)，并核对 [ScopeLimits](ScopeLimits.lean) 和 [HullLimits](HullLimits.lean) 给出的限制。

[Capture](Capture.lean) 和 [CheckedLift](CheckedLift.lean) 处理原 ZF 检查器的标准数码。这里复用了另一条检查器证明，其公理输出在 CheckedLift 中单独列出。`z_consistent` 的零公理结论只按该声明和入口中列出的依赖断言使用。完整 ZF 的秩模型见 [Model/ZF](../ZF.lean)。
