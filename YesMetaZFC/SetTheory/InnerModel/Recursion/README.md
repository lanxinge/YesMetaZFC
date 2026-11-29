# KPi 中的 $\Sigma_1$ 内部隶属递归

[返回内模型总览](../README.md)

本目录在 $\mathrm{KPi}$（基础 $\mathrm{KP}$ + 完整公式隶属归纳模式）中形式化任意单值全 $\Sigma_1$ 算子的内部超限/隶属递归定理，为 $J_\alpha$ 层级、微良序层级与 Mostowski 坍塌提供通用递归引擎。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Certificate.lean](Certificate.lean) | 定义传递集合域上的部分递归历史证书（以 $\Delta_0$ 公式核验每一步在各元素的前驱限制图上满足给定算子）。 |
| [Uniqueness.lean](Uniqueness.lean) | 利用内部公式隶属归纳证明任意两个部分递归历史证书在其公共传递定义域上逐点一致。 |
| [LocalRestrict.lean](LocalRestrict.lean) | 部分递归证书向传递子集的限制保持性。 |
| [LocalExtend.lean](LocalExtend.lean) | 由前驱传递包络上的相容证书族取并，并通过单步 $\Sigma_1$ 算子延拓至当前元素。 |
| [Cover.lean](Cover.lean) & [LocalCover.lean](LocalCover.lean) | 利用 $\mathrm{KP}$ 的 $\Sigma_1$ 收集模式收集任意给定集合的所有前驱递归证书并构造覆盖传递域。 |
| [Existence.lean](Existence.lean) | 主定理：在 $\mathrm{KPi}$ 中证明任意全单值 $\Sigma_1$ 递归算子在整个模型上具有唯一输出，且满足超限递归方程。 |
| [Graph.lean](Graph.lean) & [FunctionGraph.lean](FunctionGraph.lean) | 将内部递归关系封装为 $\Sigma_1$ 公式图，并提供在任意给定模型内集合上分离出集合函数图的接口。 |
| [Composition.lean](Composition.lean) | 内部递归与 $\Sigma_1$ 算子的复合及相对化保持引理。 |
