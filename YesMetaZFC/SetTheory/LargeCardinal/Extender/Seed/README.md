# 单种子测度与有限支撑

[扩展器导览](../README.md) · [正次数超幂](../Sigma/README.md)

给定一个原始测度，如何得到协调的支撑族？反过来，从一张支撑表能读回哪个测度？这两个方向分别从 [Measure](Measure.lean) 和 [ReadMeasure](ReadMeasure.lean) 进入。

## 由测度构造超幂

[`Eo_seed_d`](Measure.lean) 固定源、临界点及测度。[Coordinates](Coordinates.lean)、[Projection](Projection.lean) 和 [Pullback](Pullback.lean) 处理支撑坐标、投影与逆像。[`Eo_seed_d.family_l`](Coherence.lean) 把它们组装为 `Eo_family_d`。

在 ZFC 背景下，给定谓词 Jensen 层 $X$、其中的非零序数 $d$ 和相应种子，[`Eo_seed_d.ultrapower_l`](Ultrapower.lean) 对任意指定的序数长度构造支撑族、原关系商、良基坍塌与对角图。结论包含有界公式保持和共尾性。良基步骤使用 [`Eo_family_d.realize_l`](Realization.lean) 给出的可数共同赋值。

| 局部问题 | 模块 |
| --- | --- |
| 支撑能否改成递增排列 | [SortedSupport](SortedSupport.lean) 处理重编号，[SortedName](SortedName.lean) 处理对应的名字。 |
| 如何同时比较两个项 | [Comparison](Comparison.lean) 合并比较所用的支撑。[Height](Height.lean) 给出单点投影的次序与高度下界。 |
| 从图读回一元投影 | [`Eg_trace_d.projection_l`](ReadMeasure.lean) 同时接收扩展器迹和临界点种子。相应分离、尾集及可数完备性见 [Separation](Separation.lean)、[Countable](Countable.lean)。 |
