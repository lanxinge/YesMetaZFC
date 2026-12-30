# 有限次数、复制与极限

[迭代树](../README.md) · [带谓词的扩展器超幂](../../Extender/Sigma/README.md) · [谓词 Jensen 层](../../../InnerModel/Jensen/README.md)

这里的次数 $m$ 是模型内部 $\omega$ 的元素。以下引理使用给定的站间图、理论表或生成参数。

## 给定无下降区间，能传递什么

1. [Row](Row.lean) 和 [System](System.lean) 描述各站及直极限。先从 [DegreeData](DegreeData.lean) 区分三个条件。`Ild_grade_d` 检查一级，`Ild_degree_d` 对一条箭头检查所有 $n\le m$，`Ild_path_d` 在已选投影族上逐站检查。
2. [Input](Input.lean)、[Tuple](Tuple.lean)、[EventualTables](EventualTables.lean) 处理查询、有限元组和最终稳定的理论表。给定稳定性和表的一致性，[`Ild_limit_d.projection_l`](ProjectionJump.lean) 把投射精确取像与没有跳跃联系起来。
3. [Hierarchy](Hierarchy.lean) 在内部有限次数上归纳。[`Ild_limit_d.criterion_l`](GradeCriterion.lean) 从极限反查站间条件。
4. [`Ild_path_d.iterate_l`](DegreeLimit.lean) 还要求起始行到各站有图，并给定实际生成参数。它给出极限层的理论、各入腿的次数性质和生成参数的像。

## 给定嵌入与后继时的移位

- [CopyBase](CopyBase.lean) 统一零次和完全初等复制的极限图。[CopyHistory](CopyHistory.lean) 从实际复制历史提取关系图。
- [ShiftAction](ShiftAction.lean) 与 [ShiftGeneration](ShiftGeneration.lean) 处理一次移位及其生成参数。[ShiftSuccessor](ShiftSuccessor.lean) 推进给定后继，[ShiftSquare](ShiftSquare.lean) 核对交换方块。
