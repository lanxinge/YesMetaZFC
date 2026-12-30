# 序数、递归和编码

[集合论](../README.md) · [序数入口](../Ord.lean) · [基数与共尾度](../Card/README.md)

序数指背景结构中的集合。基础性质从 [Basic](Basic.lean) 进入。给定一个外部公式参数时，先核对其在对象模型中的可定义性，再选择归纳或递归接口。

## 从归纳到序数算术

| 任务 | 入口 |
| --- | --- |
| 选最小反例、分情况归纳 | [DefinableMinimum](DefinableMinimum.lean)、[Induction](Induction.lean)、[Natural](Natural.lean) |
| 在序数上递归 | [Recursion](Recursion.lean) 处理全序数递归，[Accumulation](Accumulation.lean) 处理需要读取早期结果的递归。一般良基关系见 [WellFounded/Recursion](../WellFounded/Recursion.lean)。 |
| 由良序恢复序型 | [OrderType](OrderType.lean)、[Arithmetic/Order](Arithmetic/Order.lean) 与 [Arithmetic/Isomorphism](Arithmetic/Isomorphism.lean) |
| 处理加、乘、幂 | [公式](Arithmetic/Syntax.lean)、[递归方程](Arithmetic/Recursion.lean)、[代数律](Arithmetic/Algebra.lean)、[比较与分解](Arithmetic/Comparison.lean)。交换律的边界见 [Noncommutative](Arithmetic/Noncommutative.lean)。 |
| 正规函数及不动点 | [Normal](Normal.lean)、[算术正规性](Arithmetic/Normal.lean)、[FixedPoint](Arithmetic/FixedPoint.lean)、[CommonFixedPoint](Arithmetic/CommonFixedPoint.lean) |
| Cantor 正规形 | [Basic](Arithmetic/CantorNormalForm/Basic.lean) 解释带上界和一般的公式，[CantorNormalForm](Arithmetic/CantorNormalForm.lean) 给出存在与唯一性。 |

## 把有限参数编码为序数

[CanonicalPairing](CanonicalPairing.lean) 固定序数对的次序。[Code/Pair](Code/Pair.lean) 和 [Enumeration](Code/Enumeration.lean) 处理坍塌值和枚举初段。[Prefix](Code/Prefix.lean) 递归折叠前缀，[Sequence](Code/Sequence.lean) 处理内部有限序数列。解码正确性和参数排序另查 [FiniteSequenceParsing](FiniteSequenceParsing.lean) 与 [FiniteParameterOrder](FiniteParameterOrder.lean)。

将自然数上的证书搬到较弱的传递模型时，分别检查 [NaturalBound](Code/NaturalBound.lean)、[FiniteCertificate](Code/FiniteCertificate.lean) 和 [NaturalReflection](Code/NaturalReflection.lean) 的坐标界、证书和下传条件。内部有限长度可以是非标准模型中的自然数。
