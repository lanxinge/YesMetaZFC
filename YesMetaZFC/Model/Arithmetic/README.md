# 算术模型、保守性与反推数学

[模型导览](../README.md) · [算术语法](../../Logic/Arithmetic/README.md) · [算术接口总表](../../../markdown/ARITHMETIC_STATUS.md)

从 [Arithmetic.lean](../Arithmetic.lean) 查看聚合入口。研究具体结论时可直接导入专题模块，例如 `YesMetaZFC.Model.Arithmetic.RCA0.Conservativity`。这里的数域可以非标准。名称带 `Omega` 或结论中明确要求标准数域的定理要单独使用。

[PA 非标准模型与标准系统](PA/README.md) · [RCA₀ 保守性与分离](RCA0/README.md)

## 数域与内部有限序列

- [Structure](Structure.lean)、[Q/Operations](Q/Operations.lean)、[PA/Induction](PA/Induction.lean) 和 [ISigma1/Induction](ISigma1/Induction.lean) 分别说明结构、基本运算和归纳假设。存在集合域时，从 [Z2/Reduct](Z2/Reduct.lean) 或 [ISigma1/Reduct](ISigma1/Reduct.lean) 读取相应数域。
- [PA/LinearOrder](PA/LinearOrder.lean)、[Minimum](PA/Minimum.lean) 与 [Division](PA/Division.lean) 分别处理线序、可定义最小数和带余除法。有界连接词见 [Bounded/Connectives](PA/Bounded/Connectives.lean)，有限闭包证书的模型解释见 [FiniteClosure/Model](PA/FiniteClosure/Model.lean)。
- [PA/Beta](PA/Beta.lean)、[BetaSequence](PA/BetaSequence.lean)、[HistoryUniqueness](PA/HistoryUniqueness.lean) 处理 β 读取、前缀和内部历史。内部长度仍是模型数。给定外部程序后，[PrimitiveRecursive/Totality](PrimitiveRecursive/Totality.lean) 的 `exists_unique_m` 覆盖模型中的全部输入。标准数码的对应使用 [Numeral](PrimitiveRecursive/Numeral.lean)，对象理论可证性使用 [Provability](PrimitiveRecursive/Provability.lean)。

## 选择正确的保守性结论

[Z2/Conservativity](Z2/Conservativity.lean) 抽象出同数域扩张所需的假设。在下列两个实例中，纯数公式、自由变量和局部假设均按相应翻译比较。使用一般定理时必须实际提供扩张证据。

| 实例 | 由模型到推导 |
| --- | --- |
| RCA₀ 对 IΣ₁ | [DeltaMinimality](RCA0/DeltaMinimality.lean) 处理最小扩张，[Conservativity](RCA0/Conservativity.lean) 的 `conservative_m` 给出双向推导。 |
| ACA₀ 对 PA | [Minimality](ACA0/Minimality.lean) 与 [Conservativity](ACA0/Conservativity.lean) 处理可定义集扩张及其一阶后果。 |
| 值域理解和弱 König 引理 | [RangeComprehension](ACA0/RangeComprehension.lean) 给出值域版本的推导等价。[WeakKoenig](ACA0/WeakKoenig.lean) 给出 ACA₀ 中的推导。反向分离分别见 [WKLSeparation](RCA0/WKLSeparation.lean) 和 [ACASeparation](RCA0/ACASeparation.lean)。 |

## 标准系统与非标准数域

[RCA0/OmegaClassification](RCA0/OmegaClassification.lean) 处理图灵理想和 Scott 集。[ACA0/OmegaClassification](ACA0/OmegaClassification.lean) 刻画跳跃闭性。分离模式与 Cantor 紧致性的 $\omega$ 模型等价见 [SeparationScheme](RCA0/SeparationScheme.lean)、[CantorSentence](RCA0/CantorSentence.lean)。

给定可数 Scott 集时，沿 [Scott/Tree](PA/Scott/Tree.lean)、[HenkinConsistency](PA/Scott/HenkinConsistency.lean)、[StandardSystem](PA/Scott/StandardSystem.lean) 读到 [`scott_iff_m`](PA/Scott.lean)。它联系可数 Scott 集与可数非标准 PA 模型的标准系统。反推数学接口见 [RCA0/StandardSystem](RCA0/StandardSystem.lean)。

[Overspill](PA/Overspill.lean) 给出真截面上的溢流和欠留。[Friedman/Transfer](PA/Friedman/Transfer.lean) 与 [Friedman](PA/Friedman.lean) 处理真初段自嵌入。[Tennenbaum](PA/Tennenbaum.lean) 和 [TennenbaumMul](PA/TennenbaumMul.lean) 讨论运算的可计算性限制。
