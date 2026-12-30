# 模型内部的集合结构、公式程序与满足关系（`Model/SetTheory/Internal`）

[返回模型论总览](../../README.md) · [返回内模型总览](../../../SetTheory/InnerModel/README.md)

本目录（总入口 `YesMetaZFC.Model.SetTheory.Internal`）在任意满足 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 的集合论模型内部，形式化 **内部模型论（Internal Model Theory）** 的核心设施：包括集合结构码 $(X, R)$、模型内部有限指令公式码（允许非标准程序长度）、递归真值表与满足关系、宿主对象语言公式的自动编译、内部 Tarski–Vaught 判据，以及具备全内部代码分离/收集/统一化的可数（或 $\kappa$-小）传递初等壳。

这些设施是内模型（$\mathrm{OD}/\mathrm{HOD}$ 定义与 $\Sigma_1$ 凝聚）、Proper 力迫（$N[G] \prec H(\chi)[G]$ 提升）与大基数（内部超幂 Łoś 定理与迭代树复制）的共同基石。

---

## 1. 关联支撑子目录导航

| 同级子目录 | 核心职责 |
| --- | --- |
| [Source](../Source/README.md) | 传递源模型内部的基本运算、全内部分离、有界函数编码与小关系坍缩呈现 |
| [Relations](../Relations/README.md) | 编码关系模型中的函数复合、相对秩层历史、共同低层切片与内部可测超滤 |
| [Embedding](../Embedding/README.md) | 模型内部结构码之间的初等嵌入图 `Smap_d`、复合律、带谓词初等性及初等尝试树 |
| [Reflection](../Reflection/README.md) | 极限秩层中的满足关系与绝对性、内部 Skolem 闭包、唯一值弱 Skolem 图与内部 ZFC 模型证书 |
| [ReducedPower](../ReducedPower/README.md) | 内部函数代表族、滤子/超滤商结构码、全内部公式码的 Łoś 定理与跨模型超幂复制 |
| [DirectedSystem](../DirectedSystem/README.md) | 模型内部有限/可数定向初等系统、直接极限构造及 $\mathrm{ZF}+\mathrm{DC}$ 下的极限良基性 |
| [Types](../Types/README.md) | 典范序数/自然数公式编码、平坦真值表、较低秩层完整类型读取与前驱类型算子 |
| [EM](../EM/README.md) | Ehrenfeucht–Mostowski 项模型、弱 Skolem 取值商、测度不可分辨集与蓝图（blueprint）比较 |
| [Game](../Game/README.md)、[Demand](../Demand/README.md)、[Images](../Images/README.md)、[Truth](../Truth/README.md) | 大基数 $L(\mathbb{R}) \models \mathrm{AD}$ 主线所用的辅助博弈状态编码、奇祖先深度调度与策略实数图像传输 |

---

## 2. 本目录模块分组索引

### 2.1 内部公式指令码、递归真值表与宿主 AST 编译（仅需 $\mathrm{ZF}$）

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Theory.lean](Theory.lean) | 集合编码的赋值空间 $E = X^\omega$ 与单变量更新；由四类指令（二元关系、等号、或非 NOR、存在量词）组成的内部有限公式程序码；沿内部序数递归构造真值表的存在唯一性（`seval_exists_l`、`seval_unique_l`）与完整内部满足关系 `smdl_satisfaction_l`。 |
| [Countable.lean](Countable.lean) | `scode_numbering_l` 与 `scode_countable_l`：全体合法内部公式码集合到模型内部自然数 $\omega$ 的规范单射编号。 |
| [Support.lean](Support.lean) | `sbound_exists_l` 与 `ssat_agree_l`：证明每个内部有限公式程序引用的变量编号均有内部自然数上界（有限支撑），且两个赋值在支撑界内一致即保持真值。 |
| [FiniteSource.lean](FiniteSource.lean) | **`source_compile_l`** 与 **`source_satisfaction_l`**：将宿主对象语言（Project AST）中带任意有限参数的公式自动编译为模型内部的公式程序码，并证明内部满足关系与原公式相对化真值完全等价。 |
| [UniversalClosure.lean](UniversalClosure.lean) | 非标准内部公式程序的全称量词闭包、内部编码理论的模型性 `Smodels_d` 及其沿初等嵌入的正向保持。 |
| [TupleCode.lean](TupleCode.lean) & [SyntaxSource.lean](SyntaxSource.lean) | 内部公式程序在不同有序对编码（如 Kuratowski 对与平坦配对）之间的转换、真值保持，以及在传递子源和极限秩层中的语法绝对性。 |
| [OrdinalFoldSource.lean](OrdinalFoldSource.lean) & [FiniteTailSource.lean](FiniteTailSource.lean) | 典范序数配对、内部序数加法、有限尾长与序数折叠编码在传递子源及极限秩层 $V_\lambda$ 中的绝对性。 |
| [LowerSatisfaction.lean](LowerSatisfaction.lean) & [LargestSet.lean](LargestSet.lean) | 在较高层中读取较低秩层或幂集结构的内部满足关系，以及识别“结构中存在最大集合（如 $V_{\nu+1}$ 中的 $V_\nu$）”的内部指令及其语义。 |
| [FiniteRecordRelative.lean](FiniteRecordRelative.lean)、[FiniteSetCode.lean](FiniteSetCode.lean)、[FiniteSpaceBounded.lean](FiniteSpaceBounded.lean)、[FormulaRelation.lean](FormulaRelation.lean)、[FunctionCode.lean](FunctionCode.lean) | 固定元数记录与坐标块量词、有限序列空间的有界识别，以及传递集合上有界函数/关系的内部程序编码。 |

### 2.2 内部同构、Mostowski 坍塌与内部 Tarski–Vaught 初等性

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Extensionality.lean](Extensionality.lean) & [Quotient.lean](Quotient.lean) | 内部集合结构码的外延性保持及集合等价关系的规范商结构。语法标签使用标准段模块的[数码公式](../Nonstandard/StandardCut/Numeral.lean)。 |
| [Isomorphism.lean](Isomorphism.lean) | `smap_of_iso_l`：在 $\mathrm{ZF}$ 中通过内部强归纳证明，集合结构码之间的内部同构保持**全体内部公式码**（含非标准长度公式码）的真值。 |
| [Collapse.lean](Collapse.lean) & [CollapseCountable.lean](CollapseCountable.lean) | `mc_smaps_l`：将外延良基子结构的 Mostowski 传递坍塌接入内部同构接口，自动生成坍塌正逆映射的完整内部初等证书，并保持可数初等图的定义域。 |
| [TarskiVaught.lean](TarskiVaught.lean) & [TarskiVaughtSyntax.lean](TarskiVaughtSyntax.lean) | **`selem_iff_tv_l`**：在 $\mathrm{ZF}$ 中结合有限支撑性质（`Support.lean`），证明子结构码 $d$ 对大结构码 $c$ 满足全内部初等性 `Selem_d ω c d`（量化全部内部公式码与完整赋值 $X^\omega$）当且仅当满足有限参数下的内部 Tarski–Vaught 见证封闭条件。 |
| [SmallSkolemSyntax.lean](SmallSkolemSyntax.lean) & [TruthImage.lean](TruthImage.lean) | 初等嵌入在有限参数赋值与完整赋值之间的转换，以及隶属满单射嵌入对内部有限程序与有限赋值真值的保持。 |

### 2.3 可数 / $\kappa$-小传递初等壳与全内部代码分离、收集、统一化

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Hereditary.lean](Hereditary.lean) & [SmallHull.lean](SmallHull.lean) | 内部隶属结构的统一 Skolem 见证公式、全内部初等子模型向 $\Sigma_1$ 初等子结构（`S1_sub_d`）的对接（`s1_hull_l`，供 Jensen $\Sigma_1$ 凝聚直接调用），以及可数初等 $H(\chi)$ 子模型的一阶公式刻画。 |
| [SeparationHull.lean](SeparationHull.lean) & [SeparationTransport.lean](SeparationTransport.lean) | **`v_separation_hull_l`**：编译任意内部公式的分离实例代码，证明初等嵌入可回拉分离集；在 $\mathrm{ZFC}$ 下证明极限 $V_\alpha$ 层的可数传递初等壳满足**全体内部公式码的分离模式**。 |
| [CollectionCode.lean](CollectionCode.lean)、[Uniformization.lean](Uniformization.lean)、[UniformizationSource.lean](UniformizationSource.lean) | 编译全体内部公式的收集实例与统一化（Uniformization）函数图代码，在正则遗传小结构 $H(\chi)$ 中构造统一见证函数并沿初等嵌入回拉。 |
| [UniformizationHull.lean](UniformizationHull.lean) | **`h_uniform_hull_l`**：在 $\mathrm{ZFC}$ 中从任意可数种子自动选取正则 $H(\chi)$ 并构造可数传递初等壳，使所得可数传递模型**同时具备全体内部公式码的分离、收集与统一化能力**（直接供大基数源内部超幂的 Łoś 定理使用）。 |
| [ClosureLetters.lean](ClosureLetters.lean)、[BinaryDecode.lean](BinaryDecode.lean)、[MembershipSlice.lean](MembershipSlice.lean)、[NaturalBasis.lean](NaturalBasis.lean)、[RealTrace.lean](RealTrace.lean)、[Registration.lean](Registration.lean)、[RegularRankImage.lean](RegularRankImage.lean) | 服务于迭代树复制与实数吸收的有限闭包尝试树、见证位置配对字母、正则秩初等像及测试壳背景实数迹识别。 |

## 有界程序、商结构与一级查询

### 有界公式与参数

| 模块 | 数学内容 |
| --- | --- |
| [BoundedProgram](BoundedProgram.lean) | 带谓词的内部有界公式码 |
| [BoundedProgramAbsoluteness](BoundedProgramAbsoluteness.lean) | 内部有界真值的绝对性 |
| [BoundedProgramBuild](BoundedProgramBuild.lean) | 有界公式的实际指令构造 |
| [BoundedProgramFinite](BoundedProgramFinite.lean) | 内部有限实参的有界集合公式 |
| [BoundedProgramRange](BoundedProgramRange.lean) | 有限值集析取的语法证书 |
| [BoundedProgramSet](BoundedProgramSet.lean) | 有限赋值值集的语法核验 |
| [BoundedProgramSetCertificate](BoundedProgramSetCertificate.lean) | 值集编译证书的有界读取 |
| [BoundedProgramSource](BoundedProgramSource.lean) | 有界源码的内部编译 |
| [BoundedSourceCertificate](BoundedSourceCertificate.lean) | 固定源码的有界语法核验 |
| [BoundedUpdate](BoundedUpdate.lean) | 无需指定值域的赋值更新 |
| [FiniteRecordBounded](FiniteRecordBounded.lean) | 同一有界集合中的有限记录 |
| [FiniteSubsetImage](FiniteSubsetImage.lean) | 传递嵌入下内部有限序数的子集 |
| [FormulaFiniteRank](FormulaFiniteRank.lean) | 实际内部公式码的遗传有限秩 |
| [InputSlots](InputSlots.lean) | 给每个输入保留一个独立的高槽 |

### 商结构的编译与解释

| 模块 | 数学内容 |
| --- | --- |
| [QuotientApplication](QuotientApplication.lean) | 将实际实参代入内部译文 |
| [QuotientArguments](QuotientArguments.lean) | 名字解释中的参数与二元关系 |
| [QuotientCompilation](QuotientCompilation.lean) | 任意内部公式的名字翻译 |
| [QuotientFormula](QuotientFormula.lean) | 名字解释下可定义的关系 |
| [QuotientInstructions](QuotientInstructions.lean) | 名字程序的单行构造 |
| [QuotientInterpretation](QuotientInterpretation.lean) | 通过带参数的名字域解释原一阶公式 |
| [QuotientParameters](QuotientParameters.lean) | 名字程序的初始赋值 |
| [QuotientPredicate](QuotientPredicate.lean) | 给名字解释增加一份可定义谓词 |
| [QuotientProgram](QuotientProgram.lean) | 内部程序的名字赋值 |
| [QuotientRestriction](QuotientRestriction.lean) | 名字解释在可定义子结构上的限制 |
| [QuotientTags](QuotientTags.lean) | 名字结构中的有限标号与四元组 |

### 一级查询与可定义性

| 模块 | 数学内容 |
| --- | --- |
| [DefinableInterpretation](DefinableInterpretation.lean) | 在可定义的成员图上解释一阶公式 |
| [DefinableProgram](DefinableProgram.lean) | 在给定内部程序上继续编译 |
| [DefinableRange](DefinableRange.lean) | 可定义的截面族仍有可定义的隶属表 |
| [DefinableRelation](DefinableRelation.lean) | 无参数内部二元关系 |
| [SigmaOneDirected](SigmaOneDirected.lean) | 内部 Σ₁ 真值在有向并中的回读 |
| [SigmaOneImage](SigmaOneImage.lean) | 内部 Σ₁ 公式码的绝对性 |
| [SigmaOneMask](SigmaOneMask.lean) | 内部 Σ₁ 程序的存在前缀 |
| [SigmaOneMaskReading](SigmaOneMaskReading.lean) | 存在前缀的真值仅取决于未绑定的输入 |
| [SigmaOnePrefix](SigmaOnePrefix.lean) | 内部有限存在前缀的语法证书 |
| [SigmaOneProgram](SigmaOneProgram.lean) | 带谓词的内部 Σ₁ 公式码 |
| [SigmaOneRootsBounded](SigmaOneRootsBounded.lean) | Σ₁ 语法的有界证书 |
| [SigmaOneSetQuery](SigmaOneSetQuery.lean) | 从有限尾赋值读取 Σ₁ 集合参数 |
| [SigmaOneSetQueryCertificate](SigmaOneSetQueryCertificate.lean) | Σ₁ 集合参数编译的有界证书 |

### 载体与限制

| 模块 | 数学内容 |
| --- | --- |
| [HereditaryKP](HereditaryKP.lean) | 极限遗传片段的收集由同一小壳坍塌取得 |
| [MemberCut](MemberCut.lean) | 传递集合成员的实际诱导截面 |
| [PredicateCollapse](PredicateCollapse.lean) | 带谓词初等子结构的传递坍塌 |
| [RelativizationCorrect](RelativizationCorrect.lean) | 全部内部程序的限制翻译 |
| [WellFoundedSyntax](WellFoundedSyntax.lean) | 良基背景中，实际内部程序的原语言还原 |
