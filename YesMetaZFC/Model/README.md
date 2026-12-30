# 模型论底座、内部满足关系与 ZFC 模型构造

本目录（`YesMetaZFC/Model/`）集中了项目的模型论基础设施与具体集合论模型构造，涵盖：
1. **通用多排序模型论底座**：相对化语义代数、结构同态与初等嵌入、Tarski–Vaught 判据、归纳闭包与 Skolem 壳、约化积/同层超幂与 Łoś 定理，以及可选的二阶谓词域接口；
2. **ZF 内部的模型论（Internal Model Theory）**：有限公式 Lévy 反射、模型内部编码的集合结构与递归满足关系、典范序数/自然数公式编码、内部 Skolem 壳与内部可数/$\kappa$-小初等子模型；
3. **ZFC 具体模型与一致性证明**：良基有根小图双模拟商模型（`Model.SmallGraph`）、完备布尔代数上的布尔值名称模型（`Model.Boolean`），以及地模型内部名称的力迫泛型扩张（`Model.Forcing`）；
4. **Woodin $\Omega$-逻辑与集合论复宇宙**：任意 $\mathrm{ZF}$ 地模型内部的 $\Omega$-后承布尔力迫语义、非紧致性与真类 Woodin 基数下的集合力迫不变性（`Model.SetTheory.OmegaLogic`），以及脱殊复宇宙、Gitman–Hamkins 复宇宙八公理模型、类塌缩反证与保 $\mathrm{ZFC}$ 复复宇宙自观察模型（`Model.SetTheory.Multiverse`）。

---

## 1. 模块导入入口总览

[算术模型](Arithmetic/README.md) · [集合论语义](SetTheory/README.md) · [Zermelo 稳定树模型](Zermelo/README.md) · [ZF 秩模型与 ZFC 解释](ZFC/README.md)

树模型的 ZF 公理与外延商分别见 [ZF/Axioms](ZF/Axioms.lean)、[ZF/Quotient](ZF/Quotient.lean)。一般截面上的溢流见 [Nonstandard/CutSpill](Nonstandard/CutSpill.lean)，内部自然数的算术约化见[集合论模型导览](SetTheory/README.md)。

`import YesMetaZFC.Model` 汇集了通用语义底座与力迫层入口；Henkin 完备性、关系解释消元和具体集合论模型构造可按需导入：

| 模块职责 | 导入入口 | 源码目录/文件 |
| --- | --- | --- |
| **通用相对化语义、超幂与力迫汇总** | `YesMetaZFC.Model` | [Model.lean](../Model.lean) |
| **一阶结构语义、同态、初等性、Skolem 壳与有界绝对性** | `YesMetaZFC.Model.FirstOrder` | [FirstOrder.lean](FirstOrder.lean) |
| **二阶、高阶与无穷逻辑语义** | `YesMetaZFC.Model.SecondOrder`、`HigherOrder`、`Infinitary` | [SecondOrder.lean](SecondOrder.lean) |
| **Henkin 构造与一阶强完备性** | `YesMetaZFC.Model.Henkin` | [Henkin.lean](Henkin.lean) |
| **关系解释、阶段扩张、模型闭包与跨阶段传输** | `YesMetaZFC.Model.Interpretation` | [Interpretation.lean](Interpretation.lean) |
| **集合论隶属结构、Lévy 反射与内部模型编码** | `YesMetaZFC.Model.SetTheory` | [SetTheory.lean](SetTheory.lean) |
| **非标准集合论模型、标准初段与内部后继轨迹** | `YesMetaZFC.Model.SetTheory.Nonstandard` | [Nonstandard.lean](SetTheory/Nonstandard.lean) · [StandardCut.lean](SetTheory/Nonstandard/StandardCut.lean) |
| **Woodin $\Omega$-逻辑语义、非紧致性与力迫不变性** | `YesMetaZFC.Model.SetTheory.OmegaLogic` | [OmegaLogic.lean](SetTheory/OmegaLogic.lean) · [OmegaLogic/README.md](SetTheory/OmegaLogic/README.md) |
| **脱殊复宇宙、Gitman–Hamkins 复宇宙与复复宇宙** | `YesMetaZFC.Model.SetTheory.Multiverse` | [Multiverse.lean](SetTheory/Multiverse.lean) · [Multiverse/README.md](SetTheory/Multiverse/README.md) |
| **原生小图 ZFC 模型与一致性证明** | `YesMetaZFC.Model.SmallGraph` | [SmallGraph.lean](SmallGraph.lean) |
| **通用布尔值一阶语义及二值原生对应** | `YesMetaZFC.Model.Boolean.Native` | [Boolean/Native.lean](Boolean/Native.lean) |
| **任意完备布尔代数上的标准布尔值 ZFC 模型** | `YesMetaZFC.Model.Boolean` | [Boolean/ZFC.lean](Boolean/ZFC.lean) |
| **力迫偏序、内部名称泛型商、CH 独立性与支撑迭代** | `YesMetaZFC.Model.Forcing` | [Forcing/README.md](Forcing/README.md) · [INDEX.md](Forcing/INDEX.md) |
| **纯隶属语言 ZFC 的阶段扩张与原规格对应** | `YesMetaZFC.Model.ZFC.Pure` | [ZFC/Pure.lean](ZFC/Pure.lean) |

---

### 从推导到模型，再到解释

[Henkin/Construction](Henkin/Construction.lean)、[CanonicalModel](Henkin/CanonicalModel.lean) 和 [TruthLemma](Henkin/TruthLemma.lean) 给出典范模型的构造及真值引理。强完备性见 [StrongCompleteness](Henkin/StrongCompleteness.lean)，带自由上下文的版本见 [OpenCompleteness](Henkin/OpenCompleteness.lean)。需要可数语法编码及公平调度时另查 [SyntaxNatCoding](Henkin/SyntaxNatCoding.lean)。

解释一个关系语言时，先读 [RelationalTranslation](Interpretation/RelationalTranslation.lean) 和 [RelationalSemantics](Interpretation/RelationalSemantics.lean)。跨阶段复用已有的解释和闭性时查 [RelationalTransfer](Interpretation/RelationalTransfer.lean)、[ModelClosure](Interpretation/ModelClosure.lean) 及 [DefinitionChain](Interpretation/DefinitionChain.lean)。从语义可靠性回到句法推导还需对应的完备性或消元证明。

## 2. 通用模型论底座（`import YesMetaZFC.Model`）

通用底座默认兼容标准的一阶结构 `FirstOrder.Structure` 与满足关系 `Theory.Models`，同时支持将“语义背景”、“符号解释”与“语法视角”显式解耦。所有结构、模型公理与可选能力均采用显式记录/参数传递，不依赖隐式全局 typeclass。

| 架构层次 | 核心接口与已证明性质 |
| --- | --- |
| [上下文语义代数](Semantics/Instances.lean) | `Sem_context` 提供上下文映射、谓词、等同与量词操作；`Sem_algebra` 组装这些数据供公式求值。项映射 `Tm_map` 与公式映射 `Sem_map` 分离，项保持无需依赖公式保持条件。`Native.algebra` 与 `Native.interpretation` 为任意签名和标准一阶结构提供默认 Tarski 语义解释（`Native.tm_eq`、`fm_eq`）；`Ast.algebra` 精确恢复对象语言 AST 自身。 |
| [项与谓词代入](Semantics/Substitution.lean) | 区分项代入 `Tm_substitution` 与完整谓词代入，证明项、参数列与公式的代入交换律（量词下显式使用 `liftBound`），并核验 `Native` 与 `Ast` 两个实例的 `Sem_action` 恒等与复合律。 |
| [相对模型性与可靠性](Semantics/Background.lean) | `Sem_background` 描述背景上下文与成立判断，`Sem_model 𝒱` 给出当前结构的函数/关系解释，`Sem_model.models` 逐公理解释理论。`Sem_rules` 的 Hilbert 六规则可靠性证书已在 `Native` 与 `Ast` 实例中完整实现（`proof_sound`、`derives_sound`）。 |
| **原生与相对一致性** | `Native.models_iff` 连接标准模型性，`Native.consistent` 直接由模型公理证据导出 `Derives.Consistent`。`Ast.background U` 以理论可证性 `Provable U` 作为成立判断，`derives_transfer` 在背景理论内回放标准推导；通用一致性出口为 `Sem_rules.consistent_of_models`。 |
| [可选语法与证明视角](Semantics/Predicates.lean) | `Syntax_view` 保留标准语法像的注入与代入作用，`Proof_view` 仅要求标准证明的前向表示（`Proof_view.has_proof` 表示存在被接受证明码的外部存在性，不冒充背景内部量词）。 |
| [可选二阶谓词域](Semantics/Predicates.lean) & [Full 实例](SecondOrder/Full.lean) | `Predicate_domain` 将可量化关系对象与背景谓词分离；`Full` 相对于所选谓词域定义。`SecondOrder.Full.structure_of` 使用载体上的全体外部谓词构成同层默认满二阶实例，并由 `satisfies_iff` 连接标准二阶满足关系。 |
| [结构映射与同构](FirstOrder/Morphism.lean) | 按条件强弱分层：`Env.map`（仅载体映射）、`Fn_map`（保持函数求值）、`Str_emb`（单射且双向保持关系，保持无量词公式）、`Str_iso`（携带显式逆映射，保持全部一阶公式）。`LevyEmbedding` 直接扩展 `Str_emb` 并附加有界见证回拉。 |
| [初等嵌入](FirstOrder/Elementary.lean) & [子结构](FirstOrder/Substructure.lean) | `Str_emb.Elementary_m` 保持带任意有限参数的全部公式；`Substructure_m` 定义各排序非空且对函数封闭的子集，构造限制结构 `structure_m` 与包含映射 `incl_m`，并证明无选择的 Tarski–Vaught 判据 `tarski_vaught_m`。 |
| [任意指标归纳闭包](Closure.lean) | `RuleFamily_l` 独立于逻辑语言，支持任意排序、载体、规则元数及输入指标宇宙；`Closure_l` 构造归纳闭包并证明最小性、单调性、幂等性、规则族合并与重编号性质。 |
| [Skolem 壳](FirstOrder/Skolem.lean) | `Skolem_m` 显式携带存在公式成立时的见证函数；`hull_m` 对任意多排序结构及生成子集构造**同 universe 层级**的初等子结构，`hull_with_m` 支持同时对任意额外运算族封闭。 |
| [约化积与 Łoś 定理](ReducedProduct/Los.lean) | 任意签名与同层结构族上的滤子截面商 `Germ_l`；`los_iff_witness_m` 证明完整 Łoś 定理成立当且仅当满足大集存在见证拼接条件 `Witness_m`。 |
| [同层超幂](Ultrapower.lean) | 恒定结构族上的超幂 `Ultrapower.structure_m`，**输入与输出保持同一 `Structure` universe 层级**（无 `ULift` 升层）；包含对角初等嵌入、理论保持及主超滤下的显式同构 `principal_iso_m`。 |

### 2.1 结构映射、Skolem 壳与超幂的设计边界

- **映射条件的最小化拆分**：
  - 项与参数列求值保持仅消费 `Fn_map`（载体映射与函数解释交换）；
  - 原子及无量词公式双向保持仅消费 `Str_emb`（各排序单射 + 函数保持 + 关系双向保持）；
  - 有界量词双向保持额外消费有界见证回拉（`LevyEmbedding`），不混入普通嵌入定义。
- **Skolem 壳（`YesMetaZFC.Model.FirstOrder.Skolem`）的选择边界**：
  - 调用方传入显式见证系统 `F : Skolem_m ℳ` 与生成谓词 `A`，`F.hull_m A` 返回作为原载体子类型的初等子结构（`F.hull_elementary_m A`），即使 `A` 为空也由恒真公式的零元见证保证各排序非空。
  - 库中不通过宿主 `Classical.choose` 为任意抽象结构无条件构造全局不可计算的 `Skolem_m`；调用方应提供可定义的见证系统（如集合论中的良序最小见证）或显式传入所需的选择假设。
- **超幂与 Łoś 定理（`YesMetaZFC.Model.Ultrapower`）的宇宙与选择边界**：
  - 对固定的指标类型 `I : Type x` 与结构 `ℳ : Structure.{u,v,w,max x y} σ`，超幂 `Ultrapower.structure_m ℳ U` 严格保持在 `Structure.{u,v,w,max x y} σ`。
  - Łoś 定理的量词步骤明确消费见证拼接条件 `Witness_m`（可通过显式见证数据 `witness_of_data_m` 或局部选择假设 `witness_of_choice_m` 提供）；主超滤 `Filter.point_l i` 则无需任何选择假设即可构造与原模型的显式同构 `principal_iso_m`。

---

## 3. ZF 内部的模型论：反射、内部满足关系与初等子模型

在力迫法（如 Proper 力迫的 $N[G] \prec H(\chi)[G]$ 提升）、内模型（如 $\mathrm{OD}/\mathrm{HOD}$ 与 $\Sigma_1$ 凝聚）与大基数理论中，需要在**集合论模型 $\mathcal{M}$ 内部**编码集合结构、全部一阶公式（含非标准长度公式码）、满足关系与初等子模型。这部分设施位于 `YesMetaZFC/Model/SetTheory/`。

### 3.1 ZF 中的有限公式 Lévy 反射（[LevyReflection.lean](SetTheory/LevyReflection.lean)）

在不假设任何额外大基数或反射公理、不要求背景选择公理或外部良基性的前提下，仅用 **$\mathrm{ZF}$**（通过收集统一见证界并沿模型内部 $\omega$ 递归取并）：
- `ZF.lr_finite_l`：对任意给定的有限对象公式族及任意内部集合 $A$，构造包含 $A$ 的累积层 $V_\alpha$，使该公式族对 $V_\alpha$ 内的**全部参数赋值**同时保持真值。
- `ZF.lr_reflect_l`：单公式便捷入口，自动收集其全部量词子公式并反射到某个 $V_\alpha \supseteq A$：

```lean
obtain ⟨α, X, hLayer, hA, hReflect⟩ := SetTheory.ZF.lr_reflect_l I hZF φ hClosed A
-- X 是累积层 V_α，满足 A ⊆ X；hReflect 对 X 中的所有有限参数赋值同时成立。
```

### 3.2 模型内部编码的集合结构与满足关系（[SetTheory/Internal.lean](SetTheory/Internal.lean)）

在任意 $\mathrm{ZF}$ 模型内部，一个**集合结构码**是模型内的有序对 $c = (X, R)$，其中 $X \neq \emptyset$ 且 $R \subseteq X \times X$ 为二元关系图（`smdl_membership_l` 自动为任意非空内部集合构造标准隶属结构码）。
- **内部公式指令码**：一条内部公式码是模型内部的有限指令序列加根行号（长度与变量编号属于模型自身的 $\omega$，允许在外部非标准）。四类基本指令为：**二元关系、等号、或非（NOR）、存在量词**。`scode_exists_l` 在显式幂集乘积界上分离出全体合法公式码集合 $C$。
- **内部真值表与满足关系**：赋值空间为模型内部的函数集 $E = X^\omega$。沿内部序数递归构造真值表后，`smdl_satisfaction_l` 在 $\mathrm{ZF}$ 中给出完整的内部满足关系图 $S$ 及四类 Tarski 递归方程（`ssat_rel_l`、`ssat_eq_l`、`ssat_nor_l`、`ssat_exists_l`）：

```lean
obtain ⟨c, R, hModel, hRelation⟩ :=
  SetTheory.Internal.smdl_membership_l I hZF hX
obtain ⟨C, E, S, hCodes, hAssignments, hGraph, hSat⟩ :=
  SetTheory.Internal.smdl_satisfaction_l I hZF hω hModel
-- C（全体合法内部公式码）、E（赋值空间 X^ω）、S（满足关系图）均为模型内部的集合。
```

- **宿主对象语言公式向内部程序码的编译**（[FiniteSource.lean](SetTheory/Internal/FiniteSource.lean)）：`source_compile_l` 与 `source_satisfaction_l` 将宿主 AST 中的任意 `FreeClosed` 公式编译为模型内部的程序码，并自动证明内部满足关系与原公式相对化语义的等价性。

### 3.3 典范序数配对与公式自然数编码（[CanonicalCode.lean](SetTheory/Types/CanonicalCode.lean)）

在纯 $\mathrm{ZF}$ 中（无需选择公理），利用“最大坐标 $\to$ 第一坐标 $\to$ 第二坐标”的典范良序定义序数配对 `Oc_pair_d a b c`，并通过内部 $\omega$ 递归将任意内部有限长度的序数序列 $F : n \to \mathrm{Ord}$ 折叠编码为单个序数（自然数序列的编码仍落在内部 $\omega$ 中）：

| 核心接口 | 已形式化的性质（背景仅需 $\mathrm{ZF}$） |
| --- | --- |
| `oc_pair_exists_l`、`oc_pair_unique_l`、`oc_pair_injective_l` | 典范序数配对在整个 $\mathrm{Ord} \times \mathrm{Ord}$ 上的总性、唯一性与单射性 |
| `oc_seq_exists_l`、`oc_seq_injective_l`、`oc_seq_natural_l` | 任意内部有限序数序列（含非标准长度）的单射编码与前缀归纳解码；自然数序列编码仍在 $\omega$ 内 |
| `sc_num_exists_l`、`sc_num_injective_l`、`sc_num_tables_l` | 全体内部公式码 `(程序, 根行号)` 到模型内部自然数 $\omega$ 的规范单射编号及互逆集合表 |
| [CanonicalSatisfaction](SetTheory/Types/CanonicalSatisfaction.lean)：`sc_sat_decode_l`、`source_nat_satisfaction_l` | 自然数公式码上的满足关系与原内部满足关系精确等价，并直接对接宿主对象语言公式 |

### 3.4 内部 Skolem 壳与内部初等子模型（[RankSkolem.lean](SetTheory/Reflection/RankSkolem.lean)、[ElementaryTrace.lean](SetTheory/Embedding/ElementaryTrace.lean)）

- **内部 Tarski–Vaught 定理**（[TarskiVaught.lean](SetTheory/Internal/TarskiVaught.lean)：`selem_iff_tv_l`）：在 $\mathrm{ZF}$ 中证明，子结构码 $d$ 初等于大结构码 $c$（`Selem_d ω c d`，对全部内部公式码与全部内部赋值 $X^\omega$ 保持真值）当且仅当满足内部 Tarski–Vaught 存在见证条件。
- **内部可数 / $\kappa$-小初等子模型**（`ssk_hull_l`、`selem_hull_l`、`selem_hull_bound_l`）：在 $\mathrm{ZFC}$ 中，对任意内部集合结构码及可数（或 $\kappa$-小）种子子集 $A \subseteq X$，自动构造内部 Skolem 选择图与最小闭包 $N$，返回满足完整内部初等性 $d \prec c$ 的可数（或 $\kappa$-小）初等子模型：

```lean
obtain ⟨N, d, S, hSubstructure, hSeed, hCountable, hElementary⟩ :=
  SetTheory.Internal.selem_hull_l I hZFC hω hModel hSeedSubset hSeedCountable
-- d 是载体为 N（满足 A ⊆ N ⊆ X）的内部子结构码，在模型内部可数，
-- 且 hElementary 对全体内部公式码（含非标准公式码）及内部赋值成立。
```

在此基础上，`selem_hull_collapse_l` 自动接合 Mostowski 传递坍塌与返回原结构的完整内部初等嵌入；[UniformizationHull.lean](SetTheory/Internal/UniformizationHull.lean) 的 `h_uniform_hull_l` 从可数种子自动选取正则 $H(\chi)$ 并构造同时满足全体内部代码分离、收集与统一化的可数传递壳。

### 3.5 Woodin $\Omega$-逻辑与集合论复宇宙（[OmegaLogic/README.md](SetTheory/OmegaLogic/README.md)、[Multiverse/README.md](SetTheory/Multiverse/README.md)）

基于上述内部公式编码、递归满足关系与力迫泛型商，本目录进一步构建了现代集合论基础中的两套高阶语义框架：

- **Woodin $\Omega$-逻辑**（`import YesMetaZFC.Model.SetTheory.OmegaLogic`）：
  - 以内部完备布尔代数顶元对规范地参数名称的力迫定义秩层后承 `Ol_valid_d`，并通过正则开区间完备化建立可数地模型上的实际泛型判据（`ol_valid_generic_l`、`ol_generic_valid_l`）。
  - 在纯 $\mathrm{ZF}$ 中无选择构造 $V_{\omega+\omega}$ 最终后继理论与极限层闭句，证明 **$\Omega$-后承的内部非紧致性**（`ol_noncompact_l`）及**任意集合力迫下的向上保持**（`ol_valid_forces_l`、`ol_valid_extension_l`）。
  - 在 $\mathrm{ZFC}$ + 真类个 Woodin 基数（`Wd_proper_d`）下，结合全平稳塔吸收小偏序泛型与 Woodin 高度传递坍塌，证明 **$\Omega$-逻辑集合力迫不变性定理**（`ol_from_forces_l`、`ol_forcing_l`）。
- **集合论复宇宙与复复宇宙**（`import YesMetaZFC.Model.SetTheory.Multiverse`）：
  - 定义地模型生成的脱殊复宇宙 `Gm_reach_d` 并给出可数地模型上 $\mathrm{CH}$ 与 $\neg\mathrm{CH}$ 的一步分裂（`gm_ch_split_l`）。
  - 完整形式化 Gitman–Hamkins 复宇宙八条公理 `Mv_axioms_d`；在 `Consistent ZFC` 前提下，通过尾超滤超幂可数初等壳、非标准 $\omega$ 下降链型、观察者内部真值表饱和性、可数传递副本与固定标准系统带参往返同构，证明小图背景中的外部可数可计算饱和 $\mathrm{ZFC}$ 世界族满足全部八条公理（**`gh_model_exists_l`**）。
  - 用可定义类塌缩 $\mathop{\mathrm{Col}}\nolimits(\omega, V^M)$ 证明漏掉“保 $\mathrm{ZFC}$”限制的字面版类力迫公理破坏 $\mathcal{P}(\omega)$（**`mv_collapse_bad_poset_l`**，因此字面版第一层复宇宙与复复宇宙均无模型）；补齐保 $\mathrm{ZFC}$ 限制后，通过一阶观察证书与有限理论片段的非标准溢出构造出**自观察的单元素复复宇宙模型**（**`mm_model_exists_l`**）。

---

## 4. 原生小图 ZFC 模型与一致性（`import YesMetaZFC.Model.SmallGraph`）

为了在 Lean 元层**无条件**（不假设模型存在或一致性前提）证明纯隶属语言 ZFC（`PureModel.theory`）的一致性，`YesMetaZFC.Model.SmallGraph` 通过良基有根小图模双模拟（bisimulation）直接构造了 ZFC 模型：

| 模块 | 构造与已证明结论 |
| --- | --- |
| [SmallGraph/RootSum.lean](SmallGraph/RootSum.lean) | 有根隶属图 `SG_graph` 及双模拟等价关系（`bs_refl`、`bs_symm`、`bs_trans`）；证明根成员匹配 `bs_children` 与商隶属关系的良定义性 `mem_congr`。任意小指标图族的不交并添根运算 `root_sum`；证明各分量良基时并合图仍良基（`sum_wf`），定义良基有根小图类 `WF_graph`。 |
| [SmallGraph/Sets.lean](SmallGraph/Sets.lean) | 良基有根小图模双模拟的商类型 `SG_set` 与商隶属关系 `mem`；证明外延性 `ext`、商隶属良基性 `mem_wf` 及每个集合的小成员呈现 `small_presentation`。 |
| [SmallGraph/Choice.lean](SmallGraph/Choice.lean) | 分离（通过节点子类型）、幂集（遍历小节点域上的全部谓词 `G.Domain → Prop`）、配对、并集与任意二元关系的收集（`collection`）。 |
| [SmallGraph/Infinity.lean](SmallGraph/Infinity.lean) & [Choice.lean](SmallGraph/Choice.lean) | 以单位元列表长度构造有限序数与无穷图 `omega_graph`；由商隶属良基性导出基础公理 `foundation`，并在小呈现上构造两两不交非空族的选择集 `choice`。 |
| [SmallGraph/ZFC.lean](SmallGraph/ZFC.lean) | **`sg_models_zfc`** 逐条核验 ZFC 全部固定公理与带任意有限参数的分离/收集模式；**`zfc_consistent`** 调用 `Native.consistent` 直接给出 `Derives.Consistent PureModel.theory []`。 |

**类型层级（Universe）控制**：每个小图的节点域及并合指标固定在 `Type u`，图类型 `WF_graph.{u}` 与商集合载体 `SG_set.{u}` 固定在 `Type (u+1)`。分离、幂集与图并合运算均不抬高小节点宇宙 `Type u`。

---

## 5. 完备布尔代数上的布尔值 ZFC 模型（`import YesMetaZFC.Model.Boolean`）

`YesMetaZFC.Model.Boolean` 提供任意一阶签名上的通用布尔值语义，并对任意完备布尔代数构造满足 ZFC 的标准布尔名称模型：

| 模块 | 构造与已证明结论 |
| --- | --- |
| [Boolean/Algebra.lean](Boolean/Algebra.lean) | 按强度分层的偏序与布尔代数结构（`PO_bot`、`CS_order`、`Sup_order`、`BA_alg`、`CB_alg`），以及命题完备布尔代数实例 `prop_algebra`。 |
| [Boolean/Semantics.lean](Boolean/Semantics.lean) & [Soundness.lean](Boolean/Soundness.lean) | 布尔值结构 `BV_str`、公式布尔求值器 `value`、代入定理 `value_substitute`、等词同余以及全部 27 类 Hilbert 逻辑公理与 6 条推导规则的布尔值可靠性（接入 `Sem_rules`）。 |
| [Boolean/Native.lean](Boolean/Native.lean) | 在 `prop_algebra` 上恢复标准二值 Tarski 满足关系与 `Theory.Models`（`native_value`、`native_models`）。 |
| [Boolean/Equality.lean](Boolean/Equality.lean) & [Maximum.lean](Boolean/Maximum.lean) | 带布尔边标签的良基小图名称 `BV_graph`、布尔等号 `bv_eq` 与布尔隶属 `bv_mem` 的递归定义、等价同余与外延性；小节点层级下的名称混合 `mix`、不交细化与存在量词最大值原理 `maximum`。 |
| [Boolean/Closure.lean](Boolean/Closure.lean) — [Choice.lean](Boolean/Choice.lean) | 布尔名称上的分离、幂集、并集、配对、收集、沿呈现图归纳的基础公理、无穷公理及模布尔等同的选择集构造 `choice`。 |
| [Boolean/ZFC.lean](Boolean/ZFC.lean) | **`bv_models_zfc`** 对任意完备布尔代数 `𝔹 : CB_alg B` 证明 `(name_model 𝔹).models PureModel.theory`；在 `prop_algebra` 上实例化可靠性即得 **`Boolean.zfc_consistent`**。 |

```lean
-- 对任意完备布尔代数 𝔹（无任何额外模型存在或大基数假设）：
bv_models_zfc {B : Type u} (𝔹 : CB_alg B) : (name_model 𝔹).models PureModel.theory
```

---

## 6. 一致性证明出口与可信边界

小图模型和布尔值模型分别给出下面两条 ZFC 一致性证明。两条都直接利用可靠性，无需先把理论做自然数枚举或调用 Henkin 完备性。

```text
1. 具体二值模型 (如 sg_models_zfc)    + 标准推导可靠性 (Derives.sound)  ==> Derives.Consistent T []
2. 非平凡布尔值模型 (如 bv_models_zfc) + 布尔值推导可靠性 (Boolean/Soundness) ==> Derives.Consistent T []
```

- **无自定义公理或 `sorry`**：全目录关键接口经原始依赖审计，不含 `sorryAx` 或任何自定义句法公理，仅依赖 Lean 标准内核公理 `propext`、`Quot.sound` 与 `Classical.choice`（详细审计记录见 [UNIFIED_VERIFICATION.md](../../markdown/UNIFIED_VERIFICATION.md#当前-lean-公理边界)）。
- **对照参考**：
  - 类型宇宙层级规则参考 [Lean 4 Universe Reference](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/)；
  - 初等映射接口设计可对照 Mathlib 的 [`ElementaryMaps`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/ElementaryMaps.html)（本库独立实现，不引入 Mathlib 依赖）；
  - 布尔值模型可对照 Han & van Doorn 的 [*A Formal Proof of the Independence of the Continuum Hypothesis*](https://arxiv.org/abs/1904.10570)。
