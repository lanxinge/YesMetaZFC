# 浅反射企划

> 本文记录早期实验。当前的安装、导入和可用命令见 [YesMetaZFCMathlib 使用手册](../MathlibBridge/README.md) 和[浅反射战术导览](../YesMetaZFC/Tactic/Shallow/README.md)。包名与依赖版本由 [MathlibBridge/lakefile.toml](../MathlibBridge/lakefile.toml) 指定。

**首要目标是让下游项目在 YesMetaZFC 的一阶模型中直接使用 mathlib 定理。** 下游为内部集合、函数、关系和代数结构提供一次解释。此后，同一类目标可以直接使用已有的 mathlib 定理、记号和战术。每多用一条定理，理想成本是一行应用。

## 从下游的证明开始

给定模型中的单射图 `F : A → B`、两个内部子集 `X,Y ⊆ A` 和对应的内部像集 `U,V`，希望一次得到

$$
U\subseteq V \iff X\subseteq Y,\quad
U\cap V=\varnothing \iff X\cap Y=\varnothing,\quad
U=V \iff X=Y.
$$

以下是独立原型中经过 Lean 检查的证明正文。下游给出单射证据 `hf`、包含证据 `hx, hy`、像集的成员刻画 `hu, hv`，以及最后一项所需的外延性 `hE`。

```lean
have x := elements_l hx
have y := elements_l hy
have u := x.image_l hf.1 hu
have v := y.image_l hf.1 hv
have hi := (inj_l hf.1).mp hf.2
refine ⟨?_, ?_, ?_⟩
· read_setsₛ [u, v] [x, y] using Set.image_subset_image_iff hi
· read_setsₛ [u, v] [x, y] using Set.disjoint_image_iff hi
· read_setsₛ [u, v] [x, y] using Set.image_eq_image hi
```

三个集合关系的读法只需各证明一次。`read_setsₛ` 按给定的证据对改写目标，再把剩余命题交给 `exact`。它没有内置上述三条 mathlib 定理的名字。可传入能证明同一目标的下游自定义引理。若没有现成像集，示例用 KP 的有界分离在 `B` 内构造 `U,V`，再用一份 `set_predicate` 声明把存在性和三条等价合成闭句，已验证到 `Project.Derives KP`。

只使用适配层时，下游示例的最小导入和名字空间如下。也已检查先 `import Mathlib` 再导入适配器的文件，可以在没有外延性假设时证明上述不交等价。

```lean
import ShallowMathlib

open YesMetaZFC.SetTheory.MathlibPilot
open YesMetaZFC.SetTheory.Points
```

**首期的工作重点是消除五行公共准备。** 给定 `hf, hx, hy, hu, hv`，让战术从目标倒推所需的载体、点、集合和图解释。已有读法时优先处理模型谓词。只在下游需要分离模式、一阶公式、语义后承或正式推导时才启动相应的生成器。

## 依赖与接口

| 使用位置 | 提供什么 | 依赖边界 |
| --- | --- | --- |
| YesMetaZFC 基础层 | 模型元素的表示、内部图到 Lean 函数的解释、图边与求值等价、作用域、公式读法、见证构造 | 保持现有 Lean 依赖。主库无须安装 mathlib |
| 可选的下游适配层 | 将上述接口接到 `Set`、`Function`、`OrderEmbedding` 及局部代数实例。用独立模块按主题导入 | 由使用者所在的 Lake 包同时依赖 YesMetaZFC 与 mathlib。集合原型仅从 mathlib 导入 `Mathlib.Data.Set.Image` |
| 下游数学模块 | 选取已证明的表示和所需的 mathlib 引理，允许用下游自己的命题组合已有结果 | 下游固定工具链和两个库的兼容版本。新读法可局部登记，不要求回改主库或为每条 mathlib 引理写专用包装 |
| 可选的一阶出口 | 将结果读回模型、内部对象或固定一阶闭句，按需调用完备性 | 只使用集合与函数读法的文件无须导入强完备性 |

集合适配的核心是 `Reads X s`，其中 `s : Set (Point A)`。它携带 `X ⊆ A` 和对每个 `x ∈ A` 的成员等价。前者防止把两个在载体外有差别的集合误判为相等。`Reads.image_l` 由内部像的成员刻画生成 `Reads U (act f '' s)`。外延性只用于将成员相同提升为模型对象相等。

可复用的单位是**运算或关系**。例如有了交、差、像的读法，`Set.image_inter` 和 `Set.image_diff` 只需普通应用。若某条定理产生了新的外部集合或函数，必须另证在当前模型内可表示。适配器应明确指出缺少的是哪一个对象及哪一种存在性证据。

## 两个基础实验

### 同一个证明可以保留前提，也可以由模型消去前提

下面的证明对任意类型、任意二元关系成立。它只用到对角分离的一个实例。

```lean
theorem escape_l {α : Type u} (r : α → α → Prop)
    (sep : ∀ a, ∃ b, ∀ x, r x b ↔ r x a ∧ ¬ r x x) :
    ∀ a, ∃ b, ¬ r b a := by
  intro a
  obtain ⟨b, hb⟩ := sep a
  exact ⟨b, fun h => iff_not_self ((hb b).trans (and_iff_right h))⟩
```

在不依赖 mathlib 的闭句原型中，以下三行均已通过 Lean 检查。每行生成一个固定的 `Project.Sentence` 和一条对所有相应模型成立的 `SemanticallyEntails` 定理。

```lean
shallowₛ swap_m / swap_l in M, _h : Theory.empty := @exists_comm _ _ M.mem
shallowₛ conditional_m / conditional_l in M, _h : Theory.empty := escape_l M.mem
shallowₛ escape_m / escape_kp_l in M, h : KP := escape_l M.mem (diag_sep_l h)
```

| 调用 | 生成的闭句 | 用户提供的数学内容 |
| --- | --- | --- |
| `swap_m` | `(∃ x y, x ∈ y) ↔ ∃ y x, x ∈ y` | Lean 自带的 `exists_comm`，解释二元关系为隶属 |
| `conditional_m` | `(∀ a, ∃ b, ∀ x, x ∈ b ↔ x ∈ a ∧ x ∉ x) → ∀ a, ∃ b, b ∉ a` | 只实例化关系，保留尚未使用的一阶前提 |
| `escape_m` | `∀ a, ∃ b, b ∉ a` | 用 `obtainₛ b, hb := ⟪x ∈ a \| x ∉ x⟫ via₀ h` 提供 KP 有界分离 |

三条闭句都用 `rfl` 与独立写出的 `sentence!` 逐一对齐。`escape_derives_m` 还得到了 `Project.Derives KP escape_m`。前两个推理本身无需外延性，仓库的 [`Models`](../YesMetaZFC/Model/SetTheory/Theory.lean) 对空理论也要求结构外延。不要从这两条空理论语义定理直接调用需要外延性推导的完备性接口。

这里最值得自动化的是**前提处理**。已提供的实例在 Lean 中消去，剩下的一阶前提进入对象蕴含。无法表达的前提显式留下，禁止偷偷加强背景理论。证明体可以使用 Lean 的抽象、局部高阶引理和已有战术，反射器只读取实例化后的命题。

### 给内部函数图一个可供 Lean 调用的函数

从内部函数图得到的逐点存在性落在 `Prop`。为直接使用 `Function.Injective.comp` 等原生定理，可以用单点谓词表示集合中的元素。

```lean
abbrev Point (A : M.Domain) :=
  {P : M.Domain → Prop // ∃ a, M.mem a A ∧ P = fun x => x = a}
```

给定 `f : M.IsSetFunctionFromTo I F A B`，把 `act f : Point A → Point B` 的输出谓词定义为

```lean
fun y => ∃ x, p.val x ∧ M.PairMember I x y F
```

全定义性、单值性和陪域条件证明这个谓词仍是单点。代表元只在命题证明中打开，数据构造没有调用 `Classical.choose`。空集也不需要默认元素。原型已证明下列接口。

| 桥接事实 | 结论 |
| --- | --- |
| 点的覆盖与相等 | 每个点都等于某个 `pt ha`，且 `pt ha = pt hb ↔ a = b` |
| 图边与求值 | 给定端点成员资格，`M.PairMember I a b F ↔ act f (pt ha) = pt hb` |
| 单射与满射 | `M.IsSetInjective I F ↔ Function.Injective (act f)`，满射也有双向等价 |
| 复合 | 给定复合图及逐点刻画，`act k = act g ∘ act f` |

这些读法只需要给定的解释、图和相应证据。需要新图时，先由 [`ZF.exists_compositionFunction`](../YesMetaZFC/SetTheory/FunctionConstruction.lean) 构造内部对象，再把单射、满射两项分别交给原生定理。

```lean
exact Function.Injective.comp ((inj_l g).mp j) ((inj_l f).mp i)
exact Function.Surjective.comp ((surj_l g).mp t) ((surj_l f).mp s)
```

两行分别用于独立分支。原型通过 [等势的公式读法](../YesMetaZFC/SetTheory/Card/Basic.lean) 和 Kuratowski 有序对解释，最终得到 **ZF 中等势传递性的普通推导**。此例仍手写一次 `set_predicate` 闭句以及端点和读法的衔接。仓库已有等势传递性证明，实验检验的是能否复用原生函数定理。

## 可靠性与复用

反射分两步。先把原生定理应用到模型提供的类型、关系和操作，得到 Lean 证明 `h : P`。再把可表达的命题 `P` 编译成对象公式。对任意给定的赋值，核心接口只有

```lean
read : Formula.satisfies ρ φ ↔ P
h    : P
-- 交付 (read.mpr h) : Formula.satisfies ρ φ
```

| 请求的结果 | 必须核验的内容 |
| --- | --- |
| 已有内部对象的性质 | 目标读法与 Lean 证明精确匹配。可直接交付 `M.IsSetInjective I F` 等模型谓词 |
| 开放公式、分离或替换模式 | 在所有所需赋值上证明读法。参数列、作用域和 `FreeClosed` 分别核验。仅在使用者需要时生成 Δ₀ 等额外证据 |
| 固定闭句的语义后承 | 先固定同一个 `s : Project.Sentence`，再证明 `∀ M, M.Models T → M.SatisfiesSentence s`。语法不能随模型、赋值或证明变化 |
| 普通一阶推导 | [`FirstOrderSemantics.complete_l`](../YesMetaZFC/Model/SetTheory/ProjectCompleteness.lean) 要求 `SemanticallyEntails.{0} T s` 及 `Project.Derives T Axioms.extensionality`。只在请求推导时导入完备性 |

这条路线无需遍历原生证明树。强完备性给出 `Derives` 判断，模型内部的证明码和可执行的逐行证明提取另有编码要求。单模型真值不能推出理论可证性。

### 直接接入现有模块

* [Logic.Shallow](../YesMetaZFC/Logic/Shallow/Bridge.lean) 已对通用多排序一阶语法实现 `FormulaView` 和 [可靠性定理](../YesMetaZFC/Logic/Shallow/Soundness.lean)。它按模型索引，单独使用并不保证所有模型共享同一公式。集合论的 `Project.Formula 1 d` 另有阶段和坐标索引。两边共享设计原则，分别使用各自核验过的读法。
* [`set_predicate`](../YesMetaZFC/Tactic/DSL/SetTheory/Predicate.lean) 已经从纸面语法生成公式与模型谓词。新增入口从 Lean 的 `Expr` 出发，复用 [语义组合定理](../YesMetaZFC/Tactic/DSL/SetTheory/PredicateSound.lean)、现有登记和 [`Transfer.Reading`](../YesMetaZFC/Tactic/Transfer/Reading.lean) 的候选查找。名字只用于找候选，匹配以定理类型为准。
* 纯隶属与逻辑联结词先尝试定义相等。具名谓词优先复用读法，避免递归展开大定义。Project 的对象等号表示外延等同，转成 Lean 相等要用 [`satisfies_extensionalEq_iff_eq`](../YesMetaZFC/SetTheory/Definitional/Project.lean) 的外延性证据。
* [`obtainₛ`、`letₛ`、`chaseₛ`](../YesMetaZFC/Tactic/README.md) 负责内部见证和图边。反射战术只消费所需证据，不要求基础数学模块反向导入构造战术。

## 可表达范围与失败行为

**证明里能用的东西，比可以输出成公式的东西多。** 例如，可以实例化一个对所有谓词成立的原生引理，在中间步骤使用外部谓词。当结论要求该谓词在模型中形成一个集合时，须给出定义或已有集合迹。

| 输入或请求 | 战术应如何处理 |
| --- | --- |
| `∀ a : M.Domain`、内部集合上的子类型量词 | 前者直接进入对象量词，后者保留成员资格。用局部变量身份追踪坐标，覆盖重名、换位和重复实参 |
| `∀ P : M.Domain → Prop` 或任意外部函数 | 可先实例化。仍留在待输出公式中的高阶量词须给出准确的内部量词解释。禁止擅自把外部全域换成内部幂集或函数空间 |
| 外部谓词在 `A` 上形成集合 | 在分离模式下用 `pred_def_on_iff_trace_l`。只有 KP 有界分离时，检查实际公式的有界性 |
| 从外部函数得到一张内部函数图 | 对 `f : {x // M.mem x A} → M.Domain`，在 ZF 下用 `fn_def_on_iff_graph_l`。单点表示仅保证从给定图到原生函数的方向。任意 `Point A → Point B` 仍须证明图可表示 |
| 原生 `Nat`、`List` 或 `WellFounded` | 固定标准数码和有限表达式可逐个解释。对全部内部自然数的结论须用 [`IsOmega.induction`](../YesMetaZFC/SetTheory/Ord/Natural.lean) 等内部原则，并提供性质集合。不能假定模型外部良基 |
| 读法单向、模型不同或编码不唯一 | 只在方向正确时应用单向引理，蕴含前件和否定下方向翻转。跨模型另需传输证书。歧义时报告冲突项及所缺解释 |

[HigherOrderParameters](../YesMetaZFC/Model/SetTheory/HigherOrderParameters.lean) 内的 `zfc_no_pred_trace_l` 已给出一个 ZFC 模型，其内部 ω 上有外部谓词既无内部集合迹，也无带有限对象参数的一阶定义。一般的全自动外部见证内化会与这条定理矛盾。

## 分期与验收

| 阶段 | 优先交付的下游工具 | 验收条件 |
| --- | --- | --- |
| 1　集合与函数 | 固化 `Point`、`Reads` 和图边读法，支持子集、交、并、差、像、逆像、函数复合。由目标和局部证据推断载体与解释，保留显式消歧入口 | 复现上面的三条等价。新增 `Set.image_inter`、`Set.image_diff` 时只加运算读法。另一条下游定理无需登记定理名即可使用 |
| 2　序与代数 | 先做 `Set.MapsTo`、`Set.InjOn`、`Set.BijOn`、`Monotone` 和保序嵌入，再试给定内部二元运算的半群。用局部实例或专用载体区分同一集合上的不同运算 | 用同一套适配证明两条独立的 mathlib 引理。允许同一个文件、同一个底集上并存两种序。不得把模型公理、模型或有序对解释变成全局实例 |
| 3　下游构造的内部表示 | 利用已知读法合成 `UnarySchema` 或 `BinarySchema`，自动调用分离、收集和函数图构造。已给出的见证优先复用 | 用 [Cantor 对角集](../YesMetaZFC/SetTheory/Card/Cantor.lean) 验收，真正交付内部集合。外部 `Set`、任意选择函数或外部等势证据缺少内部表示时，准确报告缺口 |
| 4　组合数学与归纳 | 区分固定的外部有限数据、模型内有限性和有标准性证明的载体。逐步支持受限集合族与内部归纳 | 在 [递增链从相邻步到任意步](../YesMetaZFC/SetTheory/CountableChain.lean) 上复用可分离的归纳性质。禁止仅凭模型内有限性合成 mathlib 的 `Fintype`，也禁止从内部良序直接生成外部 `WellFounded` |

每期都让下游可以选择输出深度。拟议的 `reflectₛ using h` 先处理已有模型目标，`shallowₛ` 再负责确实需要的公式与声明。输出为已有关系时无需重复写公式。正式实现应只对输入证明做一次精化，按模型、载体、编码和作用域缓存读法，并让用户能查看实际采用的解释和未解决的义务。

### 先区分 mathlib 中几种常见结论

* **性质**。对于内部单射，直接用对应 Lean 函数的单射性证明像集定律。返回时只需要关系读法。
* **新对象**。由给定集合做交、差或取像可以回到内部分离。由任意外部等价 `Point A ≃ Point B` 推出内部等势，还需要相应的内部双射图。
* **量化范围**。对所有外部子集都成立的性质可以应用到已表示的内部子集。内部子集上的全称前提一般不能填入要求所有外部子集的 mathlib 引理。滤子、完备格、基数和良序接口尤其依赖这一区分。

## 原型成本与实验环境

* **书写成本**分别记录首次引入一个概念和再次使用一条定理的代价。集合示例目前需要五行公共准备，此后三个分支各一行。三条读法和图边解释均可复用。尚未实现自动从上下文合成这些读法。
* **理论成本**逐条比较新增前提。给定像集后，包含和不交的读法不需要 KP。由内部单射构造像集时使用 KP 的有界分离。导出等势传递性时按现有接口使用 ZF 构造复合图。这里列出的是实际用到的充分条件。
* **检查成本**分别统计模块导入、读法装配、原生定理应用和一阶出口。保持适配器的最小导入，不能以小闭句的计数推断大型 mathlib 证明的成本。

以下是独立原型阶段的复跑记录。文件名指当时保存在忽略目录 `tmp/` 的实验文件，普通检出不含这些文件。

| 原型文件 | 用途 | 已检查环境 |
| --- | --- | --- |
| `ShallowPoints.lean` | 只导入 `YesMetaZFC.Model.SetTheory.FunctionSemantics` 的点与图解释 | Lean 4.37.1 主库和 4.36.0 下游版本 |
| `ShallowMathlib.lean` | 集合表示、像集传输与局部战术 `read_setsₛ` | Lean 与 mathlib 4.36.0 |
| `MathlibReflection.lean` | 从三条 mathlib 定理到内部像集及 KP 闭句推导 | Lean 与 mathlib 4.36.0，使用下游锁定的 YesMetaZFC 源码 |
| `ShallowReflection.lean` | 不依赖 mathlib 的小型闭句生成器、对角证明和等势传递性 | Lean 4.37.1 主库 |

已构建相应依赖时，可在本仓库根目录运行以下两行。第一次生成的是供第二行导入的实验模块。

```powershell
lake env lean --root=tmp -o .lake/build/lib/lean/ShallowPoints.olean tmp/ShallowPoints.lean
lake env lean tmp/ShallowReflection.lean
```

在同时提供两个依赖的下游 Lake 环境中，将前三个实验文件置于同一个 Lean 源目录，按 `ShallowPoints → ShallowMathlib → MathlibReflection` 的顺序导入。独立验证使用了下游固定的 Lean 4.36.0、mathlib v4.36.0 和对应版本的 YesMetaZFC，分别编译了这三个文件。不能混用 4.36.0 与 4.37.1 的 `.olean`。主库对当前工具链同版本 mathlib 的兼容性尚待单独验证。

### 早期闭句实验的测量范围

实验中 `Pilot` 只识别隶属、否定、合取、蕴含、等价和模型域上的全称与存在。它在小模型类型上生成闭句，再用原证明对任意宇宙层核验语义，原型宏会对传入的表达式做两次 elaboration。`Points` 与 `Export` 是独立验证的桥接定理和手工装配的出口，尚未纳入该宏。独立的拒绝用例覆盖外部自然数量词、另一模型的域和任意外部谓词量词。

对 `escape_m` 的一次小规模对照中，关闭异步 elaboration，在同一进程内用 `IO.getNumHeartbeats` 围绕生成闭句与语义定理的命令取差值。三种写法各取三次的中位数，原型约 16.05 万，手写 `set!` 约 16.14 万，直接写构造子约 15.18 万。三者都使用同一条原生证明、`closedₛ` 和同一语义目标。计数不含依赖构建、原定理证明和完备性导出，只说明这个小例子的额外开销。
