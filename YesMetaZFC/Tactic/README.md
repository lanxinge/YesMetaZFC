# 数学 DSL 与证明策略

`import YesMetaZFC.Tactic` 汇合数学记号、模型内构造和证明策略。只写一类证明时，可以导入下面对应的入口。库内已有的数学模块可以提供相同语法，不必重复导入。

| 需要完成的工作 | 最小入口 | 常用写法 |
|---|---|---|
| 声明定义和定理、复用局部参数 | [Tactic.Slots](Slots.lean) | `defₛ`、`theoremₛ`、`slotsₛ`、`#slotsₛ` |
| 指定存在见证、查看签名简写 | [Tactic.Slots](Slots.lean) | `exposeₛ`、`defₛ?`、`theoremₛ?` |
| 解构存在与合取，直接使用推断结果 | [Tactic.Forward](Forward.lean) | `haveₛ⟨x, h⟩ := e`、`haveₛ⟨x, h⟩ := f via [p]` |
| 在指定作用域缩短改写与化简证明 | [Tactic.Slim](Slim.lean) | `open scoped YesMetaZFC.Tactic.Slim` |
| 调整同一模型的有限赋值 | [Slim.Exchange](Slim/Exchange.lean) | `open scoped YesMetaZFC.Tactic.Slim.Exchange`，再用 `simpa using h` |
| 由证据推出局部结论 | [Tactic.Forward](Forward.lean) | `haveₛ`、`fillₛ`、`haveₛ?`、`fillₛ?` |
| 命名局部表达式 | [Tactic.LocalAlias](LocalAlias.lean) | `local_alias "I" => ...` |
| 从已有存在证明读出一个见证 | [Tactic.Witness.Let](Witness/Let.lean) | `obtainₛ x from e` |
| 由给定引理配齐实参 | [Tactic.Balance](Balance.lean) | `balance`、`refine_balance`、`balance?` |
| 从局部读法消去存在、组合证据 | [Tactic.Balance](Balance.lean) | `balance via [h]`、`balance [f] via [h]` |
| 跨模型传输语法与语义 | [Tactic.Transfer](Transfer.lean) | `transferₛ via e`、`transferₛ from h via [p, q]` |
| 映射复合、交换方块与函数外延 | [Tactic.Chase](Chase.lean) | `chaseₛ`、`chaseₛ [diag, spec]`、`chaseₛ? [spec]` |
| 取像和命名局部图边 | [Tactic.Chase](Chase.lean) | `chaseₛ [hf] at x as ⟨y, hy, xy⟩`、`chaseₛ [c] as hx : P` |
| 配平上层定理，逐点核对剩余条件 | [Tactic.Chase](Chase.lean) | `chaseₛ [smap_factor_l, law]` |
| 按图对象传输 | [Tactic.Transfer](Transfer.lean) · [Along](Transfer/Along.lean) | `transferₛ from h along j`、`transferₛ along [g, f] using [diag]` |
| 组装赋值、证明逐列对应 | [Tactic.Chase](Chase.lean) · [Row](Chase/Row.lean) | `envₛ[a, b]`、`envₛ[N \| a, b]`、`rowₛ` |
| 声明、局部推理、别名、配平与解构 | [Tactic.Core](Core.lean) | 可从数学基础层导入 |
| 一阶公式与推导记号 | [DSL.FirstOrder](DSL/FirstOrder.lean) · [DSL.Metatheory](DSL/Metatheory.lean) | `fo[σ] ⟪…⟫`、`𝒂ₘ(…)` |
| 基本集合论的对象语言 | [DSL.BasicSetTheory](DSL/BasicSetTheory.lean) · [DSL.Numeral](DSL/Numeral.lean) · [DSL.FiniteHierarchy](DSL/FiniteHierarchy.lean) | `∅ₘ`、`𝒫ₘ(x)`、`numₘ(n)`、`Vₘ(i)` |
| 结构语法码与原核推导 | [DSL.Encoding](DSL/Encoding.lean) · [DSL.Reify](DSL/Reify.lean) | `code_consₘ(x, xs)`、`imp_codeₘ(p, q)`、`rs_reify h` |
| 集合公式、类与具名谓词 | [DSL.SetTheory](DSL/SetTheory.lean) · [DSL.SetTheory.Predicate](DSL/SetTheory/Predicate.lean) | `set! (x y) ⟪x ∈ y⟫`、`class!`、`set_predicate`、`set_predicate_rule` |
| 序数与传递集记号 | [DSL.SetTheory](DSL/SetTheory.lean) 中的 [Ordinal](DSL/SetTheory/Ordinal.lean) | `Ord(α)`、`Trans(X)`、`α <ₒ β`、`α ≤ₒ β` |
| 证明开放公式闭合 | [Tactic.DeriveFreeClosed](DeriveFreeClosed.lean) | `by closedₛ`、`by closedₛ [φ, h]` |
| 闭合、Δ₀ 证书和满足性读法 | [DSL.Closed](DSL/Closed.lean) · [DSL.Schema](DSL/Schema.lean) | `closedₛ`、`deltaₛ`、`readₛ` |
| 读取已有集合或在证明中组合局部见证 | [Tactic.Witness.Let](Witness/Let.lean) | `let P := ⟪𝒫(X)⟫`、`letₛ R := ⟪𝒫(X) × 𝒫(X)⟫` |
| 构造多段复合映射 | [Tactic.Witness.Let](Witness/Let.lean) · [Tactic.Witness.Maps](Witness/Maps.lean) | `letₛ H := ⟪h ∘ g ∘ f⟫`、`obtainₛ H, fn, edge := ⟪h ∘ g ∘ f⟫` |
| 在模型内构造集合、关系和函数图 | [Tactic.Witness](Witness.lean) | `obtainₛ` |
| 逐点构造或自动提供侧条件 | [Tactic.Witness](Witness.lean) | `obtainₛ (point)`、`obtainₛ (via [h])` |
| 包含单射、常值、复合与逆图 | [Tactic.Witness.Maps](Witness/Maps.lean) | `⟪X ↪ Y⟫`、`⟪X ↦ y⟫`、`⟪g ∘ f⟫`、`⟪invₛ(f)⟫` |
| 限制映射、恒等映射、后继与最小归纳集 | [Tactic.Witness.Standard](Witness/Standard.lean) | `⟪f ↾ X⟫`、`⟪idₛ(X)⟫`、`⟪succₛ(X)⟫`、`⟪ωₛ[M]⟫` |
| 有限寄存器集合程序 | [DSL.SetFn](DSL/SetFn.lean) | `setfn!`、`union_for` |
| 以上数学记号与构造的总入口 | [Tactic.DSL](DSL.lean) | `import YesMetaZFC.Tactic.DSL` |
| 直接使用底层消去器或分块构造 | [Tactic.ObtainDep](ObtainDep.lean) | `obtain_dep`、`exact_pack`、`refine_pack` |
| 受控约化与有限查表 | [Tactic.DeepRfl](DeepRfl.lean) · [Tactic.TableMem](TableMem.lean) | `deep_rfl`、`table_mem` |
| Hilbert 推导、变量闭合与理论包含 | [FirstOrderDerives](FirstOrderDerives.lean) · [DerivesClosure](DerivesClosure.lean) · [DeriveFreeClosed](DeriveFreeClosed.lean) · [TheoryInclusion](TheoryInclusion.lean) · [FiniteBasisModels](FiniteBasisModels.lean) | `derive_prop`、`derive_close`、`derive_free_closed`、`theory_inclusion`、`finite_basis_models` |
| 哥德尔、Löb、Rosser 的固定点推理与一致性反驳 | [Tactic.Metatheory](Metatheory.lean) | `deriveₘ`、`deriveₘ only [h] via D` |

下游使用 mathlib 时另见[浅反射原型战术](#浅反射原型战术)，入口为可选包 `YesMetaZFCMathlib`。

表中的模块名均以 `YesMetaZFC.` 开头，`DSL.` 是 `YesMetaZFC.Tactic.DSL.` 的缩写。数学对象继续使用原有命名空间。邻近的 [证明工程指南](../../markdown/ENGINEERING.md) 说明推导接口，[命名规范](../../markdown/ProofNaming.md) 说明对象符号和层后缀。

导入入口后，按需打开相应的记号。基本集合论的符号和结构语法码分别在下面两个作用域内生效。`numₘ` 随 `BasicSetTheory` 命名空间生效。

```lean
open YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory
open scoped YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
open scoped YesMetaZFC.Logic.FirstOrder.FormalSystem.Symbols
```

`rs_reify h` 只对能展开为 `Nonempty.intro` 的已有证明提取推导树。导出的语法树仍由 Lean 检查。

### 选择表达层次

写纯集合论句子时，用 `sentence! ⟪∀ α β, (Ord(α) ∧ β <ₒ α) → Ord(β)⟫` 表达序数的向下封闭。需要同时得到对象公式和它在模型里的含义时，用 `set_predicate` 登记谓词。在具体模型中，普通 `let` 能引用已有对象，`letₛ` 能组合局部见证，`obtainₛ` 适合显式列出各份证据。

编写在集合上运行的程序时使用 `setfn!`。[集合程序库](../SetTheory/InnerModel/Computation/Library.lean) 用两次差集求交集。

```lean
setfn! (x, y) {
  set d = x - y;
  return x - d;
}
```

### 给开放公式的坐标命名

`set! (x y _) ⟪x ∈ y⟫` 表示深度为 3 的公式，`x` 和 `y` 分别是第 0、1 列。
匿名列 `_` 也占一个位置。列名只在公式内可见，同一列名不能声明两次。
内层量词会遮蔽同名列，同时把其余列的下标向后移动。

```lean
example : (set! (x y) ⟪∀ z ∈ x, z ∉ y⟫).FreeClosed := by
  closedₛ
```

已有的谓词仍用 `⌜…⌝ₚ` 引用。例如二元模式第 0 列是输出，第 1 列是输入，
所以 `set! (y x R) ⟪⌜rd_entry0_m⌝ₚ(x, y, R)⟫` 表示从 `x` 到 `y` 的图边。
括号里的列名不会引入 Lean 参数，也不会产生对象语言的自由变量。

- **项位置**的 `closedₛ φ` 仍将开放公式装入有限坐标模式，`closedₛ[h] φ` 可指定闭合性证据。对大型公式，直接传入已有的闭合性定理可避免重复化简整个正文。
- **战术位置**的 `by closedₛ` 证明 `φ.FreeClosed`。它展开局部公式的 `let`，先查局部证据与已登记的闭合性定理，无法直接拼出证明时再化简。写 `by closedₛ [φ, h]` 可直接指定化简所需的定义与引理。化简时保留 `-implicitDefEqProofs`。

`set_predicate` 通过 `derive_free_closed` 派生闭合性定理。`closedₛ φ` 与生成器都能复用已登记的闭合性引理，在构造子边界使用 `FreeClosed` 的递归方程。使用者无须为此打开 `Slim`。

## 浅反射原型战术

[浅反射](Shallow/README.md) 专供在下游项目中使用 YesMetaZFC 的 AI agent 桥接 Lean 原生证明。它让 agent 将 mathlib 或本项目中已证的定理解释到一阶集合论模型，复用原生证明，并核验内部见证与公理需求。

通过[独立 Lake 包](../../MathlibBridge/README.md#安装与构建)导入 `YesMetaZFCMathlib`。以下两行分别预览解释和生成推导。

```lean
import YesMetaZFCMathlib

#shallowₛ Set.surjOn_iff_exists_map_subtype
shallowₛ Set.surjOn_iff_exists_map_subtype within KP
```

这个例子在模型中构造像集和一张满射限制图。已有模型和局部证据时，可在证明中使用 `reflectₛ 定理名`。见[直接从模型证明取出见证](../../MathlibBridge/Examples.lean)。

主库的 [`YesMetaZFC.Tactic.Shallow`](Shallow.lean) 提供与 mathlib 无关的战术基础。三个命令由可选包注册，单独导入 `YesMetaZFC.Tactic` 不会加载它们。

## 从定理的参数到见证

在已经引入模型 `M` 和柱集谓词 `Cyl_d` 的章节中，可以这样说明两个连续的命题。

```lean
theoremₛ cyl_unique_l (hE : Extensional M) {B s U V : M.Domain}
    (hU : Cyl_d B s U) (hV : Cyl_d B s V) : U = V :=
  hE.eq_of_same_members U V (fun f => (hU f).trans (hV f).symm)

theoremₛ cyl_antitone_l {B s t U V} (hU)
    (hV : Cyl_d B t V) (hst : M.MemberSubset s t) : M.MemberSubset V U :=
  fun f hf => (hU f).mpr ⟨((hV f).mp hf).1, fun p hp => ((hV f).mp hf).2 p (hst p hp)⟩
```

第二条的 `hU` 沿用 `Cyl_d B s U`。定义 `V` 的片段从 `s` 换成了 `t`，因此写明 `hV` 的新类型。每条定理仍有自己的参数。声明结束后只登记明确给出的普通圆括号参数类型及其依赖，退出 `section` 或 `namespace` 后恢复外层含义。

- 上层证明用 `theoremₛ` 统一声明。需要从已有定理开始时，可用 `slotsₛ td_tuple_prefix_l [ha, hb]` 指定来源。`slotsₛ T [hf] (f := F)` 同时把来源里的 `f` 对应到本地的 `F`。
- `{x y}` 由 Lean 推断。`(ha hb)` 按顺序复用已登记的显式类型。`..` 可在原有绑定组之间按依赖插入普通隐式数据，证明、实例和显式对象仍需写出。
- 当同名证据可能表示隶属或子集时，直接写出类型，或用 `(h : slotTypeₛ(ha from tt_demand_node_realize_l))` 指定本次来源。`#slotsₛ ha, hb` 列出可见解释。
- 改写旧声明先用 `theoremₛ?` 查看建议。它会对照原签名检查参数、显隐性和类型。手写简写时若作者想表达的前提从未登记，仅有一个候选也可能与本意不同。理论强度、对象身份和编码约定有变化时保留关键标注。

### 定义和定理共用参数

下面的 `Through_d` 把两步路径的中点指定为 `y`。名字 `E`、`x`、`z` 的类型来自前一个定义，`..` 补回它们依赖的隐式对象 `α`。把 `y` 重新量化后，两个命题按定义相等。

```lean
import YesMetaZFC.Tactic.Core

namespace Paths

defₛ Route_d {α : Type} (E : α → α → Prop) (x z : α) : Prop :=
  ∃ y, E x y ∧ E y z

defₛ Through_d .. (E x z) (y : α) : Prop :=
  exposeₛ [y] from Route_d E x z

theoremₛ route_iff_l .. (E x z) :
    Route_d E x z ↔ ∃ y, Through_d E x z y := Iff.rfl

end Paths
```

- `defₛ` 沿用 Lean 的定义展开、递归、模式匹配和属性处理。参数可以来自前文的 `defₛ`、`theoremₛ` 或手动登记的 `slotsₛ`。普通 `def` 也可作为 `slotsₛ` 的来源。
- `defₛ?` 检查参数名、次序、显隐性和类型，再推荐更短的签名。返回类型可以省略，此时只在参数类型能独立于正文确定时给出建议。用返回类型消歧时应明确写出它。
- 内层声明遮蔽外层，手动登记在同一层优先。`..` 插入隐式参数时沿用同类声明的顺序，类型仍由签名约束核对。两个来源都能成立且签名不同时，写明类型或用 `slotTypeₛ(h from T)` 指定来源。公开接口若需固定次序，可直接列出 `{P α E}` 等参数。
- `exposeₛ [y] from …` 展开源定义一层，只处理开头连续的存在量词。`[y := u, z := v]` 指定对应的对象。保留下来的量词顺序和正文中的条件不变。若某个见证的类型依赖更早的见证，须同时指定那个依赖。
- 需要一并生成对象公式和满足性读法时，继续使用 `set_predicate`。在 [Pmax 条件序](../SetTheory/Pmax/Condition/ConditionOrder.lean) 中，`Co_strength_at_root_d` 和 `Co_strength_history_d` 正好相差一个指定的末箭头，前者的正文可写成 `exposeₛ [j] from Co_strength_history_d Z ω z c κ J a D B b`。

### 局部集合与见证

**已有对象用普通 `let`。** 若上下文中有 `hp : M.IsPowerSetOf P X` 和 `hu : M.IsUnionOf U P`，则 `let result := ⟪⋃ 𝒫(X)⟫` 直接引用 `U`，`result = U` 可用 `rfl` 证明。原生集合项按模型、实参和有序对解释逐层查找幂集、单集、并集、二元并、积、函数空间或值域的具名刻画。匹配不到对象，或者有两个不同的候选时，直接写出对象名或指定解释。只有存在证明时，不能把新见证作为数据返回。

**在命题内取见证用 `letₛ`。** 下面两个坐标只构造一次幂集。`balance via []` 同时读到这份幂集刻画和乘积刻画。

```lean
import YesMetaZFC.Tactic
open YesMetaZFC.SetTheory

example {M : Structure} {C : Definitional.Project.OrderedPairConvention}
    (Z : M.Models ZF) (I : C.Interpretation M) (X : M.Domain) :
    ∃ P R, M.IsPowerSetOf P X ∧ M.IsCartesianProduct I R P P := by
  letₛ R := ⟪𝒫(X) × 𝒫(X)⟫ using I
  balance via []
```

若后文需要指出是哪一个中间对象，可将上例的最后两行写成

```lean
  letₛ R := ⟪(𝒫(X) as P) × P⟫ using I
  exact ⟨P, R, hP, hR⟩
```

- 默认给 `R` 的性质起名 `hR`，给函数图、二元关系或复合映射的逐点刻画起名 `eR`。同名证据已存在时保留旧名。需要指定新名字可在末尾写 `with spec` 或 `with fn, edge`。
- `letₛ S := ⟪x ∈ X | x ∈ Y⟫ via₀ K in ⟨S, hS⟩` 把名字限定在 `in` 后的证明项内。正文完成后若未使用该绑定，最终证明项会省去这次消去。构造本身仍须有足够依据。
- `letₛ (point)` 和 `letₛ (via [h])` 沿用下文的侧条件规则。有待证条件时用战术形式，在 `case value` 等分支中完成证明。复杂 Lean 实参可写成 `⌜e x⌝ₛ`。
- 需要显式命名多份证据、用模式解构结果，或同时取得像集与函数图时，仍可直接使用 `obtainₛ`。

### 从已有存在证明取见证

已有 `e : ∃ x, P x` 时，`obtainₛ x from e` 同时引入 `x` 和 `hx : P x`。需要自己命名、跳过字段或继续拆出合取时，直接用 `haveₛ⟨…⟩`。最后一个名字接住剩余结论。依赖见证的证据按模式次序引入。

```lean
import YesMetaZFC.Tactic.Core

example {α : Type} (P Q : α → Prop) (h : ∃ x, P x ∧ Q x) :
    ∃ x, Q x ∧ P x := by
  haveₛ⟨x, hp, hq⟩ := h
  exact ⟨x, hq, hp⟩
```

右端可以是普通 Lean 项，也可以在最外层直接使用 `..` 或 `via`，省去 `fillₛ` 和中间名字。

| 写法 | 右端的含义 | 实例 |
|---|---|---|
| `haveₛ⟨x, _, h⟩ := e` | 按顺序拆开 `e`，跳过第二份证据 | [见证视图](Witness/View.lean) |
| `haveₛ⟨rows, hRoot, hRows⟩ := check_accept .. h` | 由末尾实参恢复前缀 | [模式证明](../Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaBodyDerives.lean) |
| `haveₛ⟨X, Q, q₀, hQ, hq₀, hpq₀, hv, hs⟩ := row_cl_thread_l via [h.1]` | 必须使用 `h.1`，从局部事实配齐其他实参 | [迭代闭合性](../Model/Forcing/Iteration/Closed/Induction.lean) |
| `haveₛ⟨f, hf, inj⟩ := idx.restrict_l via []` | 只用已有的局部事实确定应用 | [收集基](../Model/SetTheory/Source/CollectionBasis.lean) |

嵌套模式可以写成 `haveₛ⟨x, ⟨hp, hq⟩⟩ := h`。对需要重写依赖假设的 `rfl` 等模式，消去器会交给 Lean 的 `obtain`。带显式命题标注的 `obtain ⟨x, hx⟩ : ∃ x, P x := …` 和分支模式可直接使用原生语法。需要先投影或加工推断结果时，保留 `(fillₛ f via [p]).1` 这样的项写法。

### 显式命名见证

在模型前提和所需读法已经给出的局部证明中，直接写出数学对象。

```lean
obtainₛ D, hD := ⟪x ∈ X | x ∉ B⟫
obtainₛ U, hU := ⟪f ∈ 𝒫(X) | s ⊆ f⟫
obtainₛ R, hR, edge := ⟪x,y ∈ X | x ∈ y⟫ using I
obtainₛ F, hF, graph := ⟪x ∈ X ↦ y ∈ Y | P(x,y)⟫ using I
obtainₛ A, hA := ⟪x ∈ X ↦ y | P(x,y)⟫
obtainₛ S, hS := ⟪∀ x ∈ X, ∃ y ∈ S, P(x,y)⟫
```

每行给出一种独立用法。`P` 需要已登记的模型读法或局部满足性等价式。构造器从集合实参确定模型，从关系证据及目标辨认解释。`[_]` 指示由上下文辨认有序对解释。构造图时，`using I` 指定输出图的解释，原关系优先沿用自己的解释。局部证据缺失时，原关系可沿用输出端显式指定的解释。同一模型有多个解释时，可在谓词上写 `P[I] (x, y)` 区分。函数图只留下尚未解决的存在性、单值性和陪域条件，分别标记为 `total`、`unique`、`bound`。

常用载体有 `⟪𝒫(X)⟫`、`⟪⋃ X⟫`、`⟪{x,y}⟫`、`⟪X ∪ Y⟫`、`⟪X × Y⟫`、`⟪X ⟶ Y⟫` 和 `⟪ranₛ(f)⟫`。`⟪ranₛ(f)⟫ via hf, hd` 可从字段投影指定函数及定义域证据。若模型依据来自结构字段，可写 `⟪𝒫(X)⟫ via B.zf` 或 `⟪X × Y⟫ using I via B.zf`。仅有 KP 时可构造 `⟪∅[M]⟫`、`⟪X ∪ {a}⟫` 和使用 Kuratowski 编码的 `⟪X ×ₖ Y⟫`。`via` 指定分离依据，`via₀` 额外要求有界性证书。已有定理可直接返回完整结论时，保留直接调用。已经取得的见证链可用 `haveₛ⟨…⟩` 一次拆开。

`obtainₛ g, hg := ⟪f ↾ X⟫ using I` 给出限制图及其刻画。`⟪idₛ(X)⟫` 使用恒等图的存在定理，只暴露该定理给出的自双射性质。`⟪succₛ(X)⟫` 只需要 KP。`⟪ωₛ[M]⟫` 由模型上的 ZF 证据构造最小归纳集。该入口导入自然数存在性定理，构造自然数的底层证明只依赖基础载体入口。

具名公式优先使用随公式生成的 `_freeClosed` 证明或对应的 `_closed_l` 定理。已有闭合定理采用其他名称时，构造器会从 `[simp]` 索引中取出同一公式的候选，核对结论并补齐已有证据。闭合性还依赖另一条公式时，可以用 `have` 明示局部证书。外部模型的性质要先用该模型的满足性定理读回，不能直接当作内部公式。

### 逐点构造函数图

如果同一个见证可以同时说明全定义、落在陪域、满足谓词和唯一性，使用 `obtainₛ (point)`。在尚未有现成证据时，原来的 `total`、`unique`、`bound` 合并成一个 `case value`。对每个 `x ∈ X`，给出 `y ∈ Y`、`P x y` 和 `∀ z, P x z → y = z`。比较第二个候选值时不需要先证明它属于陪域。随后仍得到函数、函数性和图的读法。

[有限支撑迭代](../Model/Forcing/Iteration/FiniteSupport/CCC.lean)中，限制关系的存在性和唯一性分别来自局部证据和已有定理，能够直接完成逐点证明。

```lean
obtainₛ (point [Structure.IsRestrictionOf.eq, hZF.1] via [ha.1, link.restrict]) K, hK, hk :=
  ⟪p ∈ A ↦ a ∈ B | Formula.satisfies_isRestriction_iff(a, p, α)⟫ using I
```

`obtainₛ (via [h])` 保留原有侧条件的划分，在同一个局部索引上尝试逐个解决。它可用于函数图、像集和收集见证。未解决的条件保留原有名字。括号内的 `via` 只提供给侧条件，和映射构造末尾的 `via hf, hg` 用途不同。

### 模型内的映射

设 `I` 是模型上的有序对解释。`sub` 证明 `X` 包含于 `Y`，`hy` 证明 `y` 属于 `Y`。以下各行独立使用。

```lean
obtainₛ i, hi := ⟪X ↪ Y⟫ using I via sub
obtainₛ c, hc, graph := ⟪X ↦ y ∈ Y⟫ using I via hy
obtainₛ h, hh, graph := ⟪g ∘ f⟫ via hf, hg
obtainₛ h, hh := ⟪g ∘ f⟫ via hf, hg
obtainₛ g, hg, swap := ⟪invₛ(f)⟫ via hf
```

包含单射给出从 `X` 到 `Y` 的单射证据。常值函数可以从 `hy` 读出陪域，写成 `⟪X ↦ y⟫`。复合按先 `f` 后 `g` 的顺序接收证据，三个名字取得函数及图的逐点刻画，两个名字要求两图都是单射并保留单射性质。逆图要求双射，省去第三个名字时仅取逆双射性质。

局部证据唯一时可以省略 `via`。需从结构中取出理论证据时，把它放在第一位，如 `via B.zf, sub`。同一个底层对象可能来自不同模型，可以写 `(x : M.Domain)` 保留模型身份。

### 多段映射复合

设 `f : A → B`、`g : B → D`、`h : D → E` 表示模型内部的三张函数图，`hf`、`hg`、`hh` 分别证明它们的函数性和两个端点。复合按纸面顺序书写，`via` 按实际作用顺序提供证据。以下各行独立使用。

```lean
letₛ H := ⟪h ∘ g ∘ f⟫ using I via hf, hg, hh
letₛ H := ⟪(h ∘ g) ∘ f⟫ using I with fn, edge
letₛ H := ⟪h ∘ (g ∘ f as G)⟫ using I
letₛ R := ⟪ranₛ(h ∘ g ∘ f)⟫ using I
letₛ T := ⟪(h ∘ g ∘ f) ↾ X⟫ using I
obtainₛ H, fn, edge := ⟪h ∘ (g ∘ f)⟫ via hf, hg, hh
```

普通括号不会引入中间图。第一行的 `eH` 给出下式，原定义域条件只保留一次。

```lean
∀ a d, Structure.PairMember I a d H ↔ M.mem a A ∧
  ∃ b, Structure.PairMember I a b f ∧
    ∃ c, Structure.PairMember I b c g ∧ Structure.PairMember I c d h
```

若 `ad : Structure.PairMember I a d H`，可写 `haveₛ⟨_, b, ab, c, bc, cd⟩ := (eH a d).mp ad`。第三行特意命名了 `G`，因此 `eH` 只连接 `G` 和 `h`，`eG` 给出 `g ∘ f` 的读法。

[复合构造器](Witness/Composition.lean) 没有预设段数上限。它先筛选模型、图和编码，再核对各段的陪域和下一段的定义域。剩下多种走法时，用 `using I` 指定解释或用 `via` 逐段指定证据。复合式作为子式时，可写 `ranₛ((g ∘ f via hf, hg))`。任意两段的端点不符时，构造器不会自动插入新映射。

`obtainₛ H, inj := ⟪h ∘ g ∘ f⟫` 要求每段为单射。`letₛ G := ⟪invₛ(h ∘ g ∘ f)⟫` 要求每段为双射。若限制图出现在复合内部，例如 `g ∘ (f ↾ X)`，还需要 `X` 包含于 `f` 的定义域的证据。仅凭限制不能推出满射。

### 从已有见证构造新见证

[有限集的子集仍有限](../SetTheory/Card/Finite.lean) 这一证明中，前面的 `finite_insert_l` 已经给出了 `hX : Finite_d I ω X`。先从 `hX` 取出自然数 `n` 和从 `X` 到 `n` 的单射，再由包含关系构造从 `Y` 到 `X` 的单射。复合后直接得到所需见证。

```lean
theoremₛ finite_subset_l {ω X Y} (hX) (hY : M.MemberSubset Y X) : Finite_d I ω Y := by
  haveₛ⟨n, hn, F, hF⟩ := hX
  obtainₛ G, hG := ⟪Y ↪ X⟫ using I via hY
  exact ⟨n, hn, exists_compositionInjection hZF I hG hF⟩
```

## 复用已有定理

[ProofNodes](ProofNodes.lean) 按结论形状索引已导入的存在定理。优先使用局部完整证据，候选须重新统一全部实际参数，剩余前提只能由已有证明满足。普通分离在候选可以缩小局部构造时复用定理，必要时用 `haveₛ⟨…⟩` 共享外层目标。

`balance [f, g]` 只用给定项和局部证据闭合目标。`refine_balance [f, g]` 可留下具名缺口，`balance? [f, g]` 展示可重放的证明。位置不确定时，可显式写 `f (x := a)`。

### 从实参得到局部结论

`haveₛ` 的输入是一条已知定理或局部函数，结果是可在后文使用的具名事实。`fillₛ` 提供同一操作的项写法，适合在投影、`exact` 或普通 `have` 中使用。

```lean
import YesMetaZFC.Tactic.Core

namespace Paths

theorem step_l {α : Type} (E : α → α → Prop) (x y z : α)
    (a : E x y) (b : E y z) : E x y ∧ E y z := ⟨a, b⟩

example {α : Type} (E : α → α → Prop) (x y z : α)
    (a : E x y) (b : E y z) : E x y ∧ E y z := by
  haveₛ h := step_l .. a b
  exact h

example {α : Type} (E : α → α → Prop) (x y z : α)
    (a : E x y) (b : E y z) : E x y ∧ E y z :=
  fillₛ (step_l E) via [a]

end Paths
```

- `.. a b` 把 `a b` 放在最后两个显式位置，前面的参数由 Lean 统一恢复。已知参数顺序时，优先选这一写法。
- `via [a]` 指定必须用到的实参 `a`，其他前提从局部证据中寻找。`via []` 适合前提已经唯一的情形。可以直接给字段或带参数的项，如 `via [ig, sm.1, last.1]`。固定部分对象时写 `(step_l E)`。若结论不唯一，就再给一份证据，或写 `haveₛ h : E x y ∧ E y z := (step_l E) via [a]`。
- 当实参足以唯一确定结果时，`fillₛ` 也可以直接放在投影前，例如 `have ax := (fillₛ (step_l E) via [a, b]).1` 或 `have bz := (fillₛ step_l .. a b).2`。此时没有外部期望类型，有多解时须给出额外证据或类型标注。`fillₛ?` 也支持这种位置。
- 方括号里的各项不需要按定理的次序排列。证明齐全时检查它们和前提能否一一对应。需要从上下文取证据时，按谓词和已确定的参数查表。同一个 `haveₛ` 缩进块内的结论依次可见，局部索引可以复用。需要新种类的证据时，索引会扩展到完整的局部上下文。
- 旧调用可以临时改为 `haveₛ? h := step_l E x y z a b`，已有的类型标注也可以保留。若只想简化证明项，可在解构的右端写 `fillₛ? f a b c`。两者只推荐能重新展开成原应用项且能缩短源码的写法。
- 当前目标已经写明、还需组合多条引理时，使用 `balance`。`haveₛ` 不递归调用其他定理，也不留下待填的前提。

[末模型中的三条初等映射](../SetTheory/Pmax/Condition/OrderRows.lean) 分别由三份过渡图证据确定。在 `co_strength_edge_factor_l` 的局部上下文中可以这样写。

```lean
haveₛ
  gm := diag.elementary via [ig]
  fm := diag.elementary via [if₀]
  hm := diag.elementary via [jh]
```

### 局部启用短改写与化简

导入 `Tactic.Core` 后，普通 `rw`、`simp` 和 `simpa` 保留 Lean 默认行为。用 `section` 限定启用范围。写在文件顶层则覆盖这个文件的后续证明，导入它的文件仍需自行选择。

```lean
import YesMetaZFC.Tactic.Core

section
open scoped YesMetaZFC.Tactic.Slim

example {α : Type} (a b c : α) (p : a = b) (q : c = b) : a = c := by
  rw [p, q]

example {α : Type} (a b c : α) (p : a = b) (q : c = b) : a = c := by
  simp only [q, p]

example {α : Type} (P : α → Prop) (x y : α) (e : x = y) (h : P y) : P x := by
  simpa only [e] using h

end
```

- `rw` 按给定次序处理等式或等价。第一例的证明是 `p.trans q.symm`。涉及位置或出现次数的改写沿用 Lean 原有入口。
- `simp only` 可以沿无冲突的有向等式链到达共同端点。一般化简继续使用 Lean 的规则表。`repeat rw [r]` 仅在 `r` 描述无条件、严格缩小的改写时批量处理，未覆盖的部分继续按原生规则执行。实例见 [弱回答树的语法](../SetTheory/LargeCardinal/Iteration/WeakAnswerTreeSyntax.lean)。
- `simpa using h` 在目标和证据类型共享上下文、仅一个分量不同时，优先化简这个分量并搬运一次。仍有多个分量不一致时，两边共享本次化简的缓存。实例见 [有限序列的定义域](../Logic/FirstOrder/FormalSystem/Metatheory/ProofT/FiniteSequenceDomainSemantics.lean)。

### 从局部读法配平

`balance via [h q hq]` 可以打开指定证据，使用其存在见证或合取字段来完成目标。例如[稠密性](../Model/Forcing/Order/Tree.lean)中的 `predense_below_iff_l`。如果还要用引理构造结果，写成 `balance [ha, cross] via [h a ia]`，见[溢出](../Model/Nonstandard/CutSpill.lean)中的 `overspill_l`。左侧列表指定配平引理，右侧列表指定需要读取的局部事实或等价式。

只需重组局部证据时，可以写 `balance via []`。如果见证还要参与计算或改写，先显式取出它，再交给配平器收尾。例如 [`s1_image_l`](../SetTheory/KP/Sigma1.lean) 先取出有界见证，用单值性辨认像点，最后重组所需的存在式与合取式。

### 交换图与逐点追踪

`chaseₛ` 用当前分支中的图边、函数和等式证明目标。把交换条件、构造器返回的规格或图表放在方括号中，例如 `chaseₛ [diag]`。要查看 Lean 核对过的 `exact` 建议，可改用 `chaseₛ? [diag]`。

下例中 `c` 说明 `h` 是先作用 `f` 再作用 `g` 的复合。第一条证明沿两条边取得复合边，第二条从复合边恢复中间点。

```lean
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

namespace YesMetaZFC.SetTheory
open InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {f g h x y z : M.Domain}

example (c : It_comp_d f g h) (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z g) :
    Rd_entry_d x z h := by
  chaseₛ [c]

example (c : It_comp_d f g h) (xz : Rd_entry_d x z h) :
    ∃ y, Rd_entry_d y z g ∧ Rd_entry_d x y f := by
  chaseₛ [c]

end YesMetaZFC.SetTheory
```

- 用 `letₛ` 或 `obtainₛ` 构造复合映射后，可将 `with fn, spec` 或 `obtainₛ H, fn, spec` 命名的规格交给 `chaseₛ [spec]`。有点的域成员证据才能调用全定义性取像。单射性可从同一输出识别两个输入，取得任意目标点的原像还需要相应满射或像集证据。
- [`It_embedding_d.comp_l`](../SetTheory/LargeCardinal/Iteration/BranchTail.lean) 用 `chaseₛ [diagram, maps, inside]` 从模型列和交换律得到复合关系。[`co_strength_edge_factor_l`](../SetTheory/Pmax/Condition/OrderRows.lean) 用 `chaseₛ [diag]` 追踪共同末像。[`smap_same_range_l`](../Model/SetTheory/Embedding/Range.lean) 用 `chaseₛ [cs, spec, comm]` 将函数图相等归约到逐点比较。
- 目标是映射的初等性时，已标为 `chase_factor` 的定理可直接写成 `chaseₛ [smap_factor_l, law]`（先由配平器确定实参，再逐一追图证明剩余命题），也可以写成 `balance [...] via [...]`（后者失败时自动回退到追图引擎）。
- `chaseₛ` 只用于实际用到映射证据或映射规律的目标，否则会报错并提示改用 `balance`；有限行目标请用 `rowₛ`。普通提示只参与逐点推理。

### 在证明中途取像和命名推论

给 `chaseₛ` 写上 `as`，推出的结论就留在当前分支，原目标交给下一步。
`chaseₛ [c] as h : P` 命名事实，`chaseₛ [c] as ⟨y, hy, e⟩ : ∃ y, Q y ∧ R y`
按 `haveₛ⟨…⟩` 使用的元组模式解构见证。两种写法都可以省去方括号，推理仍需实际使用映射规律。

若已知函数证据和输入点，`at` 可以从函数的全定义性读出存在式。沿用上一例的命名空间，
取 `X Y Z : M.Domain`，依次取两个像点，再用交换条件得到复合边。

```lean
example (hf : Fn0_d X Y f) (hg : Fn0_d Y Z g) (c : It_comp_d f g h) (hx : M.mem x X) :
    ∃ z, M.mem z Z ∧ Rd_entry_d x z h := by
  chaseₛ [hf] at x as ⟨y, _, xy⟩
  chaseₛ [hg] at y as ⟨z, hz, yz⟩
  chaseₛ [c] as xz : Rd_entry_d x z h
  exact ⟨z, hz, xz⟩
```

- `chaseₛ [hf, hx] at x as ⟨y, hy, xy⟩` 的首项指定要使用的函数证据，支持
  `IsSetFunctionFromTo`、`IsSetInjectionFromTo`、`IsSetBijectionFromTo` 和 `Fn0_d`。
  单值性不能代替全定义性。额外提示参与证明输入属于定义域，已知成员关系时只写 `[hf]` 就够了。
- `y` 是像点，`hy` 证明它属于陪域，`xy` 是原图中的边。上例省略第一个陪域证明，
  第二次取像仍可由 `hf` 和 `xy` 读出 `y ∈ Y`。见证只在存在消去的作用域内有效。
- 实例可看 [`It_cone_d.fixed_l`](../SetTheory/LargeCardinal/Iteration/BranchTail.lean) 的局部等式
  和 [`AttemptCoordinates.lean`](../SetTheory/LargeCardinal/Iteration/AttemptCoordinates.lean) 中的连续取像。

### 赋值与有限行

`envₛ[x, y, z]` 由已有域元素构造 `Env M 3`。`envₛ[N | x, y, z]` 显式指定模型，若 `N.Domain` 是子类型，构造器会从局部成员证据或已知图边中补全每个坐标。构造数据时不会从存在命题中任意选点。`rowₛ` 用于 `∀ i : Fin n, …` 或有限行相等，先找整行证据，必要时再分列，共享一次追图结果。对 `Fin (n + k)`，若 `k` 已知，先核对前 `k` 列，再整体核对 `Fin n` 的尾行。尾行可用已有证据或逐点自反性，无法证明时会报告所缺的尾行。

[`Spred_s1map_d.native_truth_l`](../SetTheory/InnerModel/Jensen/PredicateSigmaRange.lean) 的两行各有五个坐标。给定两侧的结构码和图 `j`，可以这样向语义定理传递整行对应。

```lean
let ρ := envₛ[smdl_structure_l I (R := R) sx.1.2.1 | x, p, a, i, s]
let η := envₛ[smdl_structure_l I (R := S) sy.1.2.1 | y, q, a, i, t]
have same : ∀ u, Rd_entry_d (ρ.bound u).val (η.bound u).val j := by rowₛ
```

这里的战术 `rowₛ` 与 `set_predicate` 内表示一行对象语言项的记号 `rowₛ[…]` 各有自己的语法位置。

### 同一模型中的有限赋值换位

`Slim.Exchange` 单独依赖 [Definitional.Project](../SetTheory/Definitional/Project.lean)。下面两个环境的前两列顺序相反，自由变量的解释相同。

```lean
import YesMetaZFC.Tactic.Slim.Exchange

namespace YesMetaZFC.SetTheory
open Definitional.Project
open scoped YesMetaZFC.Tactic.Slim.Exchange

example {M : Structure} (x y z : M.Domain)
    (h : Formula.satisfies (⟨Fin.cases x (fun _ => y), fun _ => z⟩ : Env M 2)
      (.mem (.bound 0) (.bound 1))) :
    Formula.satisfies (⟨Fin.cases y (fun _ => x), fun _ => z⟩ : Env M 2)
      (.mem (.bound 1) (.bound 0)) := by
  simpa using h

end YesMetaZFC.SetTheory
```

扩展由槽位的实际取值构造索引映射，逐列核对环境并检查重命名后的语法，再使用 `Formula.satisfies_rename`。只尝试已知宽度为 1 到 16 的环境。源端重复、找不到对应列或无法确认自由变量解释相同时，继续用已有的 `simpa`。`simpa only` 不启用这一步。与短化简一起使用时，写 `open scoped YesMetaZFC.Tactic.Slim YesMetaZFC.Tactic.Slim.Exchange`。

[`Rf_small_d.index_l` 和 `Rf_small_d.of_index_l`](../Model/SetTheory/Source/CollectionBasis.lean) 展示了压栈赋值与显式三列之间的双向换位。模型发生变化时使用下一节的 `transferₛ`。

### 跨模型传输

已有满足性定理时，`transferₛ` 从两端的类型反求对象公式和赋值，并按顺序尝试给出的传输路径。以下写法分别取自[秩固定](../Model/SetTheory/Embedding/RankFixed.lean)、[极限档案](../SetTheory/Pmax/Closure/LimitArchive.lean)和[遗传片段](../Model/SetTheory/Internal/HereditaryKP.lean)的相应上下文。

```lean
transferₛ via hq
transferₛ from cert.1 via [work.model, map]
transferₛ from hu via i using [φ.code.closed]
```

传输后的证据可以直接用于见证构造。[`ccc_gen_fn_rep_l`](../SetTheory/Ideal/CCCGenerated.lean) 先用 `transferₛ` 证明序列表在扩张模型中仍为函数，再用 `obtainₛ (point)` 构造逐点分离得到的集合。每个扩张模型中的自然数都能用这份函数证据取值，无需先找到它在原模型中的原像。

- 目标为等价或蕴含时给出 `via` 路径即可。已有源命题的证明时用 `from`。多段路径的方向由模型、公式和赋值决定。
- `using [work]` 可提供额外的模型字段、传输证书或已经证明的语义等价。读法不唯一时，用 `reading rd_entry0_sat_l` 指定读法，也可以把带参数的翻译正确性定理直接放入路径。
- 同一有界公式在相应嵌入下可以双向传输。只有 Σ₁ 向上或 Π₁ 向下的证据时，只允许已有的方向。经过否定和蕴含前件要反转方向。改变语法需要明确的翻译定理，调整自由赋值需要闭合性和绑定行一致的证据。缺失的条件不会生成新的数学假设。

当手里的是图对象时，用 `along` 按图检索初等性证据。`along [g, f]` 按 `g ∘ f` 的顺序书写，先作用 `f`，再作用 `g`。`via [p, q]` 则按照实际传输顺序列出证据，先用 `p`，再用 `q`。`using` 可以补充图表或复合规格，供追图器恢复中间赋值。路径上的模型、公式、方向和各列对应仍由传输定理逐项核对。

```lean
transferₛ along j
transferₛ from low along j
transferₛ along [g, f] using [diag]
```

[`Spred_s0map_d.entry_l`](../SetTheory/InnerModel/Jensen/PredicateSigmaRange.lean) 给出双向读法。[`dj_below_l`](../SetTheory/InnerModel/DoddJensen/CoverHull.lean) 从已有证明沿同一张图先下传再上推。两处传输使用的公式必须各自属于允许反射的列表。

### 登记映射与规则

登记应紧跟相应的数学声明。[映射登记表](Chase/Book.lean) 根据参数名定位图对象，`via` 和 `along` 共用传输定理的登记。以 [`Smap_d`](../Model/SetTheory/Embedding/PredicateTrace.lean) 为例，在各声明可用后依次登记。

```lean
attribute [chase_arrow j] Smap_d
attribute [chase_project] Smap_d
attribute [transfer_link] smap_delta_l smap_source_l
attribute [chase_point] Smap_d.omega_l
```

`chase_project` 只读取箭头字段或同样登记的子结构。`chase_open` 允许按定义展开指定图关系或读取结构的命题字段。`chase_point` 和 `transfer_link` 的引理各需一个已登记的映射前提。`chase_key` 用唯一性引理中同头前提的公共列筛选候选，合并仍需证明原定理的全部前提。仅当图表的推理遵循同一指标与图边的连通关系时，才使用 [`chase_diagram` 和 `chase_span`](Chase/Slice.lean) 进行裁剪，例见 [`It_diagram_d`](../SetTheory/LargeCardinal/Iteration/AttemptMember.lean)。

### 元理论中的固定点和一致性

`deriveₘ` 组合普通 Hilbert 推导。遇到固定点，先给出已经证明的等价式，再用 `via D` 指定同一理论、同一算子的 `DerivabilityConditions_m`。下面两个例子分别从哥德尔固定点推出 `G ↔ Con(T)`，以及从矛盾反射的固定点和一致性推出哥二。

```lean
import YesMetaZFC.Tactic.Metatheory
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.Loeb

open YesMetaZFC.Logic FirstOrder
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT

example {σ : Signature} {T : Theory σ} {F : Sentence σ → Sentence σ}
    (D : DerivabilityConditions_m T F) (G : Sentence σ)
    (hG : Derives T [] (.iff G (.neg (F G)))) :
    Derives T [] (.iff G (.neg (F .falsum))) := by
  deriveₘ only [hG] via D

example {σ : Signature} {T : Theory σ} {F : Sentence σ → Sentence σ}
    (D : DerivabilityConditions_m T F) (ψ : Sentence σ)
    (hψ : Derives T [] (.iff ψ (.imp (F ψ) .falsum)))
    (hT : Derives.Consistent T ([] : Context σ [])) :
    ¬ Derives T [] (.neg (F .falsum)) := by
  deriveₘ only [hψ, hT] via D
```

| 写法 | 可用证据和目标 |
|---|---|
| `deriveₘ` | 从局部的 `Derives`、`Theory.Extends` 和 `Derives.Consistent` 出发，目标为 `Derives T Γ φ`、`¬ Derives T Γ φ` 或 `False` |
| `deriveₘ [h, f x]` | 在局部证据之外加入具体推导、包含或一致性证据。理论弱化只沿给出的包含方向进行 |
| `deriveₘ only [h₁, h₂]` | 只使用列出的证据。目标中写明的对象假设和反证时新引入的推导仍然有效 |
| `deriveₘ [loeb_fixed_point_m .falsum] via derivability_m` | 在原语言或纯语言 ZFC 的相应命名空间使用实际固定点。内部公式直接求证，外部不可证性还需要局部一致性证据 |

在 [Rosser](../Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Rosser.lean) 的独立性证明中，正反两支各自提供内化引理。战术把反证引入的推导传给所列引理一次，再用固定点和一致性完成反驳。

```lean
constructor
· deriveₘ [positive_internalization R hConsistent]
· deriveₘ [negative_internalization R hConsistent]
```

`via D` 只对句子使用 D1、D2、D3。由 `Derives T [φ] ψ` 可以先卸载假设再证明 `□(φ → ψ)`，不能直接得到 `□ψ`。搜索只组合已出现的可证明性子式和相应的逻辑推导。对角化、证明码检查、表示定理和 Rosser 的两条内化引理仍由数学层提供。若需要实例化背景理论公理，可先用 `derive_prop_theory` 建立局部推导。

### 诊断选项

| 按单条声明打开的选项 | 作用 |
|---|---|
| `set_option trace.slots true in` | 查看参数来源和类型 |
| `set_option trace.slots.detail true in` | 查看登记和歧义处理 |
| `set_option trace.witness true in` | 查看模型、构造依据和证据选择 |
| `set_option trace.witness.let true in` | 查看局部构造缓存、索引复用和重复子式命中次数。单步构造可直接调用原入口。 |
| `set_option trace.proofNodes true in` | 查看复用的定理和局部对象数变化 |
| `set_option trace.forward true in` | 查看后缀位置、匹配次数和得到的局部结论 |
| `set_option trace.balance true in` | 查看配平过程 |
| `set_option trace.balance.flow true in` | 查看局部证据访问、连接与消去次数 |
| `set_option trace.chase true in` | 查看候选数、命中数、等式合并、取点次数与生成深度 |
| `set_option trace.chase.detail true in` | 查看具体图边、使用的逐点引理和见证 |
| `set_option trace.transfer true in` | 查看选用的读法、传输方向和候选数 |
| `set_option trace.transfer.detail true in` | 查看证书、赋值与不匹配的条件 |
| `set_option trace.deriveMeta true in` | 查看可用推导数、可证明性子式数和搜索步数。`deriveMeta.maxSteps` 默认给反向搜索和可证明性候选共 512 步 |

`forward.maxSteps` 默认允许 256 次分支尝试。已确定的匹配不占用这个预算。预算用尽仍不能确认唯一性时，增加 `via` 中的证据或改用有序后缀。`slots.maxTries` 与 `slots.headerTries` 默认各为 16。`slots.naming` 控制命名提示，`slots.learn` 控制自动登记。`proofNodes.maxTries` 默认 12，设为 0 可单独关闭节点复用。

`chase.maxSteps`、`chase.maxPoints` 和 `chase.maxDepth` 默认分别为 2048、64 和 3，限制单次追图的候选匹配、打开的见证数和新点的生成深度。失败时先看缺少的候选前提、成员条件和对应列。预算耗尽只说明本次检索没有闭合目标。

## 导入层次

[Core](Core.lean) 只导入以 Lean 为基础的策略模块，受控约化属性见 [DeepRflAttr](DeepRflAttr.lean)。`Tactic.Forward` 直接调用 `Tactic.ObtainDep` 的消去器。`Tactic.Slim` 与其他基础战术一起编入 `ProofSearch`，可选的 `Tactic.Slim.Exchange` 留在集合论层。`Tactic.Forward` 和 `Tactic.Balance` 共用 `Tactic.Flow.Index` 的局部事实索引。`Tactic.Balance` 导入 `Tactic.ObtainDep` 与 `Tactic.Flow`，使配平器可以直接复用分块构造。`Tactic.Transfer` 也只依赖元程序，模型层的 `ProjectBounded` 与一阶 `LevyAbsoluteness` 自动提供此语法。公式、读法和集合运算先在各自数学模块中建立，前端按需依赖这些定理。`Witness` 依赖分离、收集、函数构造和编码定理，因此这些基础证明继续直接使用原始接口。只用声明器的基础模块无需导入整套集合论。

[`Tactic.Chase`](Chase.lean) 汇合 `Tactic.Transfer` 和 `Tactic.Balance`，由集合函数层的 [FunctionSemantics](../Model/SetTheory/FunctionSemantics.lean) 引入。已有该依赖的数学模块直接使用 `chaseₛ`、`rowₛ`、`envₛ` 和 `transferₛ along`。只导入 `Tactic.Core` 时仍可单独使用配平与声明语法。追图引擎和传输器随 `ProofSearch` 原生编译，数学定理在各自模块中登记。

`Witness` 已导入 `Witness.Let`。原来能用 `obtainₛ` 的文件均可直接使用 `letₛ`。`Witness.Maps` 补充 `obtainₛ` 的映射与复合语法。`Witness.Standard` 在自然数存在定理建立后提供完整标准构造，使用 `ωₛ[M]` 时可导入此层。`Tactic.DSL`、`Tactic` 和根入口依次汇合这些功能。

构建整套策略使用 `lake build +YesMetaZFC.Tactic`。根入口用 `lake build`，主包全部独立模块用 `python scripts/lean_cache.py build`。

### 语法入口与证据索引

[DSL/FirstOrder/SurfaceSyntax](DSL/FirstOrder/SurfaceSyntax.lean) 定义一阶表面语法，[Surface](DSL/FirstOrder/Surface.lean) 处理展开，[Relation](DSL/FirstOrder/Relation.lean) 处理关系记号。调试公式时可对照 [Raw](DSL/FirstOrder/Raw.lean) 的底层写法。

[FirstOrderDerives/TypedView](FirstOrderDerives/TypedView.lean) 提供推导策略读取的内在类型公式视图。[Flow](Flow.lean) 按目标合成证明，[Flow/Index](Flow/Index.lean) 保存局部证据的双向索引。追查自动化为何没有找到证据时，先看证据的方向与实参，再查调用方如何查询该索引。
