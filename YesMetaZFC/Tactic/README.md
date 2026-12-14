# 数学 DSL 与证明策略

`import YesMetaZFC.Tactic` 汇合数学记号、模型内构造和证明策略。只写一类证明时，可以导入下面对应的入口。库内已有的数学模块可以提供相同语法，不必重复导入。

| 需要完成的工作 | 最小入口 | 常用写法 |
|---|---|---|
| 声明定理、复用局部参数 | [Tactic.Slots](Slots.lean) | `theoremₛ`、`theoremₛ?`、`slotsₛ`、`#slotsₛ` |
| 命名局部表达式 | [Tactic.LocalAlias](LocalAlias.lean) | `local_alias "I" => ...` |
| 由给定引理配齐实参 | [Tactic.Balance](Balance.lean) | `balance`、`refine_balance`、`balance?` |
| 同时使用以上三项 | [Tactic.Core](Core.lean) | 可从数学基础层导入 |
| 一阶公式与推导记号 | [DSL.FirstOrder](DSL/FirstOrder.lean) · [DSL.Metatheory](DSL/Metatheory.lean) | `fo[σ] ⟪…⟫`、`𝒂ₘ(…)` |
| 基本集合论的对象语言 | [DSL.BasicSetTheory](DSL/BasicSetTheory.lean) · [DSL.Numeral](DSL/Numeral.lean) · [DSL.FiniteHierarchy](DSL/FiniteHierarchy.lean) | `∅ₘ`、`𝒫ₘ(x)`、`numₘ(n)`、`Vₘ(i)` |
| 结构语法码与原核推导 | [DSL.Encoding](DSL/Encoding.lean) · [DSL.Reify](DSL/Reify.lean) | `code_consₘ(x, xs)`、`imp_codeₘ(p, q)`、`rs_reify h` |
| 集合公式、类与具名谓词 | [DSL.SetTheory](DSL/SetTheory.lean) · [DSL.SetTheory.Predicate](DSL/SetTheory/Predicate.lean) | `set!`、`class!`、`set_predicate`、`set_predicate_rule` |
| 序数与传递集记号 | [DSL.SetTheory](DSL/SetTheory.lean) 中的 [Ordinal](DSL/SetTheory/Ordinal.lean) | `Ord(α)`、`Trans(X)`、`α <ₒ β`、`α ≤ₒ β` |
| 闭合、Δ₀ 证书和满足性读法 | [DSL.Closed](DSL/Closed.lean) · [DSL.Schema](DSL/Schema.lean) | `closedₛ`、`deltaₛ`、`readₛ` |
| 在模型内构造集合、关系和函数图 | [Tactic.Witness](Witness.lean) | `obtainₛ` |
| 包含单射、常值、复合与逆图 | [Tactic.Witness.Maps](Witness/Maps.lean) | `⟪X ↪ Y⟫`、`⟪X ↦ y⟫`、`⟪g ∘ f⟫`、`⟪invₛ(f)⟫` |
| 限制映射、恒等映射、后继与最小归纳集 | [Tactic.Witness.Standard](Witness/Standard.lean) | `⟪f ↾ X⟫`、`⟪idₛ(X)⟫`、`⟪succₛ(X)⟫`、`⟪ωₛ[M]⟫` |
| 有限寄存器集合程序 | [DSL.SetFn](DSL/SetFn.lean) | `setfn!`、`union_for` |
| 以上数学记号与构造的总入口 | [Tactic.DSL](DSL.lean) | `import YesMetaZFC.Tactic.DSL` |
| 解构已有的存在与合取证据 | [Tactic.ObtainDep](ObtainDep.lean) | `obtain_dep`、`exact_pack`、`refine_pack` |
| 受控约化与有限查表 | [Tactic.DeepRfl](DeepRfl.lean) · [Tactic.TableMem](TableMem.lean) | `deep_rfl`、`table_mem` |
| Hilbert 推导、变量闭合与理论包含 | [FirstOrderDerives](FirstOrderDerives.lean) · [DerivesClosure](DerivesClosure.lean) · [DeriveFreeClosed](DeriveFreeClosed.lean) · [TheoryInclusion](TheoryInclusion.lean) · [FiniteBasisModels](FiniteBasisModels.lean) | `derive_prop`、`derive_close`、`derive_free_closed`、`theory_inclusion`、`finite_basis_models` |

表中的模块名均以 `YesMetaZFC.` 开头，`DSL.` 是 `YesMetaZFC.Tactic.DSL.` 的缩写。数学对象继续使用原有命名空间。邻近的 [证明工程指南](../../markdown/ENGINEERING.md) 说明推导接口，[命名规范](../../markdown/ProofNaming.md) 说明对象符号和层后缀。

导入入口后，按需打开相应的记号。基本集合论的符号和结构语法码分别在下面两个作用域内生效。`numₘ` 随 `BasicSetTheory` 命名空间生效。

```lean
open YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory
open scoped YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
open scoped YesMetaZFC.Logic.FirstOrder.FormalSystem.Symbols
```

`rs_reify h` 只对能展开为 `Nonempty.intro` 的已有证明提取推导树。导出的语法树仍由 Lean 检查。

### 选择表达层次

写纯集合论句子时，用 `sentence! ⟪∀ α β, (Ord(α) ∧ β <ₒ α) → Ord(β)⟫` 表达序数的向下封闭。需要同时得到对象公式和它在模型里的含义时，用 `set_predicate` 登记谓词。已有模型中的集合对象和存在证明则用下面的 `obtainₛ` 构造。

编写在集合上运行的程序时使用 `setfn!`。[集合程序库](../SetTheory/InnerModel/Computation/Library.lean) 用两次差集求交集。

```lean
setfn! (x, y) {
  set d = x - y;
  return x - d;
}
```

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

常用载体有 `⟪𝒫(X)⟫`、`⟪⋃ X⟫`、`⟪{x,y}⟫`、`⟪X ∪ Y⟫`、`⟪X × Y⟫`、`⟪X ⟶ Y⟫` 和 `⟪ranₛ(f)⟫`。`⟪ranₛ(f)⟫ via hf, hd` 可从字段投影指定函数及定义域证据。若模型依据来自结构字段，可写 `⟪𝒫(X)⟫ via B.zf` 或 `⟪X × Y⟫ using I via B.zf`。仅有 KP 时可构造 `⟪∅[M]⟫`、`⟪X ∪ {a}⟫` 和使用 Kuratowski 编码的 `⟪X ×ₖ Y⟫`。`via` 指定分离依据，`via₀` 额外要求有界性证书。已有定理可直接返回完整结论时，保留直接调用。已经取得的见证链可用 `obtain_dep` 一次拆开。

`obtainₛ g, hg := ⟪f ↾ X⟫ using I` 给出限制图及其刻画。`⟪idₛ(X)⟫` 使用恒等图的存在定理，只暴露该定理给出的自双射性质。`⟪succₛ(X)⟫` 只需要 KP。`⟪ωₛ[M]⟫` 由模型上的 ZF 证据构造最小归纳集。该入口导入自然数存在性定理，构造自然数的底层证明只依赖基础载体入口。

具名公式优先使用随公式生成的 `_freeClosed` 证明或对应的 `_closed_l` 定理。已有闭合定理采用其他名称时，构造器会从 `[simp]` 索引中取出同一公式的候选，核对结论并补齐已有证据。闭合性还依赖另一条公式时，可以用 `have` 明示局部证书。外部模型的性质要先用该模型的满足性定理读回，不能直接当作内部公式。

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

### 从已有见证构造新见证

[有限集的子集仍有限](../SetTheory/Card/Finite.lean) 这一证明中，前面的 `finite_insert_l` 已经给出了 `hX : Finite_d I ω X`。先从 `hX` 取出自然数 `n` 和从 `X` 到 `n` 的单射，再由包含关系构造从 `Y` 到 `X` 的单射。复合后直接得到所需见证。

```lean
theoremₛ finite_subset_l {ω X Y} (hX) (hY : M.MemberSubset Y X) : Finite_d I ω Y := by
  obtain_dep ⟨n, hn, F, hF⟩ := hX
  obtainₛ G, hG := ⟪Y ↪ X⟫ using I via hY
  exact ⟨n, hn, exists_compositionInjection hZF I hG hF⟩
```

## 复用已有定理

[ProofNodes](ProofNodes.lean) 按结论形状索引已导入的存在定理。优先使用局部完整证据，候选须重新统一全部实际参数，剩余前提只能由已有证明满足。普通分离在候选可以缩小局部构造时复用定理，必要时用 `obtain_dep` 共享外层目标。

`balance [f, g]` 只用给定项和局部证据闭合目标。`refine_balance [f, g]` 可留下具名缺口，`balance? [f, g]` 展示可重放的证明。位置不确定时，可显式写 `f (x := a)`。

| 按单条声明打开的选项 | 作用 |
|---|---|
| `set_option trace.slots true in` | 查看参数来源和类型 |
| `set_option trace.slots.detail true in` | 查看登记和歧义处理 |
| `set_option trace.witness true in` | 查看模型、构造依据和证据选择 |
| `set_option trace.proofNodes true in` | 查看复用的定理和局部对象数变化 |
| `set_option trace.balance true in` | 查看配平过程 |

`slots.maxTries` 与 `slots.headerTries` 默认各为 16。`slots.naming` 控制命名提示，`slots.learn` 控制自动登记。`proofNodes.maxTries` 默认 12，设为 0 可单独关闭节点复用。

## 导入层次

`Core` 只依赖 Lean。公式、读法和集合运算先在各自数学模块中建立，前端按需依赖这些定理。`Witness` 依赖分离、收集、函数构造和编码定理，因此这些基础证明继续直接使用原始接口。上层需要构造器时导入 `YesMetaZFC.Tactic.Witness` 或已有的相应上层入口。只用声明器的基础模块无需导入整套集合论。

构建整套策略使用 `lake build +YesMetaZFC.Tactic`。根入口用 `lake build`，全部独立模块用 `py scripts/lean_cache.py build`。
