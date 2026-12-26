# 浅反射原型战术使用手册

**这个原型专供在下游项目中使用 YesMetaZFC 的 AI agent 桥接 Lean 原生证明。** 给出一条支持的 mathlib 定理或下游定理的名字，战术就能推断模型对象、所需的关系和公理，并生成模型证明与一阶推导。

`YesMetaZFCMathlib` 是可选的下游 Lake 包，使用 Lean 4.37.1 和 mathlib v4.37.1。主库只依赖工具链。首次使用请先[安装与构建](#安装与构建)，再在下游 Lean 文件中尝试以下例子。

```lean
import YesMetaZFCMathlib

namespace Demo
#shallowₛ Set.image_inter
shallowₛ Set.image_inter

#print image_inter_d
#check image_inter_model_l
#check image_inter_l
#check image_inter_derives_m
end Demo
```

第一条命令预览解释，不发布声明。第二条只接收一个名字。对 `Set.image_inter`，战术得到两个载体、一张函数图、两个子集和单射前提。它用 KP 的有界分离构造下列五个集合，证明最后两个待比较的对象相等。

| 内部对象 | 意义 |
| --- | --- |
| `U₁` | `X ∩ Y` |
| `U₂` | `F '' U₁` |
| `U₃`、`U₄` | `F '' X`、`F '' Y` |
| `U₅` | `U₃ ∩ U₄` |

所得结论包含这五个对象的存在性、各自的成员刻画及 `U₂ = U₅`。表中的编号便于阅读，实际坐标以 `#shallowₛ` 为准。完整例子见 [Examples.lean](Examples.lean)。

## 存在量词与内部见证

例如想在模型中从一个集合里取出像集不变的单射代表集，可以直接运行

```lean
import YesMetaZFCMathlib

namespace Representatives
#shallowₛ Set.exists_subset_bijOn
shallowₛ Set.exists_subset_bijOn
#print exists_subset_bijOn_d
#check exists_subset_bijOn_model_l
#check exists_subset_bijOn_derives_m
end Representatives
```

给定内部函数图 `F : A → B` 以及 `S ⊆ A`，模型证明先给出 `Y = F '' S`，再给出 `U ⊆ S`、`F '' U = Y` 和 `F` 在 `U` 上的单射性。这里的 `Y` 和 `U` 都是模型元素。要在已有证明中直接得到这些对象，可以写

```lean
import YesMetaZFCMathlib.Local

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Shallow YesMetaZFC.SetTheory.InnerModel

section
variable {M : YesMetaZFC.SetTheory.Structure} (z : M.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

example {A B F S : M.Domain} (f : M.IsSetFunctionFromTo J F A B) (s : M.MemberSubset S A) :
    ∃ Y, Image_d J Y F S ∧ ∃ U, M.MemberSubset U S ∧ Image_d J Y F U ∧ InjOn_d J F U := by
  reflectₛ Set.exists_subset_bijOn
end
```

下表列出只给名字时的实际选择。`within` 可以用来检查这条路径的公理开销。

| 定理名 | 背景 | 见证如何取得 |
| --- | --- | --- |
| `Function.HasRightInverse.surjective` | Pair | 打开前提中已有的右逆 |
| `forall_existsUnique_iff` | Pair | 唯一存在时原关系已经是函数图 |
| `Function.bijective_iff_has_inverse` | KP | 反转双射的图边 |
| `Function.factorsThrough_iff` | KP | 解 `g = h ∘ f`，在值域外补同一个默认值 |
| `Set.subset_image_iff` | KP | 取原像与指定集合的交 |
| `Set.surjOn_iff_exists_map_subtype` | KP | 先取像集，再给出以它为陪域的满射限制图 |
| `Set.mem_seq_iff` | KP | 在给定函数图族中量化，构造所有可能输出的集合 |
| `Function.Surjective.hasRightInverse` | ZFC | 为每个输出选一个原像 |
| `Set.range_subset_range_iff_exists_comp` | ZFC | 解 `f = g ∘ h`，按输入在 `g` 的纤维中选取 |
| `Set.BijOn.exists_extend_of_subset` | ZFC | 选代表时保留已有截面 |
| `Classical.skolem` | ZFC | 将依赖类型族读作内部关系的各个纤维，选择一张截面图 |

同样的规则适用于下游定理。读取器会尝试提取最外层连续 `Exists.intro` 给出的可解释集合和函数项，随后检查剩余证明与这些项相符。对于按性质给出的存在结论，它从原生证明得到逐点事实，在模型中重建满足条件的对象。重建的对象可能与原生证明选出的见证不同。

* `∃ S : Set α, ∀ x, P x (x ∈ S)` 可以包含合取、析取、蕴含、否定以及其他已支持的点量词。战术尝试把每个点放入集合，满足条件时才纳入。谓词类型 `α → Prop` 也有对应读法。
* `∃ g : α → β, ∀ x, R x (g x)` 一般需要内部选择。若逐点等式或匹配的 `∀ x, ∃! y, R x y` 已给出单值性，可以直接用关系图。见 [unique_section 和 constant_into](Examples.lean)。
* `∃ s ∈ H, …`、`∀ s ∈ H, …` 可在指定的内部子集族或函数图族中解释。集合谓词 `p : Set α → Prop` 还支持 `Set.exists_subset_image_iff` 等受限形式，详见[集合谓词的读法](../YesMetaZFC/Tactic/Shallow/README.md#集合谓词的读法)。
* 逐点路径要求同一个输出位置。比如 `g (g x)` 或 `f x ∈ S` 与 `x ∈ S` 的联立约束不能靠逐点独立选择解决。若没有可读的具体见证或另行证明的构造，命令会拒绝。

## 安装与构建

如果下游项目与本仓库同级，在其 `lakefile.toml` 中加入以下依赖。路径指向本目录，请按实际检出位置调整。

```toml
[[require]]
name = "YesMetaZFCMathlib"
path = "../YesMetaZFC/MathlibBridge"
```

在下游根目录运行 `lake update` 和 `lake build`。本包已经声明了对上级 YesMetaZFC 与同版本 mathlib 的依赖。若下游本来就直接依赖其中之一，须让 Lake 解析到兼容的同一份源码和工具链，不能混用不同 Lean 版本的 `.olean`。

在本仓库里，可以直接进入 `MathlibBridge` 运行以下命令。初次构建若本地没有 mathlib 编译缓存，可以先执行第一行。

```powershell
lake exe cache get Mathlib.Data.Set.Function Mathlib.Data.Set.Lattice.Bounded Mathlib.Order.Hom.Basic Mathlib.Algebra.Group.Basic
lake --wfail build
lake env lean -DwarningAsError=true Examples.lean
```

使用普通 Lean 文件。主库尚未采用 Lean 的 `module` 模式，因此下游有 `module` 文件头时，需把桥接代码放在普通文件中。只用局部战术时可以 `import YesMetaZFCMathlib.Local`，只需生成声明时可以 `import YesMetaZFCMathlib.Command`。两者都由 `import YesMetaZFCMathlib` 提供。

## 输出与公理需求

```lean
import YesMetaZFCMathlib

namespace Demo
shallowₛ Set.InjOn.image_inter as restricted within KP
shallowₛ Set.powerset_inter within ZF
shallowₛ OrderEmbedding.strictMono within Pair
shallowₛ mul_mul_mul_comm

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Shallow

theorem restricted_zfc_m : Derives ZFC restricted_m :=
  Basis.lift_m .kp .zfc (by decide) restricted_l

theorem restricted_ceiling_m : Derives ceiling_m restricted_m :=
  Basis.ceiling_derives_m .kp restricted_l
end Demo
```

`as` 改变词根。默认词根是定理名的末段，因而 `Set.InjOn.image_inter` 与 `Set.image_inter` 同时出现时应为其中一个改名。声明发布在当前命名空间。

| 以 `restricted` 为例 | 含义 |
| --- | --- |
| `restricted_d` | 针对模型对象的普通 Lean 谓词，使用 `#print` 阅读 |
| `restricted_body_m`、`restricted_body_m_freeClosed` | 深度零的 Project 公式及无自由变量证明 |
| `restricted_body_sat_l` | 公式满足关系与模型谓词之间的双向等价 |
| `restricted_m` | 与模型和赋值无关的固定闭句 |
| `restricted_model_l` | 任意满足所选理论的模型都满足上述谓词 |
| `restricted_l` | `SemanticallyEntails KP restricted_m` |
| `restricted_derives_m` | 普通一阶推导 `Project.Derives KP restricted_m` |

`within` 只指定上限。所选档位是当前构造能证明足够的背景。战术不判定一个命题是否能在更弱理论中证明。上限不足时停止，报告涉及哪些构造。已有见证时可改用下文的局部入口。

| 上限 | 背景及用途 |
| --- | --- |
| `Ext` | 外延性。比如两个任意集合互相包含推出相等 |
| `Pair` | 外延性和配对。解释给定的图、关系、代数运算与单点集 |
| `KP` | 交、并、差、空集、像与逆像，以及复合图、逆图、恒等图和常值图 |
| `ZF` | 内部幂集和需要一般公式分离的见证 |
| `ZFC` | 一般的逐点选择、右逆及单射代表集 |
| `ZFCω` | 默认上限。ZFC 加一列按模型内部的 ω 严格递增的强不可达基数 |

模型间的理论继承由 [Basis.models_l 和 Basis.lift_m](../YesMetaZFC/SetTheory/Shallow/Theory.lean) 证明。最高档是明确的相对理论。工具不假定它有模型，也不主张它等于 Lean 本身的精确证明论强度。

## 已有模型中的战术

```lean
import YesMetaZFCMathlib.Local

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Shallow

example {M : YesMetaZFC.SetTheory.Structure} {C : OrderedPairConvention}
    {I : C.Interpretation M} {A B F X Y U V : M.Domain}
    (f : M.IsSetInjectionFromTo I F A B)
    (x : M.MemberSubset X A) (y : M.MemberSubset Y A)
    (u : Image_d I U F X) (v : Image_d I V F Y) :
    M.IsDisjoint U V ↔ M.IsDisjoint X Y := by
  reflectₛ Set.disjoint_image_iff
```

这里已经有两个像集。证明不需要再给出 KP 或外延性。局部战术也接受 `reflectₛ using Set.disjoint_image_iff`。上下文中若有多套解释，写 `reflectₛ Set.disjoint_image_iff only [f, x, y, u, v]`。用 `set_option trace.shallow true in` 包围声明可查看参数匹配结果。目标包含完整的存在结论时，战术也可利用当前模型的理论证据自动构造所需对象。已有定理要求固定宇宙且不匹配当前模型时，优先用闭句命令，再应用生成的模型定理。

## 支持范围

* **集合与函数**涵盖包含、相等、不交、交并差、补集、空集、单点、插入、全载体、像、逆像、值域、函数复合、双射的逆、恒等和常值映射。支持 `Function.Embedding`、`Equiv`、`Set.InjOn`、`Set.MapsTo`、`Set.SurjOn`、`Set.BijOn` 等能归约为已支持命题的接口。
* **序与代数**涵盖二元关系、预序、偏序、单调性、保序映射、序嵌入、序同构，以及加法和乘法的交换结构、半群、幺半群和群的部分一阶等式。每份结构都由相应的图和运算律解释。支持的结构中仍可能出现暂未处理的常量或投影。
* **用户定义**可以在非递归缩写前写 `@[shallow_unfold]`。只需登记需要展开的定义。参数化证明的正文可使用任意已有引理，前提和结论须有已支持的读法。参见 [局部单射下的三个像集定律](Examples.lean)。
* **量词与宇宙**支持载体元素上的全称和存在，以及量词内部的函数求值。固定宇宙与混合宇宙可用闭句入口。定理头部的集合、谓词与函数参数限定在内部可表示的对象上。存在结论须能提取可解释的项，或有经过证明的模型内构造。
* **数学边界**　任意 Lean 子集未必属于内部幂集。幂集族的双向读法要求向下封闭和可表示上界。内部有限性、良基性或 ω 不自动给出外部 `Fintype`、`WellFounded` 或标准 `Nat`。无法建立读法时会报错。源定理和生成的推导只接受 `propext`、`Quot.sound` 和 `Classical.choice` 这三种宿主公理依赖。

[战术区的实现与证明路线](../YesMetaZFC/Tactic/Shallow/README.md) 说明参数推断、见证作用域及可信边界。
