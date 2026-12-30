# 浅反射原型战术

**浅反射专供在下游项目中使用 YesMetaZFC 的 AI agent 桥接 Lean 原生证明。** 给出支持的 mathlib 定理或下游定理的名字，战术会为定理中的类型、集合、函数和前提推断一阶读法与充分的公理背景，然后复用原生证明。

## 下游 agent 从哪里开始

1. 按[使用手册](../../../MathlibBridge/README.md#安装与构建)接入独立 Lake 包 `YesMetaZFCMathlib`。只用主库时无需安装 mathlib。
2. 用 `#shallowₛ 定理名` 预览载体、模型守卫、见证和所用理论。若模型只满足 KP，可用 `within KP` 限制自动构造的公理开销。
3. 需要可复用的一阶闭句时用 `shallowₛ`。已有一阶模型中的目标时用 `reflectₛ`。若同一目标能匹配多套图或载体，可用 `only [...]` 圈定证据。具体写法见[下游示例](../../../MathlibBridge/Examples.lean)。

```lean
import YesMetaZFCMathlib
shallowₛ Set.image_inter
```

这条命令在当前命名空间发布一份固定闭句和 `Project.Derives KP image_inter_m`。若目标中已有交集与像集的见证，可用 `reflectₛ Set.image_inter` 直接证明相应的模型对象相等。

## 战术模块

[主库入口](../Shallow.lean) 汇合本目录中不依赖 mathlib 的实现。[Plan](Plan.lean) 记录参数、命题、见证和理论档位。[Layout](Layout.lean) 决定它们的位置和作用域。同一份陈述由 [Report](Report.lean) 预览，由 [Statement](Statement.lean) 生成一阶公式，由 [Meaning](Meaning.lean) 转回 Lean 中的模型目标。

[集合论基础](../../SetTheory/Shallow.lean) 给出这些运算的模型证明。匹配 mathlib 类型、调用原生定理和注册命令的是 [MathlibBridge](../../../MathlibBridge/README.md) 中的可选前端。仅导入主库入口不会注册下游命令。

## 从定理到一阶推导

1. [读取类型](../../../MathlibBridge/YesMetaZFCMathlib/Inspect.lean)。从已精化的声明提取全部显式、隐式、实例参数和证明前提，按变量身份建立坐标。通常直接调用原定理。若最外层显式给出存在见证，也可以读取具体项并复用该构造子的证明字段。
2. [确定对象与作用域](Layout.lean)。相同运算共享坐标。输入对象按载体加守卫。只依赖输入的数学前提先于构造出现。含运算的前提在相应对象出现之后再使用。依赖量词的函数值放在其最内层依赖所在的作用域。
3. [解释原生对象](../../../MathlibBridge/YesMetaZFCMathlib/Apply.lean)。每个坐标都配一份已证读法。将前提沿等价送入原生定理，再将原生结论沿反向等价读回。一个读法错误会使 Lean 无法检查定理应用。
4. [生成闭句](Statement.lean)。使用已有的 [set_predicate](../DSL/SetTheory/Predicate.lean) 与 [满足性组合引理](../DSL/SetTheory/PredicateSound.lean)，一次生成对象公式、模型谓词、自由闭合性和读法。深语法使用集合论主线的 `Definitional.Project`。
5. [构造内部见证](../../../MathlibBridge/YesMetaZFCMathlib/Prove.lean)。在给定背景的任意模型中依次打开存在证明，同时保留所得对象的成员或图边刻画。每个输出见证都出现在闭句的存在量词中。
6. [核验并发布](../../../MathlibBridge/YesMetaZFCMathlib/Command.lean)。用 [Project 完备性](../../Model/SetTheory/ProjectCompleteness.lean) 把所有小模型上的语义后承转成普通推导。若任一步失败，撤销本次生成的声明和登记。这里得到 `Derives` 判断。内部证明码另有编码要求。

## 存在式怎样进入模型

有两个不同的问题。一个原生存在证明可以给出逐点性质，模型还需要包含实现这些性质的集合或函数图。任意外部见证都可表示的假设在一般模型中不成立。有关反例见 [HigherOrderParameters](../../Model/SetTheory/HigherOrderParameters.lean)。

### 读取证明中的具体项

[readResult](../../../MathlibBridge/YesMetaZFCMathlib/Inspect.lean) 在定理参数处打开最外层的应用和 `let`。若结果是 `Exists.intro v h`，尝试把 `v` 作为已有的集合或函数图运算读取。连续的存在量词可依次处理。复用输入时保留一个等同于输入的存在见证。最终用实际实例化后的原证明重新取出 `h`，由 Lean 检查它在这些原生读法上能否证明目标。不能据此把任意不透明选择项变成模型对象。

存在前提可以沿另一方向处理。对于 `(∃ F, P F) → Q`，可给任意满足图守卫和 `P` 的内部对象证明 `Q`。应用原定理时把它的原生解释和前提重新封入存在证明。因此使用给定的右逆不要求对象选择公理。

### 由逐点性质重建集合或函数图

[Pointwise](../../../MathlibBridge/YesMetaZFCMathlib/Pointwise.lean) 处理集合和函数规格，[Apply](../../../MathlibBridge/YesMetaZFCMathlib/Apply.lean) 将同一个一阶条件交给仓库的分离战术，生成可表示性证据。量词内的函数值在相应陪域中求取。有界路径由 `via₀` 核验 Δ₀ 条件。一般分离使用 ZF。

* 对 `∃ S, ∀ x, P x (x ∈ S)`，在载体 A 上按 `P x (x ∈ A)` 分离。如果把 x 放进去满足条件就纳入，否则原生见证只能在 x 处取假。由此得到的集合在每一点满足原条件。读取器检查对 S 的查询是否都在当前点。
* 对 `∃ g, ∀ x, R x (g x)`，外部 g 给出每个纤维非空。若已有内部关系图则直接用它，否则先在有界积或共同上界上分离。除非另有确定性证据，使用 [ZFC.uniformize_l](../../SetTheory/DependentChoice.lean) 得到模型中的单值子图。依赖版将类型族读为给定关系的纤维，将原生输出解释成对应子类型的元素。
* 对 `∃ g, ∀ x y, R x y ↔ g x = y`，关系本身具有单值性。对仅要求 `R x (g x)` 的命题，逐点等式或同一关系的 `∀ x, ∃! y, R x y` 前提同样可免去选择。当每行要么单值要么允许全部输出时，[prefer_l](../../SetTheory/Shallow/Selection.lean) 统一使用一个可用的默认值，空定义域也适用。
* 以上读法提供双向等价，因而也能用在原定理的等价式、否定或更深量词内。直接从构造子取证的路径只用于最外层连续存在结论。局部读取无法逐点解决 `g (g x)` 一类跨输入条件。

### 像集、代表与限制图

[内部构造](../../SetTheory/Shallow/Selection.lean) 与 [mathlib 读法](../../../MathlibBridge/YesMetaZFCMathlib/Selection.lean) 分开证明。给定 `T ⊆ F '' S`，取 `U = S ∩ F ⁻¹' T` 即可得到 `F '' U = T`。若还要求在 U 上单射，改为从 T 到 S 选择一个截面，再取其像。扩张已有代表集 L 时，在纤维条件中要求每个已有代表都等于新选出的点。原生单射条件保证这条限制可满足。

当陪域本身也是待求对象时，`Set.surjOn_iff_exists_map_subtype` 的实现先取内部像集，再把原图限制到指定子集，并证明限制图满射到该像集。两层见证均只用 KP。反过来由内部图的全定义与单值性得到原生子类型映射，避免混淆对子类型和对整个载体的满射。

### 集合谓词的读法

[Collection](../../../MathlibBridge/YesMetaZFCMathlib/Collection.lean) 把内部子集族或函数图族解释成其实际成员的原生像。`∃ f ∈ H, …` 可以直接取回 H 的内部成员。族交限制在共同载体 A 上，因此空族的交为 A。这里不要求向下封闭，也不能与下文的外部幂集读法混用。

[Query](../../../MathlibBridge/YesMetaZFCMathlib/Query.lean) 处理 `p : Set α → Prop`。设模型中的 P 表示集合谓词。存在测试把 `p s` 解释成“有表示 s 的 X 属于 P”，全称测试解释成“每个表示 s 的 X 都属于 P”。二者在有表示的 s 上由外延性保证一致。没有表示时，存在测试为假，全称测试为真。编译器拒绝在同一参数上混用这两种延拓。对于 `p (f '' s)`，只要正像有内部表示，就能在指定上界内用完整原像构造内部子集，重新实现相同的正像。

## 载体与幂集的读法

### 无须内部底集的集合定律

在只涉及成员、包含、集合相等及部分布尔运算的片段，载体可以直接取为 `M.Domain`。对象 `X` 对应谓词 `fun x => M.mem x X`。[Members](../../../MathlibBridge/YesMetaZFCMathlib/Members.lean) 因此能把 `Set.Subset.antisymm` 解释成任意两个对象的反对称性，无须额外的内部全域集合。补集和全载体会切换到下一种读法。

### 显式载体与函数图

令 `Point A` 为满足以下条件的谓词 `p` 所构成的类型。

$$
\exists a\in A,\quad p=(x\mapsto x=a).
$$

给定函数图 `F : A → B`，定义 `act f p` 的成员谓词为

$$
y\mapsto\exists x,\ p(x)\land\langle x,y\rangle\in F.
$$

函数图的全定义性、陪域与单值性保证它仍然是一个单点。载体上的代表元只在证明命题时打开。[图边与求值](../../SetTheory/Shallow/Point.lean)、[原生集合运算](../../../MathlibBridge/YesMetaZFCMathlib/Reading.lean) 和 [双射的逆](../../../MathlibBridge/YesMetaZFCMathlib/Equiv.lean) 均沿用这种方法。

`Reads X s` 除了记录逐点对应，还要求 `X ⊆ A`。漏掉这一条会使不同对象因在载体上截面相同而被误判为相等。局部证明允许调用者自己的有序对解释。闭句入口使用 Kuratowski 对。公式里的外延等同与模型域元素的 Lean 相等之间使用真实的外延性证据。

[序](../../../MathlibBridge/YesMetaZFCMathlib/Order.lean) 和 [代数](../../../MathlibBridge/YesMetaZFCMathlib/Algebra.lean) 的结构参数在同一单点载体上显式构造。偏序包含关系图、预序律和反对称律。二元运算需要一张以载体的笛卡尔平方为定义域的内部函数图。原定理所需的结合律、交换律、单位元和左逆条件成为闭句中的假设。不同的序或运算可共用一个底集。

### 幂集族

[Family](../../../MathlibBridge/YesMetaZFCMathlib/Family.lean) 对内部集合族 `U` 与外部集合族 `S` 要求四件事。

* `U` 的每个成员都是底集的内部子集。
* 任意可表示子集在两个集合族中的成员资格一致。
* `S` 向下封闭。
* `S` 的每个成员都包含在该族的某个可表示成员中。

若 `U ⊆ V`，给定外部 `s ∈ S`，先取可表示上界 `t ∈ S`，由内部包含将它送到目标族，最后用向下封闭得到 `s` 在目标族中。这一推理不要求 `s` 本身可表示。两个族取交时，两个可表示上界的内部交集仍是上界。该方法支持 `Set.powerset_inter` 等定理，不将任意外部幂集等同于内部幂集。

## 模型、宇宙与公理

[基础档位](../../SetTheory/Shallow/Basis.lean) 按外延性、外延性加配对、KP、ZF、ZFC、ZFCω 排列。[理论继承](../../SetTheory/Shallow/Theory.lean) 在 Lean 中逐档证明。生成器选择已有构造所需的充分背景，`within` 可以进一步收紧上限。比如函数图已有时，取值使用全定义性。实际要求复合图时，使用 KP 的 [有界图构造](../../SetTheory/InnerModel/Recursion/Composition.lean)。需要幂集对象时使用 ZF。源定理的宿主选择依赖不会自动变成对象理论的选择公理。

最高档是 ZFC 加一个固定 Project 闭句。该句要求有模型内部的 ω 以及以它为定义域的严格递增序数值函数图，且每项都严格大于 ω，正则且为强极限。该上限是本企划的理论选择。这里不证明这个理论有模型，也不据此断言 Lean 与之等强。

模型域和宿主类型宇宙分别处理。可统一时直接在任意模型中实例化。若源声明固定了宇宙，先在适合它的层证明语义，再用 [模型提升同构](../../SetTheory/Shallow/Universe.lean) 回到小模型。若不同参数要求不同层，分别提升单点表示的类型。最后通过完备性和可靠性得到任意宇宙的模型结论。这些步骤不在模型内部引入大基数。

## 扩展与限制

* 下游缩写可用 `@[shallow_unfold]`。单字段命题结构会通过它的构造子和投影重新封装。新运算需同时给出参数读法、原生解释保持定理，以及需要创建对象时的内部构造和公式读法。
* [局部匹配](../../../MathlibBridge/YesMetaZFCMathlib/Local.lean) 使用现有 `Flow` 索引。证据须与当前模型、图、编码和端点同时一致。若有不等价的匹配，调用者可用 `only [...]` 指定证据。局部战术优先利用已有对象。当目标匹配完整的存在结论时，也可以从模型理论证据调用与闭句相同的构造脚本。
* 原生定理的全称参数可实例化为可表示的集合、谓词或函数。对存在结论，生成器须给出可表示性证明或具体的内部构造。完全无界的高阶量词仍需另行解释。
* 不将原生 `Nat` 全称结论直接推广到内部 ω。内部归纳仍需 [IsOmega.induction](../../SetTheory/Ord/Natural.lean) 要求的性质集合。也不从内部良序推断外部良基性。
* 源定理和所发布的推导须通过宿主公理依赖检查，仅允许 `propext`、`Quot.sound`、`Classical.choice`。元程序负责生成证明，Lean 内核检查最终项。

主库的独立入口为 [YesMetaZFC.SetTheory.Shallow](../../SetTheory/Shallow.lean)。构建与下游接入见 [使用手册](../../../MathlibBridge/README.md)。

早期方案的实验环境和成本记录见[浅反射企划](../../../markdown/SHALLOW_REFLECTION.md)。运行当前版本请使用[下游包手册](../../../MathlibBridge/README.md)。
