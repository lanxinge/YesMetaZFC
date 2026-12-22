# 战术与 DSL 体系的下一阶段设计

本文写给负责 `YesMetaZFC/Tactic` 及其下游迁移的智能体。目标只有四个，按优先级排列：

1. **少写废话**：证明里只留下数学上有内容的步骤，记账工作交给记号和战术。
2. **保持速度**：任何新战术不得让单模块检查时间越过一分钟；能用记号解决的不用搜索。
3. **减少行数**：以全库净行数下降为验收标准，而不是以新增功能数为标准。
4. **数学更美观**：证明读起来应当像论文里的一段话，而不是一串投影和下标。

本文先给出现状诊断（全部带计数），再给出设计原则，然后按收益排序列出工作流，最后单独设计一族面向内模型映射与交换图的新战术 `chaseₛ`。用户规则（`AGENTS.md`）优先于本文的一切建议。

---

## 0. 现状诊断

计数均为 `YesMetaZFC/Tactic` 以外的 `.lean` 行数（约 4500 个文件），2026-12-20 统计。

### 0.1 已经承重的部分

| 入口 | 行数 | 评价 |
|---|---|---|
| `obtain_dep` | ≈ 63 900 | 全库最主要的解构手段，保留 |
| `theoremₛ` | ≈ 26 000 | 已全面铺开 |
| `balance` / `refine_balance` | ≈ 10 900 / 385 | 主力收尾器，但从不承担"组合映射"这类推理 |
| `local_alias` | ≈ 7 200 | 绝大部分是同一套 Z/k/I 头部的复制 |
| `obtainₛ` / `letₛ` | ≈ 5 600 / 1 200 | 模型内构造的标准入口 |
| `set_predicate` | ≈ 4 000 | 定义命题的标准入口 |
| `exact_pack` / `refine_pack` | 3 203 / 1 519 | 保留 |
| `transferₛ` | ≈ 630 | 能力明显超过使用量，见 0.2 |

### 0.2 废话集中在哪里

| 模式 | 行数 | 本质 |
|---|---|---|
| `Fin.cases` | ≈ 6 700 | 手搭赋值行、逐坐标证据、赋值相等 |
| `Rd_entry_d` | ≈ 16 900 | 映射的点层边，本身是数学，但周围的记账不是 |
| `input_/output_mem_of_pairMember` | 3 337 / 2 845 | 从点层边读回定义域、陪域 |
| `.1.1.2.2`（全定义性投影） | 1 462 | 取像点 |
| `.unique_l` / `kpair_injective_l` | 1 211 / 1 202 | 单值性、单射性配 `▸` |
| `Env M n` 字面量 | ≈ 2 450 | 与 `transferₛ` 内部的 `Values.toEnv` 重复 |
| `.newest (.bound …)` | ≈ 1 590 | 公式作为数据写进定理陈述 |
| `by simp -implicitDefEqProofs` | ≈ 1 020 | 公式闭合性侧条件 |
| `xxx_sat_l … ).mp/.mpr` 三明治 | ≈ 1 350 | 读法 → 传输 → 读法，单行 `transferₛ` 可替代 |
| `simp only [x_m, Formula.satisfies_conj_iff] at h` + `.2.2.2.2.1` | 2 007 + 6 752 | 宽公式没有具名读法 |
| `List.mem_cons_of_mem` 链 | ≈ 750 | 公式表成员证明 |
| `kp_pair_l (ZF.modelsKP …)` 内联 | ≈ 7 270 | 理论强度链的重复书写 |

### 0.3 几乎没人用的入口

`set!`、`class!`、`fo[`、`rs_reify`、`exposeₛ`、`balance?`、`derive_close`、`Vₘ(` 为 0；`setfn!` 2、`defₛ` 4–6、`slotsₛ` 11、`haveₛ` 14、`deriveₘ` 15、`deep_rfl` 17、`sentence!` 13。README 的首表却以它们为卖点。

原因（已核实）：

- `defₛ`、`haveₛ` 都是 2026-12-15 才引入，没有跟随迁移。
- `defₛ` 只覆盖普通 `def`，而带证据参数的命题定义几乎都走 `set_predicate`（≈ 4 000）和 `structure`（770），它要省的东西在定义里基本不存在。
- `haveₛ` 产出一个整体假设；但结论多是存在式，用户本来就要 `obtain_dep`；结论已知时 `balance` 更强。真正的目标规模只有约 1 600 处"带两个以上 `_` 的应用"。

### 0.4 一次已验证的实验

把 [CoverHull.lean](../SetTheory/InnerModel/DoddJensen/CoverHull.lean) 中 `dj_below_l` 的两段手写满足性传输换成

```lean
have wo := h.omega_l Z hw
have witness : Dj_below_d l w r a := by transferₛ from low via (h.sat_l Z hw mem)
...
have back : Dj_small_d k ω v y := by transferₛ from sm via (h.sat_l Z hw test)
```

在 stdin 缓冲中通过检查，删去了两个 `Env` 定义、两个 `Fin.cases` 证据向量和四次 `_sat_l … .newest (.bound 1) (.bound 2)` 读法。**相当一部分废话来自"没迁移"，而不是"做不到"。** 唯一需要手补的是 `h.omega_l Z hw`：`transferₛ` 目前只在局部上下文里找逐坐标证据，不会调用路径所有者的字段引理。

### 0.5 性能热点

112 处 `set_option maxHeartbeats` 中 77 处在 `Model/ZFC/Pure`，原因是对带类型一阶语法的 `change`/`rfl` 强迫展开 `satisfies`；其余集中在宽赋值（`Env N 47`、`Fin 19` 重排）和 `simp only` 展开宽公式。**热点不是 `balance`**，而是对语义的定义展开。这决定了下文的原则 P5。

---

## 1. 设计原则

以下原则是取舍依据。新增任何战术或记号前，先逐条核对。

**P1. 一个数学概念只有一个入口。**
定义命题用 `set_predicate`；构造对象用 `obtainₛ`/`letₛ`；满足性传输用 `transferₛ`；映射图追踪用 `chaseₛ`（新）。出现第二个入口时，要么并入，要么删除旧的。不留兼容层（用户规则 6）。

**P2. 战术只输出普通证明项。**
结果必须是可读的定理应用、`Exists.elim`、`Eq.ndrec`。不引入新公理，不引入不可计算实例（用户规则 13），不在战术内部制造数学假设。`?` 变体负责打印可重放的直接项。

**P3. 由证据驱动，而不是由搜索驱动。**
优先用局部证据建表、做自然连接与前向饱和；回溯只作最后手段，并有显式预算。预算耗尽时报告缺哪条证据，而不是静默失败。

**P4. 注册表靠属性，不靠硬编码名字。**
现在 [Transfer/Link.lean](Transfer/Link.lean) 在 `schemes` 里按常量名列出 `Smap_d`、`Spred_emb_d` 等链接头。新映射种类（`Spred_s0map_d`、`Spred_s1map_d`、`Lr_map_d`、`It_diagram_d`）只能通过修改战术源码接入，这是它们没被支持的根本原因。应改为 `@[transfer_link]`、`@[chase]` 这类属性，由数学模块在定理旁边登记。

**P5. 语义保持不透明。**
谓词以具名读法（`p_sat_l`）进出，战术从不展开 `Formula.satisfies`。宽公式要拆成具名子读法，而不是 `simp only [..._m, satisfies_conj_iff]`。这既是美观问题，也是性能问题（见 0.5）。

**P6. 记号优先于战术。**
赋值行、公式名、公式表成员这类"数据"，用记号或生成的常量解决，零搜索、零回溯，检查成本最低。

**P7. 定理陈述只出现名字。**
陈述里不出现 `⟨3, f_m .newest (.bound 1) (.bound 2), by simp …⟩` 这样的字面量；由 `set_predicate` 生成具名的闭合公式常量。

**P8. 迁移即删除。**
每个工作流都必须附带全库迁移。只交付入口而不迁移，等于新增一个死入口（参见 `defₛ`）。

---

## 2. 工作流（按收益 × 频率排序）

每个工作流都写明：动机、接口、实现位置、迁移目标、验收标准。

### W1. 让 `transferₛ` 真正接管满足性传输

**动机。** ≈ 1 350 处三明治与 ≈ 14 处 `Lr_map_d` 手写链，单行即可替代（0.4 已验证）。

**接口变化。**

1. **路径所有者的字段引理。** 逐坐标证据缺失时，`discharge` 先在局部索引找，再尝试路径所有者 `h` 的同命名空间引理 `h.<field>_l`，只接受实参全部能从上下文填齐的情形。例：`Lr_map_d.omega_l Z hw`。这只是查找范围的扩大，不产生新假设。
2. **属性化链接表。** 新增 `@[transfer_link]`，用法：
   ```lean
   attribute [transfer_link] smap_delta_l smap_source_l
   attribute [transfer_link] Spred_s0map_d.base_l Spred_s1map_d.source_up_l
   attribute [transfer_link] Lr_map_d.sat_l
   ```
   `schemes` 改为按路径事实的头常量查属性表；删除 [Link.lean](Transfer/Link.lean) 中按名字硬编码的分支。
3. **沿映射名传输。** 新写法 `transferₛ from h along [g, f]`：按图对象 `f`、`g`（模型元素，而非证明）在 `chaseₛ` 的箭头库中找各自的初等性证据，依次组合。这让"沿 `g ∘ f` 搬运"在源码里就写成 `along [g, f]`。依赖 W6 的箭头库，可晚于 1、2 交付。

**实现位置。** `Transfer/Link.lean`（属性表、字段引理查找），`Transfer/Base.lean`（属性声明）。预计净增 < 150 行，删除硬编码分支后可能更少。

**迁移目标。**

- [CorePullback.lean](../SetTheory/InnerModel/DoddJensen/CorePullback.lean) 等 14 处 `.sat_l Z hw` 手写链；
- [PredicateSigmaRange.lean](../SetTheory/InnerModel/Jensen/PredicateSigmaRange.lean) 中约 6 处 Δ₀ 模板，应全部变成与 [RankFixed.lean](../Model/SetTheory/Embedding/RankFixed.lean) 相同的一行 `transferₛ via f`；
- 正则 `\.mp(r)? \(\(.*sat_l.*\)\.mpr` 命中的约 110 处单行三明治，以及多行变体。

**验收。** 上述位置不再出现 `Env` 字面量与 `_sat_l … .mp/.mpr`；对应模块检查时间不增加。

### W2. 赋值行与逐坐标证据：`envₛ[…]` 与 `rowₛ`

**动机。** `Fin.cases` ≈ 6 700 行，其中赋值字面量 ≈ 1 600、作为实参的逐坐标证据 ≈ 3 000、`Fin.cases rfl` 链 ≈ 1 175、项归纳中的 `| bound i => exact Fin.cases …` 108 处。10 层嵌套的链（[NativePlay.lean](../SetTheory/LargeCardinal/Game/NativePlay.lean) 约 557 行）不可读。

**接口。**

```lean
envₛ[a, b, c]            -- Env M 3，free 部分取首值
envₛ[N | a, b, c]        -- 子模型 N 的赋值，自动打包 ⟨a, _⟩，成员证据由 rowₛ 规则提供
rowₛ                     -- 战术：关闭 ∀ i : Fin n, P i
```

- `envₛ` 是**纯记号**（P6），宽度 ≥ 3 时展开为 `List.get` 行，与 `transferₛ` 的 `Values.toEnv` 共用一个构造函数，保证与传输战术产生的项在语法上相同，避免 defeq 展开。
- `rowₛ` 对每一列实例化 `P i`，先查局部索引（复用 [Flow/Index.lean](Flow/Index.lean)），再试 `rfl`/`Eq.symm`，最后试路径所有者字段（同 W1.1）。产出项为平铺的 `Fin.cases`，motive 用 `let` 绑定，避免宽行反复推断。
- `balance` 遇到 `∀ i : Fin n, …` 前提时调用 `rowₛ` 作为钩子，而不是自己回溯。

**实现位置。** 抽出 [Transfer/Link.lean](Transfer/Link.lean) 中 `columnsProof`/`casesFn` 到新模块 `Tactic/Row.lean`，`Transfer` 与 `Balance` 都依赖它。抽出后 Link 变短，不要复制代码。

**验收。** `Fin.cases` 总行数下降一半以上；`Fin.elim0` 尾巴基本消失；`IterationStep.lean` 的 `maxHeartbeats` 可以撤掉或降低。

### W3. 公式名代替公式字面量

**动机。** `.newest (.bound …)` ≈ 1 590、`simp -implicitDefEqProofs` ≈ 1 020、`p_m_freeClosed _ _ _ rfl rfl rfl` ≈ 636、`List.mem_cons_of_mem` ≈ 750。

**接口。**

1. `set_predicate` 默认额外生成闭合常量 `p_lr : Lr_formula`（以及一般的 `p_closed : ClosedFormula …`），正文为 `⟨n, p_m (.bound 0) … (.bound (n-1)), p_m_freeClosed …⟩`。[ClosedFormula.lean](../SetTheory/Definitional/ClosedFormula.lean) 的 `ClosedFormula.of_open` 已有自动闭合参数，`Lr_formula` 应直接定义在它之上，而不是重新打包 Σ 类型。
2. 定理陈述写 `(mem : dj_below_lr ∈ Φ)`。
3. 新战术 `mem_listₛ` 关闭 `x ∈ [a, b, c, …]` 和 `x ∈ L₁ ++ L₂`，以常量名比较为主，不做 `decide`。

**迁移目标。** LevyReflection 与 DoddJensen 中全部 `Lr_formula` 字面量；`fixed-depth bound` 形式目前只有 149/3958 处 `set_predicate` 使用，应成为默认，旧的显式 `bound` 关键字随之删除。

**验收。** 定理陈述中不再出现 `.newest (.bound`；`simp -implicitDefEqProofs` 只留在公式基础层。

### W4. 宽公式的具名读法

**动机。** 2 007 处 `simp only [x_m, Formula.satisfies_conj_iff, …] at h` 加 6 752 处深投影 `.2.2.2.2.1`，集中在 LargeCardinal/Game、Demand、Pmax。这也是 Pure 以外最主要的心跳来源（P5）。

**接口。** `set_predicate` 支持记录式正文：

```lean
set_predicate Tg_tables_d / tg_tables_m (…) in M using k :=
  record
    order  : ⟪…⟫
    moves  : ⟪…⟫
    result : ⟪…⟫
```

生成一个 `structure Tg_tables_d` 及其字段读法 `tg_tables_sat_l`。下游写 `h.moves`，而不是 `(by simp only [...] at h; exact h.2.1)`。`obtain_dep ⟨order, moves, result⟩ := h` 自然可用。

**验收。** 目标目录中 `simp only [… satisfies_conj_iff` 与四层以上数字投影减半。

### W5. 理论上下文头部

**动机。** `"I" => kp_pair_l (ZF.modelsKP hZF)` ×1 151、`"k" => ZF.modelsKP Z` ×692 等，同一个三行头部在约 1 500 个 section 中复制；section 之外的陈述内联整条链 ≈ 7 270 处。

**接口。** 一个命令展开为现有的 `variable` + `local_alias`，不引入类型类实例（用户规则 13）：

```lean
theory_context (C : M.Models ZFC)        -- 生成 Z、k、I 三个局部别名
theory_context (hZF : M.Models ZF)       -- 生成 k、I
```

同时让 `theoremₛ` 在 section 外的陈述中也能解析这些别名（`Slots` 已经知道 `Models ZF/KP` 的角色，见 `Slots.theory`）。

**验收。** `local_alias` 行数下降 2/3；陈述中的 `kp_pair_l (ZF.modelsKP (ZFC.models_zf_l …))` 消失。

### W6. 映射交换图战术 `chaseₛ`

单独成章，见第 3 节。这是本文新增的最大一块，也是内模型、大基数和 Pmax 目录行数下降的主要来源。

### W7. 修剪入口

按 P1、P8 对 0.3 中的入口做二选一：

| 入口 | 建议 |
|---|---|
| `set!`、`class!`、`sentence!` | 与 `set_predicate` 共用 `setFormula` 语法；删除前两者，`sentence!` 的 13 处迁到 `set_predicate` 的零元形式后删除 |
| `fo[`、`rs_reify`、`Vₘ(`、`derive_close`、`balance?` | 0 使用，删除，同时从 README 移除 |
| `exposeₛ` | 0 使用；其能力"指定存在见证"应并入 `set_predicate` 的正文语法，然后删除 |
| `defₛ` / `defₛ?` | 把参数复用能力并入 `set_predicate` 与 `structure`（这才是命题定义的主路），现有 4–6 处改回普通 `def`，删除 `defₛ` |
| `haveₛ` / `fillₛ` | 保留，但只在 `haveₛ?` 跑过全库、确认能缩短源码的位置迁移（约 1 600 处候选）；若迁移后仍少于 200 处，删除并把 `via [h]` 的能力并入 `balance` |
| `slotsₛ`、`deriveₘ`、`deep_rfl`、`setfn!` | 各自所在领域本就小，保留，但不在 README 首表推荐 |

[Witness/Construction.lean](Witness/Construction.lean)（≈ 1 700）、[Slots.lean](Slots.lean)（≈ 1 670）、[Balance.lean](Balance.lean)（≈ 1 470）接近 2 000 行上限。任何扩展前先拆分：Construction 按"载体解析 / 侧条件 / 映射"拆三块；Slots 按"登记 / 推断 / 建议"拆三块。

### W8. 性能

1. **Model/ZFC/Pure**：把 `change` 成展开语义的写法换成具名的 `*_correct` 改写定理；把 `templateEnv`、`.cons` 向量封在不可约定义之后，只通过 simp 引理访问。目标是撤掉这里的 77 处 `maxHeartbeats`。
2. **宽行**：W2 的 `let` motive 与 `List.get` 行。
3. **战术预算**：所有搜索型战术（`balance`、`chaseₛ`、`transferₛ`）必须暴露 `maxSteps` 选项，并在失败信息中打印已用步数，便于定位慢证明。
4. 单模块检查超过一分钟即视为缺陷（用户规则），优先修战术，其次修证明。

---

## 3. `chaseₛ`：内模型映射与交换图

### 3.1 要解决的问题

全库的映射以**图对象**表示：`Rd_entry_d x y j` 表示 `j(x) = y`（[Rudimentary/Construction.lean](../SetTheory/InnerModel/Rudimentary/Construction.lean)），等价于 `M.PairMember (kp_pair_l k) x y j`，两种写法混用。在此之上有：

| 箭头种类 | 定义 | 含义 |
|---|---|---|
| `Smap_d I ω c d X Y j` | [PredicateTrace.lean](../Model/SetTheory/Embedding/PredicateTrace.lean) | 单射加满足性等价，完整初等嵌入 |
| `Spred_s0map_d` / `Spred_s1map_d` | Jensen/PredicateSigmaSyntax.lean | Δ₀ / Σ₁ 初等映射 |
| `Lr_map_d k ω B j Φ` | LevyReflection/SmallModel.lean | 反射壳的逆坍塌，传输 Φ 中公式 |
| `It_map_d G i j f` + `It_diagram_d` | [AttemptMember.lean](../SetTheory/LargeCardinal/Iteration/AttemptMember.lean) | 迭代图：箭头表、`elementary`、`identity`、`comp` |
| `It_comp_d f g h` | 同上 | 图层面的复合方程 `h(x,z) ↔ ∃ y, f(x,y) ∧ g(y,z)` |
| `Dj_copy_square_d j i₀ i q` | [MeasureCopyEmbedding.lean](../SetTheory/InnerModel/DoddJensen/MeasureCopyEmbedding.lean) | 交换方块 |
| `Dj_lim_copy_d` | DoddJensen/MeasureLimitCopyRaw.lean | 两个迭代图之间的自然变换 |

交换图证明里的数学通常是一两句话，其余全是同一套记账：

- 用十个位置实参实例化 `diag.elementary`；
- 用 `.1.1.2.2 x hx` 取像点；
- 用 `.1.1.1.2`（单值）、`.1.2`（单射）配 `▸` 辨认点；
- 用 `input_/output_mem_of_pairMember` 读回定义域、陪域；
- 用 `(spec x z).mp/.mpr` 拆合复合方程；
- 用 `Fn0_d.ext_l` 证明两张图相等。

**LargeCardinal/Iteration（约 1.9 万行）中 `balance` 的使用次数为 0。** 现有战术在这里完全帮不上忙：`balance` 不把复合当作闭包规则，也不能凭全定义性发明中间点；`⟪g ∘ f⟫` 只造复合图，不证交换。

### 3.2 典型例子：[OrderRows.lean](../SetTheory/Pmax/Condition/OrderRows.lean) 的 `co_strength_edge_factor_l`

现状（第 196–214 行）：

```lean
  have gm := diag.elementary i j g a X U d Y V ig ia jd old new
  have fm := diag.elementary i l f a X U b W S if₀ ia lb old last
  have hm := diag.elementary j l h d Y V b W S jh jd lb new last
  intro x y; constructor
  · intro xy
    obtain_dep ⟨z,zW,yz⟩ := hm.1.1.2.2 y (gm.1.1.output_mem_of_pairMember xy)
    exact ⟨z,zW,diag.comp i j l g h f ig jh if₀ x y z xy yz,yz⟩
  · rintro ⟨z,_,xz,yz⟩
    obtain_dep ⟨v,vY,xv⟩ := gm.1.1.2.2 x (fm.1.1.input_mem_of_pairMember xz)
    obtain_dep ⟨w,_,vw⟩ := hm.1.1.2.2 v vY
    have eq := fm.1.1.1.2 x w z (diag.comp i j l g h f ig jh if₀ x v w xv vw) xz
    exact (hm.1.2 v y z (eq ▸ vw) yz) ▸ xv
```

数学内容："`h ∘ g = f` 且 `h` 单射，所以 `g(x) = y` 当且仅当 `f(x) = h(y)`。"

目标写法：

```lean
  chaseₛ [diag]
```

推理轨迹（`chaseₛ` 自动完成）：

- 正向：由 `g(x)=y` 得 `y ∈ Y`；`h` 在 `y` 全定义，取 `z := h(y)`；`diag.comp` 给出 `f(x)=z`。
- 反向：由 `f(x)=z` 得 `x ∈ X`；取 `v := g(x)`，再取 `w := h(v)`；`diag.comp` 给出 `f(x)=w`；`f` 单值，故 `w ≈ z`；`h` 单射且 `h(v)=z=h(y)`，故 `v ≈ y`；于是 `g(x)=y`。

### 3.3 数学模型：带等词与存在规则的 chase

名字取自数据库理论中的 chase 算法，这正好是我们要的东西：在有限个点上，用三类规则做前向饱和。

- **Horn 规则（TGD 无存在）**：`R x y f → R y z g → R x z h`。来源有 `diag.comp`、`cone.commute`、`h.square`、`Dj_copy_square_d` 展开后的形式、局部假设 `∀ x y z, …`、复合方程 `It_comp_d` 的 `←` 方向。
- **存在规则（TGD）**：`x ∈ X → ∃ y, y ∈ Y ∧ R x y j`（全定义性），以及复合方程的 `→` 方向 `R x z h → ∃ y, R x y f ∧ R y z g`。
- **等词规则（EGD）**：`R x y j → R x y' j → y = y'`（单值）、`R x y j → R x' y j → x = x'`（单射）、`R x y f → x = y`（`diag.identity`）、`kpair_injective_l`、`smdl_unique_l`（编码决定模型）、`map_unique_l`（同一对指标只有一根箭头）。

另有一类**读回规则**：`R x y j → x ∈ X`、`R x y j → y ∈ Y`。

采用**受限 chase**：存在规则只在当前库中（模等价类）找不到见证时才触发，新点的生成深度有上限，默认 3。交换图通常只有 3–6 根箭头，饱和规模很小。

### 3.4 箭头库：节点、边、规则来自哪里

`chaseₛ` 开始时建立一个箭头库：

1. **箭头事实**：局部上下文中所有头常量带 `@[chase arrow]` 登记的事实。登记引理负责把箭头翻译成三条基本信息：定义域、陪域、"全定义 / 单值 / 单射"。例如：
   ```lean
   @[chase arrow] theorem Smap_d.fn_l  (h : Smap_d I ω c d X Y j) : M.IsSetInjectionFromTo I j X Y := h.1
   @[chase arrow] theorem Lr_map_d.fn_l (h : Lr_map_d k ω B j Φ) : …
   @[chase arrow] theorem Spred_s0map_d.fn_l (h : Spred_s0map_d …) : … := h.inject
   ```
   `IsSetFunctionFromTo` / `IsSetInjectionFromTo` 本身也用 `@[chase total]`、`@[chase single]`、`@[chase inj]`、`@[chase dom]`、`@[chase cod]` 登记它们的投影，**取代**散落各处的 `.1.1.2.2`、`.1.1.1.2`、`.1.2`、`input_mem_of_pairMember`。
2. **结构字段即规则**：`chaseₛ [diag]` 把结构 `diag` 的每个 Prop 字段当作规则读入。`diag.elementary` 是一条"前提全为原子"的 Horn 规则，其结论 `Smap_d …` 又是箭头事实。于是只要上下文里有 `It_map_d G i j g`、`Rd_entry_d i a Q`、`Smdl_d I a X U` 等事实，`g` 的初等性就自动实例化，**不再需要手写十个位置实参**。
3. **列表中的项**：`chaseₛ [cone.commute, h.square i ξ j, comp₀.2]` 中的每一项按其类型分类为 Horn、存在或等词规则。
4. **点层边**：上下文中所有 `Rd_entry_d x y j` 与 `PairMember I x y j`。两种写法在入库时按 `@[chase edge]` 登记的等价定理归一为一种，出库时再按目标的写法还原。若这条桥定理尚不存在，补上它，并顺带把两种写法的全库混用收敛为一种（P1）。

匹配全部复用 [Flow/Index.lean](Flow/Index.lean) 的 `fit` 与按谓词、固定参数建表的索引，不另写一套合一。

### 3.5 目标形状

| 目标 | 处理 |
|---|---|
| `R a b h` | 饱和后在 `a`、`b` 的等价类中查边 |
| `∀ …, P → Q`、`↔` | 引入、拆方向，每支独立饱和 |
| `∃ z, z ∈ W ∧ R x z f ∧ R y z h` | 饱和后做合取查询，用 Flow 的自然连接取见证 |
| 存在式前提 | 入库时打开，见证成为新点（与 `balance via` 相同的语义） |
| `It_comp_d f g h`、`Dj_copy_square_d …` 等具名谓词 | 用 `@[chase intro]` 登记的引入定理反向展开为上面几种形状；`set_predicate` 定义可直接用其读法展开到 `∀` 形式 |
| `f = g`（两张图） | 用 `@[chase ext]` 登记的外延定理（`Fn0_d.ext_l`、`eq_of_same_members`）反向，转为逐点追踪 |
| `Smap_d … f` 等箭头 | 交给第二层：用 `@[chase compose]`（`smap_comp_l`、`smap_comp_kp_l`、`it_comp_elementary_l`）、`@[chase factor]`（`smap_factor_l`、`Dj_factor_d.elementary_l`）反向；它们要求的交换三角形由点层 chase 关闭 |

### 3.6 证明重建

- 每个事实携带自己的证明项；新点来自 `Exists.elim`（目标是 Prop，可以直接消去）；等价类记录 `Eq` 证明，最终用 `Eq.ndrec` 搬运，等价于手写的 `▸`。
- 共用子项用 `let_fun` 绑定，避免指数增长。
- 只输出普通项（P2）。`chaseₛ?` 打印一段可重放的 `obtain_dep` + `exact` 脚本，供审稿与调试。
- 失败时打印：已入库的箭头、未能实例化的规则及其缺失的前提、生成深度。这样"缺一条 `Smdl_d`"会被直接指出，而不是笼统的失败。

### 3.7 速度保证

- 点层规则只看原子谓词，不展开任何定义；`set_predicate` 谓词作为不透明原子（P5）。
- 存在规则只对"与目标相关的箭头"触发：先在箭头图上从目标的源点到汇点做一次可达性分析，只给路径上的箭头生成像点。
- 等词用并查集，每次合并后增量地重跑受影响的规则。
- 选项 `chase.maxDepth`（默认 3）、`chase.maxPoints`（默认 64）、`chase.maxSteps`（默认 2048）。
- 交换图通常只有 3–6 根箭头，以上预算下饱和应在毫秒级。若某个用例需要调大预算，说明规则登记不当，应先查登记。

### 3.8 与其他战术的分工

- `balance`：已知目标、组合若干引理的通用收尾。追图引擎（`Chase/Prove.lean`）已下沉为 `balance` 的点层后端：仅在 `balance` 配平失败时自动回退，成功路径零额外开销。`balance via` 内部探测不触发回退，避免搜索期误展开语义。
- `chaseₛ`：仅用于实际消费了映射证据或映射规律的交换图、复合、因子分解与外延目标；非映射目标会报错并提示改用 `balance`，有限行目标请用 `rowₛ`。已标为 `chase_factor` 的定理可直接写成 `chaseₛ [smap_factor_l, law]`。
- `transferₛ`：公式沿映射搬运。`chaseₛ` 的箭头库为 `transferₛ along [g, f]` 提供路径（W1.3）：沿多根箭头搬运时，`transferₛ` 向箭头库要每根箭头的初等性证据，以及它们的复合。
- `obtainₛ ⟪g ∘ f⟫`：构造复合图。构造出的规格 `spec` 在 `chaseₛ [spec]` 中自动成为复合方程。

### 3.9 示例

**两张图相等**（[Range.lean](../Model/SetTheory/Embedding/Range.lean) 第 122–130 行）：

```lean
  obtain_dep ⟨i', hi', cs⟩ := smap_comp_l I hZF hf elem
  have eq : i' = i := by chaseₛ [cs, spec, comm]
  exact eq ▸ hi'
```

`@[chase ext]` 把 `i' = i` 转为逐点目标；对 `x ∈ X`，取 `E := f(x)`、`z := i(x)`、`y := g(E)`，`comm` 给出所需的边，`cs` 与 `spec` 的 `←` 方向组装出 `i'(x) = z`。

**方块粘接**（[MeasureHistoryCopy.lean](../SetTheory/InnerModel/DoddJensen/MeasureHistoryCopy.lean) 第 174–188 行）：

```lean
  have leg i j p q (ij) (ip) (iq) : Dj_copy_square_d j p q f := by
    chaseₛ [h.square, tip, s'.relation.comp_graph_l, t'.relation.comp_graph_l, gs₀, gs]
```

`Dj_copy_square_d` 由读法展开为 `∀ x y z w, …`；两个复合方程的 `→` 方向给出中间点；旧方块 `h.square` 与新方块 `tip` 是 Horn 规则。

**第二层：中间映射的初等性**（[CoverElementary.lean](../SetTheory/InnerModel/DoddJensen/CoverElementary.lean) 中 `Dj_factor_d.elementary_l` 一类）：

```lean
  chaseₛ [smap_factor_l]
```

`smap_factor_l` 要求的交换三角形 `∀ x y z, f(x,y) → j(y,z) → g(x,z)` 由点层关闭。

### 3.10 第一版不做的事

- **析取表**：[LimitDiagram.lean](../SetTheory/LargeCardinal/Iteration/LimitDiagram.lean) 第 302–314 行，对新箭头表 `gs` 做 `Or` 分情况，并排除不可能的指标情形。这需要带分支的 chase。第二版提供 `chaseₛ (cases [gs])`，每支独立饱和，不可能分支由序关系规则（`h.order.bound`）推出矛盾。
- **序数与临界点推理**（`ordinal_le_l`、`natural_l`、`fixed_l`）：先作为可选的 `@[chase]` Horn 规则登记，不做专门的序推理。

### 3.11 实现计划

| 模块 | 内容 | 预计行数 |
|---|---|---|
| `Tactic/Chase/Attr.lean` | `@[chase arrow/total/single/inj/dom/cod/edge/intro/ext/compose/factor]` 属性与规则分类 | 150 |
| `Tactic/Chase/Engine.lean` | 箭头库、受限 chase、并查集、证明重建 | 600 |
| `Tactic/Chase.lean` | 目标分派、`chaseₛ` / `chaseₛ?` 语法、失败诊断 | 250 |
| 数学模块登记 | 在 `Smap_d`、`Spred_s*map_d`、`Lr_map_d`、`It_diagram_d`、`IsSetFunctionFromTo` 等定义旁加属性 | 每处数行 |

**交付顺序。** 遵循"先做最难的部分"（用户规则 16）：

1. 先让引擎在 3.2 的 `co_strength_edge_factor_l` 上跑通。这个例子同时用到存在规则、单值和单射三种等词规则，以及结构字段实例化。
2. 然后是 3.9 的图相等（外延）与方块粘接（展开具名谓词）。
3. 最后是第二层箭头规则。
4. 每步都直接迁移对应目录，不留示例文件；`smoke` 只作临时测试（用户规则 7）。

**迁移目标，按预期收益排序。**

1. LargeCardinal/Iteration：中 `balance` 为 0，全是手写图追踪。
2. DoddJensen 的 Cover*、Measure*。
3. Pmax/Closure 与 Pmax/Condition。
4. Model/SetTheory/Embedding。

**验收。**

- 3.2、3.9 的三个例子都变成一行；
- 目标目录中 `.1.1.2.2`、`input_/output_mem_of_pairMember`、`.unique_l … ▸` 的行数减半；
- 这些目录的模块检查时间不增加。

---

## 4. 证明写法规范

以下是迁移时的目标风格，也是审稿时的判断标准。

1. **一步一句话。** 每行对应论文里的一个推理步骤。`obtain_dep` 取见证、`chaseₛ` 追图、`transferₛ` 搬公式、`balance` 收尾。
2. **不手搭赋值。** 出现 `Env M n` 字面量或 `Fin.cases` 证据向量，即视为应由 `transferₛ`、`envₛ`、`rowₛ` 替代。
3. **不写数字投影链。** 三层以上的 `.1.2.1` 说明缺具名字段或具名读法（W4）；映射的投影由 `chaseₛ` 吸收。
4. **不在陈述里写公式字面量**（P7）。
5. **见证和证据就近命名。** 名字短，用单个符号（用户规则 10），但要能看出角色：`xy : Rd_entry_d x y g` 优于 `h₁₇`。
6. **`have` 只用于后文会用到两次以上的事实。** 只用一次的直接内联进最终的战术调用。
7. **不为迁移写桥接 helper。** 若需要新引理，它必须是一条在别处也会被调用的数学事实（用户规则 9）。

---

## 5. 迁移协议

1. **一次一个工作流、一个目录。** 改动按目录分批，每批的工作区增量相对上次提交不超过 3 000 行（用户规则）。超过即停下来说明原因。
2. **只构建受影响的模块。** 用 `lake build <Module>`（不是 `lake env`），输出重定向到临时日志，只回传退出码与关键诊断（用户输出规则）。
3. **先战术，后迁移，最后删除。** 战术入口与它的全库迁移属于同一批交付；被取代的旧写法当批删除，不留兼容层。
4. **计时。** 迁移前后记录被改模块的检查时间。只要有一个变慢超过 20%，就先修战术。
5. **不提交。** 未经用户允许不做 git 提交。
6. **报告。** 每批报告净行数变化、各模式计数变化（用第 0 节的同一组正则）、检查时间变化，以及失败的位置与原因。

---

## 6. 总体验收指标

以第 0 节为基线。全部工作流完成后应达到：

| 指标 | 基线 | 目标 |
|---|---|---|
| `Fin.cases` | ≈ 6 700 | < 2 000 |
| `Env M n` 字面量 | ≈ 2 450 | < 300 |
| `.newest (.bound` | ≈ 1 590 | < 200（仅公式基础层） |
| `_sat_l … ).mp/.mpr` | ≈ 1 350 | < 150 |
| `.1.1.2.2` + `input_/output_mem_of_pairMember` | ≈ 7 600 | < 2 500 |
| `local_alias` | ≈ 7 200 | < 2 500 |
| `maxHeartbeats` 覆盖 | 112 | < 20 |
| 0 使用的公开入口 | 8 | 0 |
| 全库净行数 | — | 显著下降，每批报告 |

指标的意义在于方向。若某项为了达标需要引入难看的写法或变慢的战术，就以第 1 节的原则为准，而不是以数字为准。
