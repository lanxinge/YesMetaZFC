# 第 VI 卷：10 层严格无环编译级 / 零 `sorry` Lean 4 战术代码总图谱

> **阅读提示**　本文保留设计阶段的模块名和 Lean 代码草稿。未附源码链接的模块名可能只出现在方案中。构建只检查仓库中的 `.lean` 文件。实际已编译的 [AD 与 AD⁺ + DC 推导](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) 可从 `wd_ub_lar_ad_d` 和 `wd_ub_lar_ad_plus_dc_d` 开始核对。

> **关联总纲**：[LAR_AD.md](LAR_AD.md) · **姊妹卷**：[第 II 卷（类型博弈与查询树）](LAR_AD_TYPE_GAME.md) · [第 III 卷（吸收与树秩压缩）](LAR_AD_ABSORPTION.md) · [第 IV 卷（泛 Baire 与相对内模型）](LAR_AD_RELATIVE.md) · [第 V 卷（底层结构与 Remark 4.4）](LAR_AD_REMARK44.md)
> **工程与数学准则**：
> 1. **严格 10 层单向 `import` DAG（零循环依赖）**：按 `Layer 0 → Layer 9` 拓扑编译序逐层展开；`UniversallyBaire.lean`（Layer 2）**零 `Collapse/*` 依赖、零 `LargeCardinal/*` 依赖**，且严禁挂载入 `SetTheory/Descriptive.lean` 根入口。
> 2. **零外部良基、零标准 $\omega$、最弱公理前提**：全链路不出现任何 `WellFounded M.mem`、`Acc M.mem κ` 或 `Omega_std_d ω`；局部引理严格剥离至 `Extensional M` / `KP` / `KPi` / `ZF` / `ZFC` 理论最弱前提。
> 3. **实证 `-914` 行旧代码净裁撤清单**（全仓零破坏核验完毕）：
>    - [`SetTruthReals.lean`](../YesMetaZFC/Model/SetTheory/Truth/SetTruthReals.lean)：删 `L5–7` 与 `L323–579`（**`-260` 行**）；
>    - [`PayoffQuerySound.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean)：删 `L257–517`、`L520–717` 与 `L783–974` 旧非传递商坍缩/二值解码层（净减 **`-493` 行**）；
>    - [`ProductQueryTop.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean)：删 `L602–662` 与 `L715–747` 零调用 `Dm_prefix_d / minimum_prefix_l / counterexample_l`（**`-122` 行**，全文件净减 `~ -30` 行）；
>    - [`QueryHull.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean)：删二值解码步骤（**`-25` 行**）；
>    - [`QueryAttempt.lean`](../YesMetaZFC/Model/Forcing/Order/QueryAttempt.lean)：删 `L5` 与 `L322–334` 孤立未用 `qs_cover_l`（**`-14` 行**，使 `Model/Forcing/Order/*` 与 `InnerModel/Relative/*` 彻底解耦！）。

---

## Layer 0：树投影与双树覆盖基石下沉（[`TreeTail.lean`](../YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean) & [`CheckPool.lean`](../YesMetaZFC/Model/Forcing/Ground/CheckPool.lean)）

### 0.1 [`Descriptive/Tree/TreeTail.lean`](../YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean)（顶部 `+1` 行无环导入，末尾 `+28` 行单态 `ProjectionCover` 节）

同步从 [`ShiftedProjection.lean:512-520`](../YesMetaZFC/SetTheory/LargeCardinal/Game/ShiftedProjection.lean#L512-L520) 与 [`TwinTreeSyntax.lean:22-31,227-231`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean#L22-L31) 移除原重复定义（下游已全部 `open ... Descriptive`，零名称解析断裂）。

```lean
-- 顶部第 2 行新增无环叶子导入：
import YesMetaZFC.SetTheory.FunctionSpaceAlgebra

-- 文件末尾（L621 之后）独立单态 section（避开上文 `{𝒞 : OrderedPairConvention}` 多态污染）：
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

section ProjectionCover
variable (I : kpair_convention_l.Interpretation M)

/-- 二坐标树体的第一投影，分支和第一坐标均为所在模型的实际函数图。 -/
set_predicate Tp_projection_d / tp_projection_m (ω A Y F T x) in M using I :=
  ⟪∃ q, Formula.satisfies_isFunctionFromTo_iff(q, ω, Y) ∧ Branch_d(F, T, q) ∧
    Formula.satisfies_isLeftFunctionProjection_iff(x, q, ω, A)⟫

@[simp] theoremₛ tp_projection_closed_l {d} (ω A Y F T x : Term d)
    (hw : ω.freeSupport = []) (ha : A.freeSupport = []) (hy : Y.freeSupport = [])
    (hf : F.freeSupport = []) (ht : T.freeSupport = []) (hx : x.freeSupport = []) :
    (tp_projection_m ω A Y F T x).FreeClosed :=
  tp_projection_m_freeClosed ω A Y F T x hw ha hy hf ht hx

/-- 双树第一投影在函数空间 `ω → A` 上的穷尽覆盖。 -/
set_predicate Td_cover_d / td_cover_m (ω A Y F T Z G S) in M using I :=
  ⟪∀ x, Formula.satisfies_isFunctionFromTo_iff(x, ω, A) →
    tp_projection_sat_l(ω, A, Y, F, T, x) ∨ tp_projection_sat_l(ω, A, Z, G, S, x)⟫

end ProjectionCover

noncomputable def td_cover0_m : Formula 1 8 :=
  td_cover_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)

@[simp] theoremₛ td_cover0_closed_l : td_cover0_m.FreeClosed :=
  td_cover_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

end YesMetaZFC.SetTheory.Descriptive
```

### 0.2 [`Model/Forcing/Truth/ClosedTruth.lean`](../YesMetaZFC/Model/Forcing/Truth/ClosedTruth.lean)（末尾 `+9` 行纯 `ZF` 检查名基准重标 `forces_check_retag_l`，零新 `import`！）

```lean
/-- 纯 ZF 检查名基准条件重标：将条件 b 处的检查名力迫直接沿 q ≤ b 切换为以 q 为基准标签的检查名力迫。 -/
theoremₛ forces_check_retag_l (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    {a n} (φ : Formula a n) (hφ : φ.FreeClosed) (v : Fin n → M.Domain) (ρ η : Env M n)
    {b q} (hb : M.mem b B)
    (hρ : ∀ i, Check_d M b (v i) (ρ.bound i)) (hη : ∀ i, Check_d M q (v i) (η.bound i))
    (hq : Below_d M B R z q b) (force : Forces_d M B R z φ ρ b) :
    Forces_d M B R z φ η q :=
  (check_forces_bases_l O hZF φ hφ v ρ η hb hq.1 hρ hη hq (below_refl_l O hq.1 hq.2.1).2.2).mp
    ((forces_closed_regular_l O hZF φ hφ ρ
      (fun i => check_name_l M (check_range_l M hZF) hb (hρ i))).1 b q hb hq force)
```

---

## Layer 1：相对内模型 $L(A, \mathbb{R})$ 种子分类、4 层 `Hp_d`、20 槽传递见证矩阵与无 pass Lipschitz / $\Theta$ 汇流

### 1.1 [`InnerModel/Relative/TruthSyntax.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean) — 二元传递种子 `Lar_tc_d`、纯 `KP` 完全分类定理 `lar_seed_subsets_l`（零 `sorry`！）与传递见证 `Dr_lar_truth_d`

```lean
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 包含谓词 A 与实数族 B 的最小传递容器 S₁ = TC({A, B})。 -/
set_predicate Lar_tc_d / lar_tc_m (A B S) in M :=
  ⟪Formula.satisfies_isTransitive_iff(S) ∧ A ∈ S ∧ B ∈ S ∧
    ∀ T, Formula.satisfies_isTransitive_iff(T) → A ∈ T → B ∈ T → S ⊆ T⟫

theoremₛ lar_tc_unique_l (hE : Extensional M) {A B S T : M.Domain}
    (h : Lar_tc_d A B S) (k : Lar_tc_d A B T) : S = T :=
  hE.eq_of_same_members S T fun y =>
    ⟨h.2.2.2 T k.1 k.2.1 k.2.2.1 y, k.2.2.2 S h.1 h.2.1 h.2.2.1 y⟩

/-- 命题 2.1(1)：当 A ⊆ B 时，TC({A, B}) = TC({B}) ∪ {A}；不消费任何集合论公理。 -/
theoremₛ lar_tc_union_l {A B S₀ S₁ : M.Domain} (subA : M.MemberSubset A B)
    (tc₀ : Tc_d B S₀) (un : ∀ x, M.mem x S₁ ↔ M.mem x S₀ ∨ x = A) :
    Lar_tc_d A B S₁ := by
  refine ⟨?_, (un A).mpr (Or.inr rfl), (un B).mpr (Or.inl tc₀.2.1), ?_⟩
  · intro x hx y hy
    apply (un y).mpr; apply Or.inl
    rcases (un x).mp hx with hx₀ | rfl
    · exact tc₀.1 x hx₀ y hy
    · exact tc₀.1 B tc₀.2.1 y (subA y hy)
  · intro T hT hAT hBT x hx
    rcases (un x).mp hx with hx₀ | rfl
    · exact tc₀.2.2 T hT hBT x hx₀
    · exact hAT

/-- 命题 2.1(2)：当 A = ∅ 时，TC({∅, B}) 与 TC({B}) 字面等价，零兼容层统一 L(ℝ)！ -/
theoremₛ lar_tc_empty_iff_l (hE : Extensional M) {ω A B S : M.Domain}
    (hw : M.IsOmega ω) (reals : ∀ x, M.mem x B → Fn0_d ω ω x)
    (ne : ∃ x, M.mem x B) (emptyA : ∀ u, ¬ M.mem u A) :
    Lar_tc_d A B S ↔ Tc_d B S := by
  have hAω : M.mem A ω := hw.empty_mem_l hE emptyA
  have in_trans {T} (hT : M.TransitiveSet T) (hBT : M.mem B T) : M.mem A T := by
    obtain ⟨r, hr⟩ := ne
    obtain ⟨y, _, p, pair, pr⟩ := (reals r hr).2.1 A hAω
    obtain ⟨v, vp, Av⟩ := (kpair_union_l M pair A).mpr (Or.inl rfl)
    exact hT v (hT p (hT r (hT B hBT r hr) p pr) v vp) A Av
  exact ⟨fun h => ⟨h.1, h.2.2.1, fun T hT hBT => h.2.2.2 T hT (in_trans hT hBT) hBT⟩,
    fun k => ⟨k.1, in_trans k.1 k.2.1, k.2.1, fun T hT _ hBT => k.2.2 T hT hBT⟩⟩

/-- 纯 Δ₀ 一层种子成员检验谓词 Rf_lar_seed0_d。 -/
set_predicate Rf_lar_seed0_d / rf_lar_seed0_m (ω A B S) in M :=
  ⟪∀ x, x ∈ S ↔ Formula.satisfies_extensionalEq_iff_eq(x, A) ∨
    Formula.satisfies_extensionalEq_iff_eq(x, B) ∨ x ∈ B ∨
    (∃ r ∈ B, x ∈ r) ∨ (∃ r ∈ B, ∃ p ∈ r, x ∈ p) ∨ x ∈ ω⟫

/-- 纯 KP 辅助 1：任何至多二元无序对都不可能是 ω → ω 函数图。 -/
theoremₛ lar_not_fn0_pair_l (hKP : M.Models KP) {ω P u v : M.Domain}
    (hw : M.IsOmega ω) (hP : Pair_d M P u v) : ¬ Fn0_d ω ω P := by
  intro hf
  obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
  obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
  obtain ⟨z₂, hz₂, hz₂ω⟩ := hw.1.2 z₁ hz₁ω
  have hz₀₁ : z₀ ≠ z₁ := fun e => hz₀ z₀ (e ▸ hz₁.predecessor_mem)
  have hz₀₂ : z₀ ≠ z₂ := fun e => hz₀ z₁ (e ▸ hz₂.predecessor_mem)
  have hz₁₂ : z₁ ≠ z₂ := fun e => KP.mem_irrefl_d hKP z₁ (e ▸ hz₂.predecessor_mem)
  obtain ⟨_, _, q₀, hq₀, hq₀P⟩ := hf.2.1 z₀ hz₀ω
  obtain ⟨_, _, q₁, hq₁, hq₁P⟩ := hf.2.1 z₁ hz₁ω
  obtain ⟨_, _, q₂, hq₂, hq₂P⟩ := hf.2.1 z₂ hz₂ω
  have hq₀₁ : q₀ ≠ q₁ := fun e => hz₀₁ (kpair_injective_l M hq₀ (e ▸ hq₁)).1
  have hq₀₂ : q₀ ≠ q₂ := fun e => hz₀₂ (kpair_injective_l M hq₀ (e ▸ hq₂)).1
  have hq₁₂ : q₁ ≠ q₂ := fun e => hz₁₂ (kpair_injective_l M hq₁ (e ▸ hq₂)).1
  rcases (hP q₀).mp hq₀P with e₀ | e₀ <;>
    rcases (hP q₁).mp hq₁P with e₁ | e₁ <;>
    rcases (hP q₂).mp hq₂P with e₂ | e₂
  · exact hq₀₁ (e₀.trans e₁.symm)
  · exact hq₀₁ (e₀.trans e₁.symm)
  · exact hq₀₂ (e₀.trans e₂.symm)
  · exact hq₁₂ (e₁.trans e₂.symm)
  · exact hq₁₂ (e₁.trans e₂.symm)
  · exact hq₀₂ (e₀.trans e₂.symm)
  · exact hq₀₁ (e₀.trans e₁.symm)
  · exact hq₀₁ (e₀.trans e₁.symm)

/-- 纯 KP 辅助 2：序数的成员仍传递，故序数不是 ω → ω 函数图。 -/
theoremₛ lar_not_fn0_ord_l (hKP : M.Models KP) {ω α : M.Domain}
    (hw : M.IsOmega ω) (hα : M.IsOrdinal α) : ¬ Fn0_d ω ω α := by
  intro hf
  obtain ⟨z₀, _, hz₀ω⟩ := hw.1.1
  obtain ⟨_, _, q₀, hq₀, hq₀α⟩ := hf.2.1 z₀ hz₀ω
  exact KPair_d.not_transitive_l M (KP.mem_irrefl_d hKP) hq₀ (hα.mem hq₀α).transitive

/-- 纯 KP 辅助 3：B 的任意子集 C ⊆ B 均不是 ω → ω 函数图（统一排除 A 与 B）。 -/
theoremₛ lar_not_fn0_subset_l (hKP : M.Models KP) {ω B C : M.Domain}
    (hw : M.IsOmega ω) (reals : ∀ x, M.mem x B → Fn0_d ω ω x)
    (hCB : M.MemberSubset C B) : ¬ Fn0_d ω ω C := by
  intro hf
  obtain ⟨z₀, _, hz₀ω⟩ := hw.1.1
  obtain ⟨_, _, q₀, hq₀, hq₀C⟩ := hf.2.1 z₀ hz₀ω
  obtain ⟨_, _, _, _, hp⟩ := hq₀
  exact lar_not_fn0_pair_l hKP hw hp (reals q₀ (hCB q₀ hq₀C))

/-- 定理 2.2（纯 KP 种子分类定理）：零 KPi、零 Acc、兼容非标准 ω 及 A = ∅ / A = B / |B| = 1。 -/
theoremₛ lar_seed_subsets_l (hKP : M.Models KP) {ω A B S : M.Domain}
    (hw : M.IsOmega ω) (reals : ∀ x, M.mem x B → Fn0_d ω ω x)
    (ne : ∃ x, M.mem x B) (subA : M.MemberSubset A B) (tc : Lar_tc_d A B S) :
    (∀ α, (M.mem α S ∧ M.IsOrdinal α) ↔ M.mem α ω) ∧
    (∀ z, (M.mem z S ∧ Fn0_d ω ω z) ↔ M.mem z B) ∧
    (∀ z, (M.mem z S ∧ M.MemberSubset z B) ↔ (∀ u, ¬ M.mem u z) ∨ z = B ∨ z = A) := by
  obtain ⟨U, V, S₀, un, un', seed₀⟩ := rf_seed_exists_l hKP ω B
  have tc₀ : Tc_d B S₀ := rf_seed_l (hw.transitive hKP) reals ne un un' seed₀
  obtainₛ S₁, un₁ := ⟪S₀ ∪ {A}⟫
  have hSS₁ : S = S₁ := lar_tc_unique_l hKP.1 tc (lar_tc_union_l subA tc₀ un₁)
  have memS x : M.mem x S ↔
      x = A ∨ x = B ∨ M.mem x B ∨ M.mem x U ∨ M.mem x V ∨ M.mem x ω := by
    rw [hSS₁, un₁ x, seed₀ x]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  have v_pair {x} (hxV : M.mem x V) : ∃ a b, M.mem a ω ∧ M.mem b ω ∧ Pair_d M x a b := by
    obtain ⟨p, hpU, hxp⟩ := (un' x).mp hxV
    obtain ⟨r, hrB, hpr⟩ := (un p).mp hpU
    obtain ⟨a, haω, b, hbω, s, t, hs, ht, hp⟩ := (reals r hrB).1 p hpr
    rcases (hp x).mp hxp with rfl | rfl
    · exact ⟨a, a, haω, haω, fun z => (hs z).trans ⟨Or.inl, fun h => h.elim id id⟩⟩
    · exact ⟨a, b, haω, hbω, ht⟩
  have ω_in_S {x} (hxω : M.mem x ω) : M.mem x S :=
    (memS x).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxω)))))
  refine ⟨?_, ?_, ?_⟩
  · intro α
    refine ⟨?_, fun hαω => ⟨ω_in_S hαω, hw.members_areOrdinals hKP α hαω⟩⟩
    rintro ⟨hαS, hα⟩
    rcases (memS α).mp hαS with rfl | rfl | hαB | hαU | hαV | hαω
    · classical
      by_cases hneA : ∃ r, M.mem r α
      · obtain ⟨r, hr⟩ := hneA
        exact (lar_not_fn0_ord_l hKP hw (hα.mem hr) (reals r (subA r hr))).elim
      · exact hw.empty_mem_l hKP.1 fun r hr => hneA ⟨r, hr⟩
    · obtain ⟨r, hr⟩ := ne
      exact (lar_not_fn0_ord_l hKP hw (hα.mem hr) (reals r hr)).elim
    · exact (lar_not_fn0_ord_l hKP hw hα (reals α hαB)).elim
    · obtain ⟨r, hrB, hαr⟩ := (un α).mp hαU
      obtain ⟨_, _, _, _, hpair⟩ := (reals r hrB).1 α hαr
      exact (KPair_d.not_transitive_l M (KP.mem_irrefl_d hKP) hpair hα.transitive).elim
    · obtain ⟨a, b, haω, hbω, hp⟩ := v_pair hαV
      have hsubω : M.MemberSubset α ω := fun z hz =>
        ((hp z).mp hz).elim (fun e => e ▸ haω) (fun e => e ▸ hbω)
      rcases KP.ordinal_trichotomy_l hKP hα (hw.isOrdinal hKP) with rfl | hlt | hgt
      · obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
        obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
        obtain ⟨z₂, hz₂, hz₂ω⟩ := hw.1.2 z₁ hz₁ω
        have hz₀₁ : z₀ ≠ z₁ := fun e => hz₀ z₀ (e ▸ hz₁.predecessor_mem)
        have hz₀₂ : z₀ ≠ z₂ := fun e => hz₀ z₁ (e ▸ hz₂.predecessor_mem)
        have hz₁₂ : z₁ ≠ z₂ := fun e => KP.mem_irrefl_d hKP z₁ (e ▸ hz₂.predecessor_mem)
        rcases (hp z₀).mp hz₀ω with e₀ | e₀ <;>
          rcases (hp z₁).mp hz₁ω with e₁ | e₁ <;>
          rcases (hp z₂).mp hz₂ω with e₂ | e₂
        · exact (hz₀₁ (e₀.trans e₁.symm)).elim
        · exact (hz₀₁ (e₀.trans e₁.symm)).elim
        · exact (hz₀₂ (e₀.trans e₂.symm)).elim
        · exact (hz₁₂ (e₁.trans e₂.symm)).elim
        · exact (hz₁₂ (e₁.trans e₂.symm)).elim
        · exact (hz₀₂ (e₀.trans e₂.symm)).elim
        · exact (hz₀₁ (e₀.trans e₁.symm)).elim
        · exact (hz₀₁ (e₀.trans e₁.symm)).elim
      · exact hlt
      · exact (KP.mem_irrefl_d hKP ω (hsubω ω hgt)).elim
    · exact hαω
  · intro z
    refine ⟨?_, fun hzB => ⟨(memS z).mpr (Or.inr (Or.inr (Or.inl hzB))), reals z hzB⟩⟩
    rintro ⟨hzS, hfz⟩
    rcases (memS z).mp hzS with rfl | rfl | hzB | hzU | hzV | hzω
    · exact (lar_not_fn0_subset_l hKP hw reals subA hfz).elim
    · exact (lar_not_fn0_subset_l hKP hw reals (fun _ h => h) hfz).elim
    · exact hzB
    · obtain ⟨r, hrB, hzr⟩ := (un z).mp hzU
      obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := (reals r hrB).1 z hzr
      exact (lar_not_fn0_pair_l hKP hw hp hfz).elim
    · obtain ⟨_, _, _, _, hp⟩ := v_pair hzV
      exact (lar_not_fn0_pair_l hKP hw hp hfz).elim
    · exact (lar_not_fn0_ord_l hKP hw (hw.members_areOrdinals hKP z hzω) hfz).elim
  · intro z
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨hzS, hsub⟩
      classical
      by_cases hne : ∃ u, M.mem u z
      · obtain ⟨u, huz⟩ := hne
        have hfu : Fn0_d ω ω u := reals u (hsub u huz)
        rcases (memS z).mp hzS with rfl | rfl | hzB | hzU | hzV | hzω
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := (reals z hzB).1 u huz
          exact (lar_not_fn0_pair_l hKP hw hp hfu).elim
        · obtain ⟨r, hrB, hzr⟩ := (un z).mp hzU
          obtain ⟨_, _, _, _, _, _, hs, ht, hp⟩ := (reals r hrB).1 z hzr
          rcases (hp u).mp huz with rfl | rfl
          · exact (lar_not_fn0_pair_l hKP hw
              (fun w => (hs w).trans ⟨Or.inl, fun h => h.elim id id⟩) hfu).elim
          · exact (lar_not_fn0_pair_l hKP hw ht hfu).elim
        · obtain ⟨a, b, haω, hbω, hp⟩ := v_pair hzV
          have huω : M.mem u ω := ((hp u).mp huz).elim (fun e => e ▸ haω) (fun e => e ▸ hbω)
          exact (lar_not_fn0_ord_l hKP hw (hw.members_areOrdinals hKP u huω) hfu).elim
        · exact (lar_not_fn0_ord_l hKP hw
            ((hw.members_areOrdinals hKP z hzω).mem huz) hfu).elim
      · exact Or.inl fun u hu => hne ⟨u, hu⟩
    · rcases h with hempty | rfl | rfl
      · exact ⟨ω_in_S (hw.empty_mem_l hKP.1 hempty), fun u hu => (hempty u hu).elim⟩
      · exact ⟨tc.2.2.1, fun _ h => h⟩
      · exact ⟨tc.2.1, subA⟩

/-- 传递见证派生真值谓词 Dr_lar_truth_d：首合取支 `.1` 固定保持 `(∀ i, M.mem (x i) B)`。 -/
noncomputable defₛ Dr_lar_truth_d {n : Nat} (A B : M.Domain)
    (φ : Formula 1 (n + 2)) (x : Fin n → M.Domain) : Prop :=
  (∀ i, M.mem (x i) B) ∧ M.MemberSubset A B ∧
  ∃ S, Lar_tc_d A B S ∧
    ∃ Q, M.TransitiveSet Q ∧ La_d S Q ∧ M.mem A Q ∧ M.mem B Q ∧
      St_d Q φ (Fin.cases A (Fin.cases B x))

/-- 供 `Links.lean:835` 第 3 号公式槽 1 行原位替换的任意元数总包装。 -/
noncomputable defₛ dr_lar_query_m : {n : Nat} → Formula 1 n → Formula 1 n
  | 0, _ | 1, _ => .truth
  | _ + 2, ψ => dr_lar_m ψ (.bound 0) (.bound 1) (fun i => .bound i.succ.succ)

end YesMetaZFC.SetTheory.InnerModel.Relative
```

### 1.2 [`InnerModel/Relative/PayoffModelMinimum.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean) — 12 行 `od_finite_omega_subset_l`、4 层 `hp_lar_family_l`、零标志位 `dr_lar_parameters_l` 与单二值实数 `lar_real_parameter_l`（全部零 `sorry`！）

```lean
-- 顶部补 1 行无环导入：
-- import YesMetaZFC.SetTheory.Card.Finite

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Lar_reals_in_d / lar_reals_in_m (ω X Y) in M :=
  ⟪∀ z, z ∈ Y ↔ z ∈ X ∧ Fn0_d(ω, ω, z)⟫

set_predicate Lar_insert_d / lar_insert_m (B A Y) in M :=
  ⟪∀ z, z ∈ Y ↔ z ∈ B ∨ Formula.satisfies_extensionalEq_iff_eq(z, A)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Lar_restore_seq_d / lar_restore_seq_m (n P' E A s g) in M using J :=
  ⟪Fn0_d(n, P', g) ∧ ∀ i ∈ n,
    (i ∈ E → Formula.satisfies_orderedPairMem_iff(i, A, g)) ∧
    (i ∉ E → ∀ y, Formula.satisfies_orderedPairMem_iff(i, y, g) ↔
      Formula.satisfies_orderedPairMem_iff(i, y, s))⟫

include hZF

/-- 引理 3.1：任意内部有限（含非标准长度）子集 E ⊆ ω 均属于 OD。 -/
theoremₛ od_finite_omega_subset_l {ω E : M.Domain} (hw : M.IsOmega ω)
    (hfin : Finite_d I ω E) (hsub : M.MemberSubset E ω) : Od_d E := by
  let hKP := ZF.modelsKP hZF
  let φ : UnarySchema 1 := {
    code := closedₛ .imp (Formula.subset .newest (.bound 1)) (ha_m false (.bound 1) .newest) }
  let ρ : Env M 1 := envₛ[ω]
  have sat X : φ.denote ρ X ↔ (M.MemberSubset X ω → Hb_d ω X) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff,
      Formula.satisfies_subset_iff, ha_sat_l hZF.1]
    rfl
  have hHb : Hb_d ω E := (sat E).mp (ZF.finite_ind_l I hZF hw φ ρ
    (fun X h0 => (sat X).mpr fun _ =>
      ha_ordinal_l hZF false ω (Structure.IsOrdinal.of_no_members h0))
    (fun X a Y _ ih hY => (sat Y).mpr fun hYω => by
      have hX : Hb_d ω X := (sat X).mp ih fun x hx => hYω x ((hY x).mpr (.inl hx))
      have ha : Hb_d ω a := ha_ordinal_l hZF false ω
        (hw.members_areOrdinals hKP a (hYω a ((hY a).mpr (.inr rfl))))
      obtain ⟨sa, hsa, hsa_m⟩ := ha_pair_l hZF ha ha
      obtain ⟨P, hP, hP_m⟩ := ha_pair_l hZF hX hsa
      obtain ⟨U, hU, hU_m⟩ := ha_union_l hZF hP
      have hUY : U = Y := hZF.1.eq_of_same_members U Y fun z => (hU_m z).trans
        ⟨fun ⟨t, htP, hzt⟩ => ((hP_m t).mp htP).elim
          (fun e => (hY z).mpr (.inl (e ▸ hzt)))
          (fun e => (hY z).mpr (.inr (((hsa_m z).mp (e ▸ hzt)).elim id id))),
         fun hz => ((hY z).mp hz).elim
          (fun hzx => ⟨X, (hP_m X).mpr (.inl rfl), hzx⟩)
          (fun hza => ⟨sa, (hP_m sa).mpr (.inr rfl), (hsa_m z).mpr (.inl hza)⟩)⟩
      exact hUY ▸ hU) E hfin) hsub
  exact hod_od_l ((hb_ordinal_parameter_l hZF (hw.isOrdinal hKP)).mp hHb)

/-- 定理 3.2(1)：在统一载体 P' = B ∪ {A} 上建立 4 层滤链 B → S₀ → A → S₁ 的 Hp_d 闭合。 -/
theoremₛ hp_lar_family_l {ω A B P' S₁ : M.Domain} (hw : M.IsOmega ω)
    (functions : ∀ x, M.mem x B → Fn0_d ω ω x) (ne : ∃ x, M.mem x B)
    (subA : M.MemberSubset A B) (hP' : ∀ y, M.mem y P' ↔ M.mem y B ∨ y = A)
    (tc₁ : Lar_tc_d A B S₁) : Hp_d P' S₁ := by
  let hKP := ZF.modelsKP hZF
  have hord : M.IsOrdinal ω := hw.isOrdinal hKP
  have hB_def : Lar_reals_in_d ω P' B := fun z =>
    ⟨fun hzB => ⟨(hP' z).mpr (.inl hzB), functions z hzB⟩,
     fun ⟨hzP', hfz⟩ => ((hP' z).mp hzP').elim id
      (fun e => (lar_not_fn0_subset_l hKP hw functions subA (e ▸ hfz)).elim)⟩
  let φ_B : UnarySchema 2 := { code := closedₛ set! (Y ω X) ⟪⌜lar_reals_in_m⌝ₚ(ω, X, Y)⟫ }
  have opB : Op_d P' B := oa_unique_l hZF true P' φ_B envₛ[ω, P']
    (by rowₛ [oa_ordinal_l hZF true P' hord, oa_parameter_l hZF true P'])
    (fun Y => (UnarySchema.read_open _ _ envₛ[ω, P'] Y).trans
      ((lar_reals_in_sat_l hZF.1 ((envₛ[ω, P']).push Y) (.bound 1) (.bound 2) .newest).trans
        ⟨fun hY => hZF.1.eq_of_same_members Y B fun z => (hY z).trans (hB_def z).symm,
         fun e => e.symm ▸ hB_def⟩))
  have hp_real : ∀ x, M.mem x B → Hp_d P' x := fun x hxB =>
    ha_of_members_l hZF (op_member_l hZF ((hP' x).mpr (.inl hxB))) fun p hp => by
      obtain ⟨a, haω, b, hbω, hpair⟩ := (functions x hxB).1 p hp
      exact ha_kpair_l hZF (ha_ordinal_l hZF true P' (hord.mem haω))
        (ha_ordinal_l hZF true P' (hord.mem hbω)) hpair
  have hpB : Hp_d P' B := ha_of_members_l hZF opB hp_real
  obtain ⟨U, V, S₀, un, un', seed₀⟩ := rf_seed_exists_l hKP ω B
  have tc₀ : Tc_d B S₀ := rf_seed_l (hw.transitive hKP) functions ne un un' seed₀
  have hpS₀ : Hp_d P' S₀ := ha_tc_closed_l hZF hpB tc₀
  have hpA : Hp_d P' A := ha_of_members_l hZF (op_member_l hZF ((hP' A).mpr (.inr rfl)))
    fun y hyA => hp_real y (subA y hyA)
  obtain ⟨sA, hsA, hsA_m⟩ := ha_pair_l hZF hpA hpA
  obtain ⟨Q, hQ, hQ_m⟩ := ha_pair_l hZF hpS₀ hsA
  obtain ⟨W, hW, hW_m⟩ := ha_union_l hZF hQ
  have hW_un : ∀ x, M.mem x W ↔ M.mem x S₀ ∨ x = A := fun x => (hW_m x).trans
    ⟨fun ⟨t, htQ, hxt⟩ => ((hQ_m t).mp htQ).elim (fun e => .inl (e ▸ hxt))
      (fun e => .inr (((hsA_m x).mp (e ▸ hxt)).elim id id)),
     fun hx => hx.elim (fun hx₀ => ⟨S₀, (hQ_m S₀).mpr (.inl rfl), hx₀⟩)
      (fun hxA => ⟨sA, (hQ_m sA).mpr (.inr rfl), (hsA_m x).mpr (.inl hxA)⟩)⟩
  exact lar_tc_unique_l hZF.1 (lar_tc_union_l subA tc₀ hW_un) tc₁ ▸ hW

theoremₛ lar_ob_reals_l {ω A B S z : M.Domain} (hw : M.IsOmega ω)
    (functions : ∀ x, M.mem x B → Fn0_d ω ω x) (ne : ∃ x, M.mem x B)
    (subA : M.MemberSubset A B) (tc : Lar_tc_d A B S) (obS : Ob_d z S) : Ob_d z B := by
  let hKP := ZF.modelsKP hZF
  have hB_S : Lar_reals_in_d ω S B := fun y =>
    ((lar_seed_subsets_l hKP hw functions ne subA tc).2.1 y).symm
  let φ : UnarySchema 2 := { code := closedₛ set! (Y ω X) ⟪⌜lar_reals_in_m⌝ₚ(ω, X, Y)⟫ }
  exact ob_closed_l hZF z φ envₛ[ω, S]
    (by rowₛ [ob_ordinal_l hZF z (hw.isOrdinal hKP), obS])
    (fun Y => (UnarySchema.read_open _ _ envₛ[ω, S] Y).trans
      ((lar_reals_in_sat_l hZF.1 ((envₛ[ω, S]).push Y) (.bound 1) (.bound 2) .newest).trans
        ⟨fun hY => hZF.1.eq_of_same_members Y B fun y => (hY y).trans (hB_S y).symm,
         fun e => e.symm ▸ hB_S⟩))

/-- 定理 3.2(2)：零标志位三路分流还原 `Ob_d p A`，输出纯实数序列 `s : n → B` + 单序数码 `q`。 -/
theoremₛ dr_lar_parameters_l {ω A B S x : M.Domain} (hw : M.IsOmega ω)
    (functions : ∀ y, M.mem y B → Fn0_d ω ω y) (ne : ∃ y, M.mem y B)
    (subA : M.MemberSubset A B) (tc : Lar_tc_d A B S) (hx : La_d S x) :
    ∃ n s p q, M.mem n ω ∧ Fn0_d n B s ∧ KPair_d M p S s ∧
      M.IsOrdinal q ∧ Ob_eval_d I q p x := by
  classical
  let hKP := ZF.modelsKP hZF
  obtainₛ P', hP' := ⟪B ∪ {A}⟫
  have defined : Op_d P' x :=
    ha_oa_l (la_hereditary_l hZF (hp_lar_family_l hZF hw functions ne subA hP' tc) hx)
  obtain ⟨n, s₀, p₀, hn, hs₀_fn, hp₀, hOb₀⟩ := (op_statement_l hZF hw).mp defined
  have hs₀ : Fn0_d n P' s₀ := fn0_of_function_l hKP hs₀_fn
  letₛ E_A := ⟪i ∈ n | ⟨i, A⟩[_] ∈ s₀⟫ using I
  have hE_sub_n : M.MemberSubset E_A n := fun i hi => ((hE_A i).mp hi).1
  have hE_od : Od_d E_A := od_finite_omega_subset_l hZF hw
    ⟨n, hn, ZF.exists_inclusionInjection hZF I hE_sub_n⟩
    (fun i hi => hw.transitive hKP n hn i (hE_sub_n i hi))
  obtain ⟨r₀, hr₀⟩ := ne
  obtainₛ s, hs_fn, hs_edge :=
    ⟪i ∈ n ↦ y ∈ B | (i ∈ E_A ∧ y = r₀) ∨ (i ∉ E_A ∧ ⟨i, y⟩[_] ∈ s₀)⟫ using I
  case total =>
    intro i hi
    by_cases hiE : M.mem i E_A
    · exact ⟨r₀, Or.inl ⟨hiE, rfl⟩⟩
    · obtain ⟨y, _, hiy⟩ := hs₀_fn.2.2 i hi
      exact ⟨y, Or.inr ⟨hiE, hiy⟩⟩
  case unique =>
    intro i _ y z hy hz
    rcases hy with ⟨hiE, rfl⟩ | ⟨hniE, hiy⟩ <;> rcases hz with ⟨hiE', rfl⟩ | ⟨hniE', hiz⟩
    · rfl
    · exact (hniE' hiE).elim
    · exact (hniE hiE').elim
    · exact hs₀_fn.1.2 i y z hiy hiz
  case bound =>
    intro i y _ hiy
    rcases hiy with ⟨_, rfl⟩ | ⟨hniE, hiy₀⟩
    · exact hr₀
    · rcases (hP' y).mp (hs₀.bound_l hiy₀).2 with hyB | rfl
      · exact hyB
      · exact (hniE ((hE_A i).mpr ⟨(hs₀.bound_l hiy₀).1, hiy₀⟩)).elim
  obtain ⟨p, hp⟩ := I.total S s
  obtain ⟨obS, obs⟩ := ob_pair_components_l hZF p (ob_parameter_l hZF p) hp
  have obB : Ob_d p B := lar_ob_reals_l hZF hw functions ne subA tc obS
  obtain ⟨U, V, S₀, un, un', seed₀⟩ := rf_seed_exists_l hKP ω B
  have tc₀ : Tc_d B S₀ := rf_seed_l (hw.transitive hKP) functions ne un un' seed₀
  let φ_tc : UnarySchema 1 := { code := closedₛ tc_m (.bound 1) .newest }
  have obS₀ : Ob_d p S₀ := ob_closed_l hZF p φ_tc envₛ[B] (fun _ => obB) fun T =>
    (UnarySchema.read_open _ _ envₛ[B] T).trans
      ((tc_sat_l ((envₛ[B]).push T) (.bound 1) .newest).trans
        ⟨fun h => tc_unique_l hZF.1 h tc₀, fun e => e.symm ▸ tc₀⟩)
  have obA : Ob_d p A := by
    by_cases hA0 : ∀ u, ¬ M.mem u A
    · exact ob_ordinal_l hZF p (Structure.IsOrdinal.of_no_members hA0)
    · by_cases hAB : A = B
      · exact hAB ▸ obB
      · obtainₛ S₁, un₁ := ⟪S₀ ∪ {A}⟫
        have hSS₁ : S = S₁ := lar_tc_unique_l hZF.1 tc (lar_tc_union_l subA tc₀ un₁)
        have hA_not_S₀ : ¬ M.mem A S₀ := fun hAS₀ => by
          have tc₀_lar : Lar_tc_d B B S₀ := ⟨tc₀.1, tc₀.2.1, tc₀.2.1, fun T hT _ hBT => tc₀.2.2 T hT hBT⟩
          rcases ((lar_seed_subsets_l hKP hw functions ne (fun _ h => h) tc₀_lar).2.2 A).mp
            ⟨hAS₀, subA⟩ with h0 | hB | hB
          · exact hA0 h0
          · exact hAB hB
          · exact hAB hB
        have hA_uniq : ∀ z, (M.mem z S ∧ ¬ M.mem z S₀) ↔ z = A := fun z => by
          rw [hSS₁, un₁ z]
          exact ⟨fun ⟨hz, hnz⟩ => hz.elim (fun h => (hnz h).elim) id, fun e => e ▸ ⟨Or.inr rfl, hA_not_S₀⟩⟩
        let φ_A : UnarySchema 2 := {
          code := closedₛ .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2))) }
        exact ob_closed_l hZF p φ_A envₛ[S, S₀] (by rowₛ [obS, obS₀]) fun z =>
          (UnarySchema.read_open _ _ envₛ[S, S₀] z).trans (by
            simp only [Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
            exact hA_uniq z)
  have hP'_def : Lar_insert_d B A P' := hP'
  let φ_P' : UnarySchema 2 := { code := closedₛ set! (Y B A) ⟪⌜lar_insert_m⌝ₚ(B, A, Y)⟫ }
  have obP' : Ob_d p P' := ob_closed_l hZF p φ_P' envₛ[B, A] (by rowₛ [obB, obA]) fun Y =>
    (UnarySchema.read_open _ _ envₛ[B, A] Y).trans
      ((lar_insert_sat_l hZF.1 ((envₛ[B, A]).push Y) (.bound 1) (.bound 2) .newest).trans
        ⟨fun hY => hZF.1.eq_of_same_members Y P' fun z => (hY z).trans (hP'_def z).symm,
         fun e => e.symm ▸ hP'_def⟩)
  have hs₀_res : Lar_restore_seq_d I n P' E_A A s s₀ :=
    ⟨hs₀, fun i hi => ⟨fun hiE => ((hE_A i).mp hiE).2,
      fun hniE y => ⟨fun hiy₀ => (hs_edge i y).mpr ⟨hi, Or.inr ⟨hniE, hiy₀⟩⟩,
        fun hiys => (((hs_edge i y).mp hiys).2).elim (fun h => (hniE h.1).elim) And.right⟩⟩⟩
  let φ_s₀ : UnarySchema 5 := {
    code := closedₛ set! (g n P' E A s) ⟪⌜lar_restore_seq_m⌝ₚ(n, P', E, A, s, g)⟫ }
  let ρ_s₀ : Env M 5 := ⟨fun i => [n, P', E_A, A, s].get i, fun _ => s⟩
  have obs₀ : Ob_d p s₀ := ob_closed_l hZF p φ_s₀ ρ_s₀
    (Fin.cases (ob_ordinal_l hZF p (hw.members_areOrdinals hKP n hn))
      (Fin.cases obP' (Fin.cases (ob_of_od_l hZF p hE_od)
        (Fin.cases obA (Fin.cases obs fun i => Fin.elim0 i)))))
    (fun g => (UnarySchema.read_open _ _ ρ_s₀ g).trans
      ((lar_restore_seq_sat_l I hZF.1 (ρ_s₀.push g)
        (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans
        ⟨fun hg => (fn0_function_l hKP hg.1).1.1.eq_of_pairMember_iff hZF.1 hs₀_fn.1.1 fun i y => by
          by_cases hi : M.mem i n
          · by_cases hiE : M.mem i E_A
            · have hgA := (hg.2 i hi).1 hiE
              have hsA := (hs₀_res.2 i hi).1 hiE
              exact ⟨fun hiy => (fn0_function_l hKP hg.1).1.2 i y A hiy hgA ▸ hsA,
                fun hiy => hs₀_fn.1.2 i y A hiy hsA ▸ hgA⟩
            · exact ((hg.2 i hi).2 hiE y).trans ((hs₀_res.2 i hi).2 hiE y).symm
          · exact ⟨fun hiy => (hi (hg.1.bound_l hiy).1).elim,
              fun hiy => (hi (hs₀.bound_l hiy).1).elim⟩,
         fun e => e.symm ▸ hs₀_res⟩))
  have obp₀ : Ob_d p p₀ := ob_pair_l hZF p obP' obs₀ hp₀
  obtain ⟨q, hq⟩ := (ob_code_l I hZF).mp (ob_trans_l hZF obp₀ hOb₀)
  exact ⟨n, s, p, q, hn, fn0_of_function_l hKP hs_fn, hp,
    hq.elim (fun _ h => od_eval_ordinal_l I hZF h.1), hq⟩

/-- 定理 3.2(3)：完整 Baire 空间下单二值实数 a₀ ∈ 2^ω + 单序数码 c 呈示，喂给 0 字改动的 lr_payoff_m : Formula 1 4！ -/
theoremₛ lar_real_parameter_l {ω A B S x : M.Domain} (space : Baire_d I ω B)
    (subA : M.MemberSubset A B) (tc : Lar_tc_d A B S) (hx : La_d S x) :
    ∃ a p q, M.mem a B ∧ Bc_binary_d ω a ∧ KPair_d M p S a ∧
      M.IsOrdinal q ∧ Ob_eval_d I q p x := by
  let hKP := ZF.modelsKP hZF
  have functions y (hy : M.mem y B) : Fn0_d ω ω y := fn0_of_function_l hKP ((space.2 y).mp hy)
  obtainₛ id_ω, hid, _ := ⟪k ∈ ω ↦ v ∈ ω | v = k⟫ using I
  case total => exact fun k _ => ⟨k, rfl⟩
  case unique => exact fun _ _ _ _ hy hz => hy.trans hz.symm
  case bound => exact fun _ _ hk hv => hv ▸ hk
  have ne : ∃ y, M.mem y B := ⟨id_ω, (space.2 id_ω).mpr hid⟩
  obtain ⟨n, s, p, q, hn, seq, pair, _, value⟩ :=
    dr_lar_parameters_l hZF space.1 functions ne subA tc hx
  obtain ⟨a, real, read⟩ := fr_encode_l hZF space.1 hn functions seq
  obtain ⟨a₀, binary, decoded⟩ := bc_encode_l hZF space.1 real
  obtain ⟨b, pair'⟩ := I.total S a₀
  obtain ⟨obS, bitParam⟩ := ob_pair_components_l hZF b (ob_parameter_l hZF b) pair'
  have obB : Ob_d b B := lar_ob_reals_l hZF space.1 functions ne subA tc obS
  have param : Ob_d b a := ob_trans_l hZF bitParam (bc_read_ob_l hZF space.1 decoded)
  let φ : UnarySchema 4 := { code := closedₛ set! (s ω B n r) ⟪⌜fr_read_m⌝ₚ(ω, B, n, r, s)⟫ }
  let ρ : Env M 4 := ⟨fun i => [ω, B, n, a].get i, fun _ => a⟩
  have hs : Ob_d b s := ob_closed_l hZF b φ ρ
    (Fin.cases (ob_ordinal_l hZF b (space.1.isOrdinal hKP))
      (Fin.cases obB (Fin.cases (ob_ordinal_l hZF b (space.1.members_areOrdinals hKP n hn))
        (Fin.cases param fun i => Fin.elim0 i))))
    (fun t => (UnarySchema.read_open _ _ ρ t).trans
      ((fr_read_sat_l I hZF.1 (ρ.push t) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).trans
        ⟨fun h => fr_read_unique_l hKP functions h read, fun eq => eq.symm ▸ read⟩))
  have old : Ob_d p x := (ob_code_l I hZF).mpr ⟨q, value⟩
  obtain ⟨c, code⟩ := (ob_code_l I hZF).mp (ob_trans_l hZF (ob_pair_l hZF b obS hs pair) old)
  exact ⟨a₀, b, c, (space.2 a₀).mpr (fn0_function_l hKP binary.1), binary, pair',
    code.elim (fun _ h => od_eval_ordinal_l I hZF h.1), code⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
```

### 1.3 [`InnerModel/Relative/PayoffQuerySound.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean) — 净减 `-493` 行后的 20 槽纯 `IsDelta0` 矩阵 `jp_lar_signed_m`、尾槽 `Jp_lar_counter_d` 与“一核三用”配对查询公式

```lean
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive
universe u
variable {M : Structure.{u}}

/-- 将 jp_check0_m 的 18 槽 (ω S B T a c W_pay E V P F t X η K D H W) 映入 20 槽 (v[0..15] ++ [A, B, a, x])。 -/
private noncomputable def jp_lar_check_slots_l (i : Fin 18) : Fin 20 :=
  ([0, 1, 17, 2, 18, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 20)).get i

noncomputable defₛ jp_lar_sign0_m (p : Bool) (x W : Term 20) : Formula 1 20 :=
  if p then .mem x W else .neg (.mem x W)

theoremₛ jp_lar_sign0_closed_l (p : Bool) : (jp_lar_sign0_m p (.bound 19) (.bound 4)).FreeClosed := by
  cases p <;> trivial

theoremₛ jp_lar_sign0_delta_l (p : Bool) : (jp_lar_sign0_m p (.bound 19) (.bound 4)).IsDelta0 := by
  cases p
  · exact .neg (.mem _ _)
  · exact .mem _ _

/-- 20 槽纯 Δ₀ 矩阵：前 16 槽在传递集 Q 内有界存在量化，末 4 槽为自由参数 [16:A, 17:B, 18:a, 19:x]。 -/
noncomputable defₛ jp_lar_matrix_m (φ : Formula 1 4) (p : Bool) : Formula 1 20 :=
  .conj (omega0_m (.bound 0))
    (.conj (rf_lar_seed0_m (.bound 0) (.bound 16) (.bound 17) (.bound 1))
      (.conj (gs_base_m (.bound 0) (.bound 17) (.bound 2) (.bound 5) (.bound 6))
        (.conj ((jp_check0_m φ).rename jp_lar_check_slots_l)
          (jp_lar_sign0_m p (.bound 19) (.bound 4)))))

noncomputable defₛ jp_lar_signed_m (φ : Formula 1 4) (p : Bool) : Formula 1 4 :=
  rb_exists_m (n := 16) (jp_lar_matrix_m φ p)

/-- 供 `MeasuredStart` / `CounterLimit` / `ReflectedSeed` 共享的 19 槽反例证书（尾槽 `v 18 = A_pred`，`v 0..17` 0 平移！）。 -/
structure Jp_lar_counter_d (φ : Formula 1 4) (v : Fin 19 → M.Domain) : Prop where
  sub : M.MemberSubset (v 18) (v 2)
  binary : Bc_binary_d (v 0) (v 4)
  seed : Rf_lar_seed0_d (v 0) (v 18) (v 2) (v 1)
  base : Gs_base_d (v 0) (v 2) (v 3) (v 7) (v 8)
  check : Jp_check_d φ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17)

/-- 通用单侧有序对解包查询公式（仅消费 KP，零配对解释 I 依赖）。 -/
noncomputable defₛ Dq_lar_pair_d (ψ : Formula 1 4) (K ω a x : M.Domain) : Prop :=
  ∃ A_star Z, KPair_d M K A_star Z ∧ M.MemberSubset A_star Z ∧
    Fn0_d ω ω a ∧ Fn0_d ω ω x ∧ Dr_lar_truth_d A_star Z ψ (Fin.cases a (fun _ => x))

section
variable (hKP : M.Models KP) (ψ : Formula 1 4) (hc : ψ.FreeClosed)
attribute [local simp] dr_lar_closed_l

set_predicate Dq_lar_pair_fields_d / dq_lar_pair_m (K ω a x) bound in M
    using hKP, hKP.1, ψ, hc satisfies dq_lar_pair_read_l :=
  ⟪∃ A_star Z, kpair_sat_l(K, A_star, Z) ∧ A_star ⊆ Z ∧
    fn0_sat_l(ω, ω, a) ∧ fn0_sat_l(ω, ω, x) ∧ dr_lar_sat_l[ψ] (A_star, Z, rowₛ[a, x])⟫
end

/-- 通用空顶条件二择一覆盖句 Φ_cov(θ) : Formula 1 2（一核三用主引擎输入）。 -/
noncomputable defₛ Dm_lar_pair_cov_d (θ : Bool → Formula 1 4) (K a : M.Domain) : Prop :=
  ∃ A_star Z, KPair_d M K A_star Z ∧ M.MemberSubset A_star Z ∧ M.mem a Z ∧
    ∀ y, M.mem y Z →
      Dr_lar_truth_d A_star Z (θ true) (Fin.cases a (fun _ => y)) ∨
      Dr_lar_truth_d A_star Z (θ false) (Fin.cases a (fun _ => y))

section
variable (hKP : M.Models KP) (θ : Bool → Formula 1 4)
  (hct : (θ true).FreeClosed) (hcf : (θ false).FreeClosed)
attribute [local simp] dr_lar_closed_l

set_predicate Dm_lar_pair_cov_fields_d / dm_lar_pair_cov_m (K a) bound in M
    using hKP, hKP.1, hct, hcf satisfies dm_lar_pair_cov_read_l :=
  ⟪∃ A_star Z, kpair_sat_l(K, A_star, Z) ∧ A_star ⊆ Z ∧ a ∈ Z ∧
    ∀ y ∈ Z, dr_lar_sat_l[θ true] (A_star, Z, rowₛ[a, y]) ∨
             dr_lar_sat_l[θ false] (A_star, Z, rowₛ[a, y])⟫
end

end YesMetaZFC.SetTheory.InnerModel.Relative
```

---

## Layer 2：零布尔代数双向拓扑泛 Baire 与零大基数重解释唯一性（[`Descriptive/UniversallyBaire.lean`](../YesMetaZFC/SetTheory/Descriptive/UniversallyBaire.lean)）

> **全仓唯一标准互补树结构体（`{M}` 隐式、`(C R_C z_C ω ...)` 前缀锁死）与零 `sorry` 重解释唯一性**：

```lean
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal Topology Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

/-- 纯集合力迫覆盖谓词：{M} 隐式，(C R_C z_C ω ...) 前缀锁死，语义端零 hZF / I 参数。 -/
noncomputable def Ub_force_cover_d (C R_C z_C ω Y F U_pos U_neg : M.Domain) : Prop :=
  ∀ p, M.mem p C → p ≠ z_C → ∀ η : Env M 8,
    (∀ i, Check_d M p ([ω, ω, Y, F, U_pos, Y, F, U_neg].get i) (η.bound i)) →
    Forces_d M C R_C z_C td_cover0_m η p

/-- 不含地面 B 与 A 的可迁移双树结构（供可数模型一行 transferₛ 搬运）。 -/
structure Ub_tree_pair_d (hZF : M.Models ZF)
    (C R_C z_C ω Γ Y F U_pos U_neg : M.Domain) : Prop where
  omega : M.IsOmega ω
  order : Cond_order_d M C R_C z_C
  pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y ω Γ
  space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y F
  tree_pos : Tree_d F U_pos
  tree_neg : Tree_d F U_neg
  force_cover : Ub_force_cover_d C R_C z_C ω Y F U_pos U_neg

/-- 全仓唯一标准签名的偏序互补树包（省去第 4 冗余互斥字段，由 disjoint_l 1 行导出）。 -/
structure Ub_poset_trees_d (hZF : M.Models ZF)
    (C R_C z_C ω B A Γ Y F U_pos U_neg : M.Domain) : Prop
    extends Ub_tree_pair_d hZF C R_C z_C ω Γ Y F U_pos U_neg where
  baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B
  sub : M.MemberSubset A B
  proj_pos : ∀ x,
    Tp_projection_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Y F U_pos x ↔ M.mem x A
  proj_neg : ∀ x,
    Tp_projection_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Y F U_neg x ↔ M.mem x B ∧ ¬ M.mem x A

theoremₛ Ub_poset_trees_d.disjoint_l {hZF : M.Models ZF}
    {C R_C z_C ω B A Γ Y F U_pos U_neg : M.Domain}
    (trees : Ub_poset_trees_d hZF C R_C z_C ω B A Γ Y F U_pos U_neg) :
    ∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Y F U_pos x →
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Y F U_neg x :=
  fun x hpos hneg => ((trees.proj_neg x).mp hneg).2 ((trees.proj_pos x).mp hpos)

/-- 纯 ZF 辅助 1：在任意泛型扩张 E = M[g] 中由 Ub_force_cover_d 解出双树覆盖 Td_cover_d。 -/
theoremₛ Ub_force_cover_d.cover_extension_l (hZF : M.Models ZF)
    {C R_C z_C ω Y F U_pos U_neg : M.Domain} (O : Cond_order_d M C R_C z_C)
    (fc : Ub_force_cover_d C R_C z_C ω Y F U_pos U_neg)
    {g : M.Domain → Prop} (gen : Generic_d M C R_C z_C g)
    {k : M.Domain → (extension_l M hZF C R_C z_C g).Domain}
    (hk : ∀ a, Gval_d M C R_C z_C g a (k a)) :
    Td_cover_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O hZF gen)))
      (k ω) (k ω) (k Y) (k F) (k U_pos) (k Y) (k F) (k U_neg) := by
  let E := extension_l M hZF C R_C z_C g
  have hE : E.Models ZF := preserves_zf_l O hZF gen
  obtain ⟨p, hp⟩ := gen.inhabited
  have hpC := gen.proper p hp
  obtain ⟨k₀, kc, _, _⟩ := check_map_l O hZF gen hp
  have eqk : k₀ = k := funext fun a => (gval_check_map_l O hZF gen hp k₀ kc a (k a)).mp (hk a)
  subst k₀
  let v : Fin 8 → M.Domain := [ω, ω, Y, F, U_pos, Y, F, U_neg].get
  obtain ⟨η₀, checks₀, _⟩ := check_env_l (M := M) (B := C) (n := 8) (b := p) hZF hpC.1 v
  let η : Env M 8 := ⟨η₀.bound, fun _ => η₀.bound 0⟩
  let ξ : Env E 8 := ⟨fun i => k (v i), fun _ => k ω⟩
  have hval : Env_val_d hZF η ξ := fun t => by
    cases t with
    | bound i => exact kc (v i) (η₀.bound i) (checks₀ i)
    | free _ => exact kc ω (η₀.bound 0) (checks₀ 0)
  have hsat : Formula.satisfies ξ td_cover0_m :=
    (forcing_truth_l O hZF gen td_cover0_m td_cover0_closed_l η ξ hval).mp
      ⟨p, hp, fc p hpC.1 hpC.2 η checks₀⟩
  exact (td_cover_sat_l (kp_pair_l (ZF.modelsKP hE)) hE.1 ξ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp hsat

/-- 纯 ZFC → ZF 辅助 2：地面投影互斥的任意两棵树（允许不同辅助字母表 Γ₁, Γ₂）
由联合字母表纤维积的地面序数树秩保证在一切成员满外模型 N ⊨ ZF 中保持投影互斥。 -/
theoremₛ tp_disjoint_outward_l {N : Structure.{v}} (hZFC : M.Models ZFC) (hN : N.Models ZF)
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {ω A₀ Γ₁ Y₁ F₁ T₁ Γ₂ Y₂ F₂ T₂ : M.Domain} (hw : M.IsOmega ω)
    (pair₁ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y₁ A₀ Γ₁)
    (space₁ : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω Y₁ F₁)
    (tree₁ : Tree_d F₁ T₁)
    (pair₂ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y₂ A₀ Γ₂)
    (space₂ : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω Y₂ F₂)
    (tree₂ : Tree_d F₂ T₂)
    (disjoint : ∀ x,
      Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω A₀ Y₁ F₁ T₁ x →
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω A₀ Y₂ F₂ T₂ x) :
    ∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP hN)) (e ω) (e A₀) (e Y₁) (e F₁) (e T₁) x →
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP hN)) (e ω) (e A₀) (e Y₂) (e F₂) (e T₂) x := by
  let hM := ZFC.models_zf_l hZFC; let hKP := ZF.modelsKP hM; let I := kp_pair_l hKP
  let hKPN := ZF.modelsKP hN; let J := kp_pair_l hKPN
  obtain ⟨Γ₁₂, hΓ₁₂⟩ := KP.kprod_exists_l hKP Γ₁ Γ₂
  obtain ⟨Z, hZ⟩ := KP.kprod_exists_l hKP A₀ Γ₁₂
  obtain ⟨F_Z, spaceZ⟩ := ZF.fseq_space_exists_l I hM hw Z
  let ρ₀ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  let φ₁ : BinarySchema 0 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (kpair_m (.bound 5) (.bound 3) .newest)
        (.conj (kpair_m .newest (.bound 2) (.bound 1))
          (kpair_m (.bound 4) (.bound 3) (.bound 2))))))) }
  have sat₁ z y₁ : φ₁.denote ρ₀ z y₁ ↔
      ∃ a u v w, KPair_d M z a w ∧ KPair_d M w u v ∧ KPair_d M y₁ a u := by
    simp only [φ₁, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hM.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]; rfl
  obtainₛ (point) π₁, hπ₁, gπ₁ := ⟪z ∈ Z ↦ y₁ ∈ Y₁ | sat₁(z, y₁)⟫ using I
  case value =>
    intro z hz
    obtain ⟨a, ha, w, hw₁₂, hzw⟩ := (hZ z).mp hz
    obtain ⟨u, hu, v, _, hwuv⟩ := (hΓ₁₂ w).mp hw₁₂
    obtain ⟨y₁, hy₁⟩ := I.total a u
    refine ⟨y₁, (pair₁ y₁).mpr ⟨a, ha, u, hu, hy₁⟩, ⟨a, u, v, w, hzw, hwuv, hy₁⟩, ?_⟩
    rintro y₁' ⟨a', u', _, w', hzw', hwuv', hy₁'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hzw hzw'
    obtain ⟨rfl, _⟩ := kpair_injective_l M hwuv hwuv'
    exact kpair_unique_l M hM.1 hy₁' hy₁
  let φ₂ : BinarySchema 0 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (kpair_m (.bound 5) (.bound 3) .newest)
        (.conj (kpair_m .newest (.bound 2) (.bound 1))
          (kpair_m (.bound 4) (.bound 3) (.bound 1))))))) }
  have sat₂ z y₂ : φ₂.denote ρ₀ z y₂ ↔
      ∃ a u v w, KPair_d M z a w ∧ KPair_d M w u v ∧ KPair_d M y₂ a v := by
    simp only [φ₂, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hM.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]; rfl
  obtainₛ (point) π₂, hπ₂, gπ₂ := ⟪z ∈ Z ↦ y₂ ∈ Y₂ | sat₂(z, y₂)⟫ using I
  case value =>
    intro z hz
    obtain ⟨a, ha, w, hw₁₂, hzw⟩ := (hZ z).mp hz
    obtain ⟨u, _, v, hv, hwuv⟩ := (hΓ₁₂ w).mp hw₁₂
    obtain ⟨y₂, hy₂⟩ := I.total a v
    refine ⟨y₂, (pair₂ y₂).mpr ⟨a, ha, v, hv, hy₂⟩, ⟨a, u, v, w, hzw, hwuv, hy₂⟩, ?_⟩
    rintro y₂' ⟨a', _, v', w', hzw', hwuv', hy₂'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hzw hzw'
    obtain ⟨_, rfl⟩ := kpair_injective_l M hwuv hwuv'
    exact kpair_unique_l M hM.1 hy₂' hy₂
  obtain ⟨S₁, pull₁⟩ := tr_pull_exists_l I hM π₁ F_Z T₁
  obtain ⟨S₂, pull₂⟩ := tr_pull_exists_l I hM π₂ F_Z T₂
  obtain ⟨C, inter⟩ := tree_inter_exists_l hM S₁ S₂
  have treeC : Tree_d F_Z C := tree_inter_l
    (pull₁.tree_l hM hπ₁ spaceZ space₁ tree₁) (pull₂.tree_l hM hπ₂ spaceZ space₂ tree₂) inter
  have no_branch : ∀ r, M.IsSetFunctionFromTo I r ω Z → ¬ Branch_d F_Z C r := by
    intro r fr br
    obtain ⟨brS₁, brS₂⟩ := (tree_inter_branch_l inter).mp br
    obtain ⟨_, leftZ⟩ := tp_left_l I hM hZ
    obtain ⟨x, fx, rx⟩ := ZF.fseq_compose_l I hM leftZ.1 fr
    have projZ := (leftZ.projection_l I hM fr).mp rx
    obtain ⟨q₁, fq₁, rq₁⟩ := ZF.fseq_compose_l I hM hπ₁ fr
    obtain ⟨q₂, fq₂, rq₂⟩ := ZF.fseq_compose_l I hM hπ₂ fr
    have br₁ := (pull₁.branch_l hM hw hπ₁ spaceZ space₁ pull₁ fr rq₁).mp brS₁
    have br₂ := (pull₂.branch_l hM hw hπ₂ spaceZ space₂ pull₂ fr rq₂).mp brS₂
    have proj₁ : M.IsLeftFunctionProjection I x q₁ ω A₀ := ⟨fx, fun i a =>
      (projZ.2 i a).trans ⟨fun ⟨z, w, iz, hzw⟩ => by
        obtain ⟨y₁, _, hzy₁⟩ := hπ₁.2.2 z (fr.output_mem_of_pairMember iz)
        obtain ⟨_, _, u', _, w'', hzw'', _, hy₁a⟩ := (gπ₁ z y₁).mp hzy₁
        obtain ⟨rfl, _⟩ := kpair_injective_l M hzw hzw''
        exact ⟨y₁, u', (rq₁.2 i y₁).mpr ⟨z, iz, hzy₁⟩, hy₁a⟩,
       fun ⟨y₁, _, iy₁, hy₁a⟩ => by
        obtain ⟨z, iz, hzy₁⟩ := (rq₁.2 i y₁).mp iy₁
        obtain ⟨_, _, _, _, w, hzw, _, hy₁a'⟩ := (gπ₁ z y₁).mp hzy₁
        obtain ⟨rfl, _⟩ := kpair_injective_l M hy₁a hy₁a'
        exact ⟨z, w, iz, hzw⟩⟩⟩
    have proj₂ : M.IsLeftFunctionProjection I x q₂ ω A₀ := ⟨fx, fun i a =>
      (projZ.2 i a).trans ⟨fun ⟨z, w, iz, hzw⟩ => by
        obtain ⟨y₂, _, hzy₂⟩ := hπ₂.2.2 z (fr.output_mem_of_pairMember iz)
        obtain ⟨_, _, _, v', w'', hzw'', _, hy₂a⟩ := (gπ₂ z y₂).mp hzy₂
        obtain ⟨rfl, _⟩ := kpair_injective_l M hzw hzw''
        exact ⟨y₂, v', (rq₂.2 i y₂).mpr ⟨z, iz, hzy₂⟩, hy₂a⟩,
       fun ⟨y₂, _, iy₂, hy₂a⟩ => by
        obtain ⟨z, iz, hzy₂⟩ := (rq₂.2 i y₂).mp iy₂
        obtain ⟨_, _, _, _, w, hzw, _, hy₂a'⟩ := (gπ₂ z y₂).mp hzy₂
        obtain ⟨rfl, _⟩ := kpair_injective_l M hy₂a hy₂a'
        exact ⟨z, w, iz, hzw⟩⟩⟩
    exact disjoint x ⟨q₁, fq₁, br₁, proj₁⟩ ⟨q₂, fq₂, br₂, proj₂⟩
  obtain ⟨α, R, rank⟩ := tree_rank_l hM hw (ZFC.dc_l I hZFC hw) spaceZ treeC no_branch
  have hwN : N.IsOmega (e ω) := image_omega_kp_l e hi he hM hKPN hw
  have spaceZN := image_fseq_l hM hN e hi he hw hwN spaceZ
  have space₁N := image_fseq_l hM hN e hi he hw hwN space₁
  have space₂N := image_fseq_l hM hN e hi he hw hwN space₂
  have pull₁N := image_tree_pullback_l hM hN e hi he hπ₁ spaceZ pull₁
  have pull₂N := image_tree_pullback_l hM hN e hi he hπ₂ spaceZ pull₂
  have hπ₁N := image_function_l (hEM := hM.1) (hPM := KP.exists_pair hKP) (hEN := hN.1) (hPN := KP.exists_pair hKPN) e hi he hπ₁
  have hπ₂N := image_function_l (hEM := hM.1) (hPM := KP.exists_pair hKP) (hEN := hN.1) (hPN := KP.exists_pair hKPN) e hi he hπ₂
  have pair₁N := image_product_l (hEM := hM.1) (hPM := KP.exists_pair hKP) (hEN := hN.1) (hPN := KP.exists_pair hKPN) e hi he pair₁
  have pair₂N := image_product_l (hEM := hM.1) (hPM := KP.exists_pair hKP) (hEN := hN.1) (hPN := KP.exists_pair hKPN) e hi he pair₂
  have hΓ₁₂N := image_product_l (hEM := hM.1) (hPM := KP.exists_pair hKP) (hEN := hN.1) (hPN := KP.exists_pair hKPN) e hi he hΓ₁₂
  have hZN := image_product_l (hEM := hM.1) (hPM := KP.exists_pair hKP) (hEN := hN.1) (hPN := KP.exists_pair hKPN) e hi he hZ
  have interN : ∀ s, N.mem s (e C) ↔ N.mem s (e S₁) ∧ N.mem s (e S₂) := fun s =>
    ⟨fun hs => by obtain ⟨t, ht, rfl⟩ := (he C s).mp hs; exact ⟨(image_member_l e hi he).mpr ((inter t).mp ht).1, (image_member_l e hi he).mpr ((inter t).mp ht).2⟩,
     fun ⟨hs₁, hs₂⟩ => by obtain ⟨t, ht₁, rfl⟩ := (he S₁ s).mp hs₁; exact (image_member_l e hi he).mpr ((inter t).mpr ⟨ht₁, (image_member_l e hi he).mp hs₂⟩)⟩
  have rankN := image_tree_rank_l hM hN e hi he rank
  have treeCN := image_tree_l e hi he treeC
  rintro x ⟨q₁', fq₁', br₁', left₁'⟩ ⟨q₂', fq₂', br₂', left₂'⟩
  obtain ⟨g₁, right₁⟩ := tp_right_l J hN pair₁N fq₁'
  obtain ⟨g₂, right₂⟩ := tp_right_l J hN pair₂N fq₂'
  let ρ_r : Env N 3 := envₛ[x, g₁, g₂]
  let φ_r : BinarySchema 3 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (rd_entry_m (.bound 5) (.bound 3) (.bound 6))
        (.conj (rd_entry_m (.bound 5) (.bound 2) (.bound 7))
          (.conj (rd_entry_m (.bound 5) (.bound 1) (.bound 8))
            (.conj (kpair_m .newest (.bound 2) (.bound 1))
              (kpair_m (.bound 4) (.bound 3) .newest)))))))) }
  have sat_r i z : φ_r.denote ρ_r i z ↔
      ∃ a u v w, N.PairMember J i a x ∧ N.PairMember J i u g₁ ∧ N.PairMember J i v g₂ ∧
        KPair_d N w u v ∧ KPair_d N z a w := by
    simp only [φ_r, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry_sat_l hN.1, kpair_sat_l N hN.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]; rfl
  obtainₛ (point) r', fr', gr' := ⟪i ∈ (e ω) ↦ z ∈ (e Z) | sat_r(i, z)⟫ using J
  case value =>
    intro i hi
    obtain ⟨a, ha, hia⟩ := left₁'.1.2.2 i hi
    obtain ⟨u, hu, hiu⟩ := right₁.1.2.2 i hi
    obtain ⟨v, hv, hiv⟩ := right₂.1.2.2 i hi
    obtain ⟨w, hwu⟩ := J.total u v; obtain ⟨z, hza⟩ := J.total a w
    refine ⟨z, (hZN z).mpr ⟨a, ha, w, (hΓ₁₂N w).mpr ⟨u, hu, v, hv, hwu⟩, hza⟩, ⟨a, u, v, w, hia, hiu, hiv, hwu, hza⟩, ?_⟩
    rintro z' ⟨a', u', v', w', hia', hiu', hiv', hwu', hza'⟩
    subst (left₁'.1.1.2 i a' a hia' hia) (right₁.1.1.2 i u' u hiu' hiu) (right₂.1.1.2 i v' v hiv' hiv)
    subst (kpair_unique_l N hN.1 hwu' hwu); exact kpair_unique_l N hN.1 hza' hza
  have edge_π₁ {z y₁ a u v w : N.Domain} (hz : N.mem z (e Z))
      (hzw : KPair_d N z a w) (hwuv : KPair_d N w u v) (hy₁ : KPair_d N y₁ a u) : N.PairMember J z y₁ (e π₁) := by
    obtain ⟨z₀, hz₀, rfl⟩ := (he Z z).mp hz
    obtain ⟨y₁₀, _, hzy₁₀⟩ := hπ₁.2.2 z₀ hz₀
    obtain ⟨_, _, _, _, _, hzw₀, hwuv₀, hy₁₀⟩ := (gπ₁ z₀ y₁₀).mp hzy₁₀
    obtain ⟨rfl, rfl⟩ := kpair_injective_l N (image_kpair_l e he hzw₀) hzw
    obtain ⟨rfl, _⟩ := kpair_injective_l N (image_kpair_l e he hwuv₀) hwuv
    exact kpair_unique_l N hN.1 (image_kpair_l e he hy₁₀) hy₁ ▸
      (image_entries_l e he hπ₁.1.1 (e z₀) (e y₁₀)).mpr ⟨z₀, y₁₀, hzy₁₀, rfl, rfl⟩
  have edge_π₂ {z y₂ a u v w : N.Domain} (hz : N.mem z (e Z))
      (hzw : KPair_d N z a w) (hwuv : KPair_d N w u v) (hy₂ : KPair_d N y₂ a v) : N.PairMember J z y₂ (e π₂) := by
    obtain ⟨z₀, hz₀, rfl⟩ := (he Z z).mp hz
    obtain ⟨y₂₀, _, hzy₂₀⟩ := hπ₂.2.2 z₀ hz₀
    obtain ⟨_, _, _, _, _, hzw₀, hwuv₀, hy₂₀⟩ := (gπ₂ z₀ y₂₀).mp hzy₂₀
    obtain ⟨rfl, rfl⟩ := kpair_injective_l N (image_kpair_l e he hzw₀) hzw
    obtain ⟨_, rfl⟩ := kpair_injective_l N (image_kpair_l e he hwuv₀) hwuv
    exact kpair_unique_l N hN.1 (image_kpair_l e he hy₂₀) hy₂ ▸
      (image_entries_l e he hπ₂.1.1 (e z₀) (e y₂₀)).mpr ⟨z₀, y₂₀, hzy₂₀, rfl, rfl⟩
  have rec₁ : Fseq_recode_d J (e π₁) r' q₁' := ⟨fq₁'.1.1, fun i y₁ =>
    ⟨fun hiy₁ => by
      obtain ⟨z, hzZ, hiz⟩ := fr'.2.2 i (fq₁'.input_mem_of_pairMember hiy₁)
      obtain ⟨_, a, u, v, w, hia, hiu, _, hwu, hza⟩ := (gr' i z).mp hiz
      obtain ⟨y₁', a', hiy₁', hy₁'⟩ := (right₁.2 i u).mp hiu
      subst (fq₁'.1.2 i y₁' y₁ hiy₁' hiy₁)
      subst (left₁'.1.1.2 i a' a ((left₁'.2 i a').mpr ⟨y₁', u, hiy₁', hy₁'⟩) hia)
      exact ⟨z, hiz, edge_π₁ hzZ hza hwu hy₁'⟩,
     fun ⟨z, hiz, hzy₁⟩ => by
      obtain ⟨_, a, u, v, w, hia, hiu, _, hwu, hza⟩ := (gr' i z).mp hiz
      obtain ⟨y₁', a', hiy₁', hy₁'⟩ := (right₁.2 i u).mp hiu
      subst (left₁'.1.1.2 i a' a ((left₁'.2 i a').mpr ⟨y₁', u, hiy₁', hy₁'⟩) hia)
      exact hπ₁N.1.2 z y₁' y₁ (edge_π₁ (fr'.output_mem_of_pairMember hiz) hza hwu hy₁') hzy₁ ▸ hiy₁'⟩⟩
  have rec₂ : Fseq_recode_d J (e π₂) r' q₂' := ⟨fq₂'.1.1, fun i y₂ =>
    ⟨fun hiy₂ => by
      obtain ⟨z, hzZ, hiz⟩ := fr'.2.2 i (fq₂'.input_mem_of_pairMember hiy₂)
      obtain ⟨_, a, u, v, w, hia, _, hiv, hwu, hza⟩ := (gr' i z).mp hiz
      obtain ⟨y₂', a', hiy₂', hy₂'⟩ := (right₂.2 i v).mp hiv
      subst (fq₂'.1.2 i y₂' y₂ hiy₂' hiy₂)
      subst (left₂'.1.1.2 i a' a ((left₂'.2 i a').mpr ⟨y₂', v, hiy₂', hy₂'⟩) hia)
      exact ⟨z, hiz, edge_π₂ hzZ hza hwu hy₂'⟩,
     fun ⟨z, hiz, hzy₂⟩ => by
      obtain ⟨_, a, u, v, w, hia, _, hiv, hwu, hza⟩ := (gr' i z).mp hiz
      obtain ⟨y₂', a', hiy₂', hy₂'⟩ := (right₂.2 i v).mp hiv
      subst (left₂'.1.1.2 i a' a ((left₂'.2 i a').mpr ⟨y₂', v, hiy₂', hy₂'⟩) hia)
      exact hπ₂N.1.2 z y₂' y₂ (edge_π₂ (fr'.output_mem_of_pairMember hiz) hza hwu hy₂') hzy₂ ▸ hiy₂'⟩⟩
  exact rankN.no_branch_l hN hwN spaceZN treeCN fr' ((tree_inter_branch_l interN).mpr
    ⟨(pull₁N.branch_l hN hwN hπ₁N spaceZN space₁N pull₁N fr' rec₁).mpr br₁',
     (pull₂N.branch_l hN hwN hπ₂N spaceZN space₂N pull₂N fr' rec₂).mpr br₂'⟩)

/-- 基石定理 1（纯 ZFC 零大基数重解释唯一性）：同一偏序上任意两套 A-互补树包在一切泛型扩张中正树投影字面相等。 -/
theoremₛ ub_reinterpret_unique_l (hZFC : M.Models ZFC)
    {C R_C z_C ω B A Γ₁ Y₁ F₁ U₁_pos U₁_neg Γ₂ Y₂ F₂ U₂_pos U₂_neg : M.Domain}
    (trees₁ : Ub_poset_trees_d (ZFC.models_zf_l hZFC) C R_C z_C ω B A Γ₁ Y₁ F₁ U₁_pos U₁_neg)
    (trees₂ : Ub_poset_trees_d (ZFC.models_zf_l hZFC) C R_C z_C ω B A Γ₂ Y₂ F₂ U₂_pos U₂_neg)
    {g : M.Domain → Prop} (gen : Generic_d M C R_C z_C g)
    {k : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) C R_C z_C g).Domain}
    (hk : ∀ a, Gval_d M C R_C z_C g a (k a)) :
    let hE := preserves_zf_l trees₁.order (ZFC.models_zf_l hZFC) gen
    let IE := kp_pair_l (ZF.modelsKP hE)
    ∀ x, Tp_projection_d IE (k ω) (k ω) (k Y₁) (k F₁) (k U₁_pos) x ↔
         Tp_projection_d IE (k ω) (k ω) (k Y₂) (k F₂) (k U₂_pos) x := by
  let hZF := ZFC.models_zf_l hZFC
  let hE := preserves_zf_l trees₁.order hZF gen
  obtain ⟨p, hp⟩ := gen.inhabited
  obtain ⟨k₀, kc, kf, ki⟩ := check_map_l trees₁.order hZF gen hp
  have eqk : k₀ = k := funext fun a => (gval_check_map_l trees₁.order hZF gen hp k₀ kc a (k a)).mp (hk a)
  subst k₀
  have cov₁ := trees₁.force_cover.cover_extension_l hZF trees₁.order gen hk
  have cov₂ := trees₂.force_cover.cover_extension_l hZF trees₁.order gen hk
  have out₁₂ := tp_disjoint_outward_l hZFC hE k ki kf trees₁.omega
    trees₁.pair trees₁.space trees₁.tree_pos trees₂.pair trees₂.space trees₂.tree_neg
    fun x h₁ h₂ => ((trees₂.proj_neg x).mp h₂).2 ((trees₁.proj_pos x).mp h₁)
  have out₂₁ := tp_disjoint_outward_l hZFC hE k ki kf trees₁.omega
    trees₂.pair trees₂.space trees₂.tree_pos trees₁.pair trees₁.space trees₁.tree_neg
    fun x h₂ h₁ => ((trees₁.proj_neg x).mp h₁).2 ((trees₂.proj_pos x).mp h₂)
  refine fun x => ⟨fun h₁ => ?_, fun h₂ => ?_⟩
  · obtain ⟨_, _, _, fx, _⟩ := h₁; exact (cov₂ x fx).elim id fun h₂_neg => (out₁₂ x h₁ h₂_neg).elim
  · obtain ⟨_, _, _, fx, _⟩ := h₂; exact (cov₁ x fx).elim id fun h₁_neg => (out₂₁ x h₂ h₁_neg).elim

/-- 纯集合力迫覆盖谓词的一阶公式表示（语义端零 hZF 参数，通过 force_at_anchor_sat_l 闭合）。 -/
attribute [local simp] td_cover0_closed_l in
set_predicate existing Ub_force_cover_d / ub_force_cover_m (C R_C z_C ω Y F U_pos U_neg) in M
    using td_cover0_m, td_cover0_closed_l satisfies ub_force_cover_read_l :=
  ⟪∀ p ∈ C, p ≠ z_C → ∀ t0 t1 t2 t3 t4 t5 t6 t7,
    check_sat_l(p, ω, t0) → check_sat_l(p, ω, t1) → check_sat_l(p, Y, t2) →
    check_sat_l(p, F, t3) → check_sat_l(p, U_pos, t4) → check_sat_l(p, Y, t5) →
    check_sat_l(p, F, t6) → check_sat_l(p, U_neg, t7) →
    force_at_anchor_sat_l[td_cover0_m] (rowₛ[t0, t1, t2, t3, t4, t5, t6, t7], C, R_C, z_C, p, C)⟫

theoremₛ ub_force_cover_sat_l (hE : Extensional M) {d} (ρ : Env M d)
    (C R_C z_C ω Y F U_pos U_neg : Term d) :
    Formula.satisfies ρ (ub_force_cover_m C R_C z_C ω Y F U_pos U_neg) ↔
      Ub_force_cover_d (C.eval ρ) (R_C.eval ρ) (z_C.eval ρ) (ω.eval ρ)
        (Y.eval ρ) (F.eval ρ) (U_pos.eval ρ) (U_neg.eval ρ) := by
  rw [ub_force_cover_read_l hE]
  unfold Ub_force_cover_d
  constructor
  · intro h p hp hne η hck
    have hraw := h p hp hne (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3)
      (η.bound 4) (η.bound 5) (η.bound 6) (η.bound 7)
      (hck 0) (hck 1) (hck 2) (hck 3) (hck 4) (hck 5) (hck 6) (hck 7)
    exact (forces_env_l hE td_cover0_m td_cover0_closed_l _ η (by rowₛ) p).mp hraw
  · intro h p hp hne t0 t1 t2 t3 t4 t5 t6 t7 c0 c1 c2 c3 c4 c5 c6 c7
    let η : Env M 8 := ⟨[t0, t1, t2, t3, t4, t5, t6, t7].get, fun _ => C.eval ρ⟩
    have hck : ∀ i : Fin 8, Check_d M p
        ([ω.eval ρ, ω.eval ρ, Y.eval ρ, F.eval ρ, U_pos.eval ρ, Y.eval ρ, F.eval ρ, U_neg.eval ρ].get i)
        (η.bound i) :=
      Fin.cases c0 (Fin.cases c1 (Fin.cases c2 (Fin.cases c3
        (Fin.cases c4 (Fin.cases c5 (Fin.cases c6 (Fin.cases c7 fun i => Fin.elim0 i)))))))
    exact (forces_env_l hE td_cover0_m td_cover0_closed_l η _ (by rowₛ) p).mp (h p hp hne η hck)

/-- 无处稠密集：N ⊆ X 且每个非空开集 U ∈ τ 都包含与 N 不交的非空开子集 V ∈ τ（纯 IsDelta0）。 -/
set_predicate Tp_nwd_d / tp_nwd_m (X τ N) in M :=
  ⟪N ⊆ X ∧ ∀ U ∈ τ, (∃ x ∈ U, ¬ ⊥) →
    ∃ V ∈ τ, (∃ y ∈ V, ¬ ⊥) ∧ V ⊆ U ∧ ∀ y ∈ V, y ∉ N⟫

theoremₛ tp_nwd_delta_l {d} (X τ N : Term d) : (tp_nwd_m X τ N).IsDelta0 :=
  .conj (.atom _ _ _) (.forallMem _ (.imp (.existsMem _ (.neg .falsum))
    (.existsMem _ (.conj (.existsMem _ (.neg .falsum))
      (.conj (.atom _ _ _) (.forallMem _ (.neg (.mem _ _))))))))

/-- 贫集（第一纲集）：由模型内部 ω 索引的一列无处稠密集覆盖的子集 S ⊆ X（纯 Σ₁，不量化 𝒫(X)）。 -/
set_predicate Tp_meager_d / tp_meager_m (ω X τ S) in M :=
  ⟪S ⊆ X ∧ ∃ D F, fn0_sat_l(ω, D, F) ∧ (∀ N ∈ D, Tp_nwd_d(X, τ, N)) ∧
    ∀ x ∈ S, ∃ m ∈ ω, ∃ N ∈ D, rd_entry0_sat_l(m, N, F) ∧ x ∈ N⟫

/-- Baire 性质：存在开集 O ∈ τ 使对称差 E △ O 包含于某个贫集 S。 -/
set_predicate Tp_bp_d / tp_bp_m (ω X τ E) in M :=
  ⟪E ⊆ X ∧ ∃ O ∈ τ, ∃ S, (∀ x, ((x ∈ E ∧ x ∉ O) ∨ (x ∈ O ∧ x ∉ E)) → x ∈ S) ∧
    Tp_meager_d(ω, X, τ, S)⟫

/-- 5 参标准拓扑泛 Baire 定义：直接复用 Top_d 与 Topology.Tp_cont_d，零重复定义连续性。 -/
structure Ub_top_d (hZF : M.Models ZF) (ω B τB A : M.Domain) : Prop where
  baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B
  top_baire : Top_d B τB
  sub : M.MemberSubset A B
  pullback : ∀ X τX f E, Top_d X τX →
    Topology.Tp_cont_d (kp_pair_l (ZF.modelsKP hZF)) X B τX τB f →
    (∀ x, M.mem x E ↔ M.mem x X ∧ ∃ y, M.mem y A ∧
      M.PairMember (kp_pair_l (ZF.modelsKP hZF)) x y f) →
    Tp_bp_d ω X τX E

theoremₛ tp_nwd_mono_l {X τ N K : M.Domain} (hN : Tp_nwd_d X τ N)
    (hKN : M.MemberSubset K N) : Tp_nwd_d X τ K :=
  ⟨fun x hx => hN.1 x (hKN x hx), fun U hU hne =>
    (hN.2 U hU hne).imp fun V ⟨hV, hneV, hVU, hdisj⟩ =>
      ⟨hV, hneV, hVU, fun y hyV hyK => hdisj y hyV (hKN y hyK)⟩⟩

/-- 两个无处稠密集的二元并仍无处稠密（纯逻辑 + Top_d，无需奇偶算术即可合并贫集）。 -/
theoremₛ tp_nwd_union_l {X τ N₁ N₂ N : M.Domain}
    (h₁ : Tp_nwd_d X τ N₁) (h₂ : Tp_nwd_d X τ N₂)
    (hU : M.IsUnionOfTwo N N₁ N₂) : Tp_nwd_d X τ N := by
  refine ⟨fun x hx => ((hU x).mp hx).elim (h₁.1 x) (h₂.1 x), fun U hu hne => ?_⟩
  obtain ⟨V₁, hV₁, ⟨y₁, hy₁⟩, hV₁U, hd₁⟩ := h₁.2 U hu ⟨hne.choose, hne.choose_spec.1, trivial⟩
  obtain ⟨V₂, hV₂, hne₂, hV₂V₁, hd₂⟩ := h₂.2 V₁ hV₁ ⟨y₁, hy₁, trivial⟩
  exact ⟨V₂, hV₂, hne₂, fun z hz => hV₁U z (hV₂V₁ z hz), fun z hz hzN =>
    ((hU z).mp hzN).elim (hd₁ z (hV₂V₁ z hz)) (hd₂ z hz)⟩

/-- 任意开集 W ∈ τ 的闭包边界 L \ W 无处稠密。 -/
theoremₛ tp_closure_diff_nwd_l (hZF : M.Models ZF) {X τ W L N : M.Domain}
    (hτ : Top_d X τ) (hW : M.mem W τ)
    (hWL : M.MemberSubset W L)
    (hL : ∀ x, M.mem x L ↔ M.mem x X ∧ Tp_closure_point_d τ W x)
    (hN : ∀ x, M.mem x N ↔ M.mem x L ∧ ¬ M.mem x W) : Tp_nwd_d X τ N := by
  classical
  refine ⟨fun x hx => ((hL x).mp ((hN x).mp hx).1).1, fun U hU ⟨x₀, hx₀, _⟩ => ?_⟩
  by_cases hhit : ∃ y, M.mem y U ∧ M.mem y W
  · obtain ⟨y, hyU, hyW⟩ := hhit
    obtain ⟨V, hV_iff, hVτ⟩ := hτ.2.2.2.1 U W hU hW
    exact ⟨V, hVτ, ⟨y, (hV_iff y).mpr ⟨hyU, hyW⟩, trivial⟩,
      fun z hz => ((hV_iff z).mp hz).1,
      fun z hz hzN => ((hN z).mp hzN).2 ((hV_iff z).mp hz).2⟩
  · refine ⟨U, hU, ⟨x₀, hx₀, trivial⟩, fun _ h => h, fun z hzU hzN => ?_⟩
    obtain ⟨y, hyW, hyU⟩ := ((hL z).mp ((hN z).mp hzN).1).2 U hU hzU
    exact hhit ⟨y, hyU, hyW⟩

/-- 单个无处稠密集由常值 ω-序列直接认证为贫集。 -/
theoremₛ tp_nwd_meager_l (hZF : M.Models ZF) {ω X τ N : M.Domain}
    (hw : M.IsOmega ω) (hN : Tp_nwd_d X τ N) : Tp_meager_d ω X τ N := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  letₛ D := ⟪{N, N}⟫
  have hND : M.mem N D := (hD N).mpr (Or.inl rfl)
  obtainₛ F, hF, _ := ⟪ω ↦ N⟫ using I via hND
  exact ⟨hN.1, D, F, fn0_of_function_l hKP hF,
    fun K hK => (((hD K).mp hK).elim id id) ▸ hN,
    fun x hx => hw.1.1.elim fun z₀ ⟨_, hz₀ω⟩ =>
      (hF.2.2 z₀ hz₀ω).elim fun K ⟨hKD, hzK⟩ =>
        ⟨z₀, hz₀ω, K, hKD, hzK, (((hD K).mp hKD).elim id id) ▸ hx⟩⟩

theoremₛ tp_meager_empty_l (hZF : M.Models ZF) {ω X τ e : M.Domain}
    (hw : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e) : Tp_meager_d ω X τ e :=
  tp_nwd_meager_l hZF hw ⟨fun x hx => (he x hx).elim,
    fun U hU hne => ⟨U, hU, hne, fun _ h => h, fun y _ hye => he y hye⟩⟩

theoremₛ tp_meager_mono_l {ω X τ S T : M.Domain}
    (hS : Tp_meager_d ω X τ S) (hTS : M.MemberSubset T S) : Tp_meager_d ω X τ T :=
  ⟨fun x hx => hS.1 x (hTS x hx), hS.2.imp fun D h => h.imp fun F ⟨hF, hnwd, hcov⟩ =>
    ⟨hF, hnwd, fun x hx => hcov x (hTS x hx)⟩⟩

/-- 两个贫集的二元并仍为贫集（逐位取 F₁(m) ∪ F₂(m)，零算术开销）。 -/
theoremₛ tp_meager_union_l (hZF : M.Models ZF) {ω X τ S₁ S₂ S : M.Domain}
    (h₁ : Tp_meager_d ω X τ S₁) (h₂ : Tp_meager_d ω X τ S₂)
    (hU : M.IsUnionOfTwo S S₁ S₂) : Tp_meager_d ω X τ S := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain ⟨hS₁X, D₁, F₁, hF₁, hnwd₁, hcov₁⟩ := h₁
  obtain ⟨hS₂X, D₂, F₂, hF₂, hnwd₂, hcov₂⟩ := h₂
  letₛ P := ⟪𝒫(X)⟫
  letₛ D := ⟪N ∈ P | Tp_nwd_d(X, τ, N)⟫
  let ρ : Env M 4 := envₛ[D₁, F₁, D₂, F₂]
  let φ : BinarySchema 4 := {
    code := closedₛ .existsE (.existsE
      (.conj (.mem (.bound 1) (.bound 4))
        (.conj (.mem .newest (.bound 6))
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 5))
            (.conj (rd_entry0_m (.bound 3) .newest (.bound 7))
              (.forallE (.iff (.mem .newest (.bound 3))
                (.disj (.mem .newest (.bound 2)) (.mem .newest (.bound 1)))))))))) }
  have sat m N : φ.denote ρ m N ↔
      ∃ N₁ N₂, M.mem N₁ D₁ ∧ M.mem N₂ D₂ ∧ Rd_entry_d m N₁ F₁ ∧ Rd_entry_d m N₂ F₂ ∧
        M.IsUnionOfTwo N N₁ N₂ := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1, Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest]
    rfl
  obtainₛ (point) F, hF_fn, gF := ⟪m ∈ ω ↦ N ∈ D | sat(m, N)⟫ using I
  case value =>
    intro m hm
    obtain ⟨N₁, hN₁D, hm₁⟩ := hF₁.2.1 m hm
    obtain ⟨N₂, hN₂D, hm₂⟩ := hF₂.2.1 m hm
    letₛ N := ⟪N₁ ∪ N₂⟫
    have hNnwd : Tp_nwd_d X τ N := tp_nwd_union_l (hnwd₁ N₁ hN₁D) (hnwd₂ N₂ hN₂D) hN
    refine ⟨N, (hD N).mpr ⟨(hP N).mpr hNnwd.1, hNnwd⟩,
      ⟨N₁, N₂, hN₁D, hN₂D, hm₁, hm₂, hN⟩, ?_⟩
    rintro N' ⟨N₁', N₂', hN₁D', hN₂D', hm₁', hm₂', hN'⟩
    have e₁ : N₁' = N₁ := hF₁.2.2 m hm N₁' hN₁D' N₁ hN₁D hm₁' hm₁
    have e₂ : N₂' = N₂ := hF₂.2.2 m hm N₂' hN₂D' N₂ hN₂D hm₂' hm₂
    subst e₁ e₂
    exact hZF.1.eq_of_same_members N' N fun z => (hN' z).trans (hN z).symm
  refine ⟨fun x hx => ((hU x).mp hx).elim (hS₁X x) (hS₂X x),
    D, F, fn0_of_function_l hKP hF_fn, fun N hND => ((hD N).mp hND).2, fun x hx => ?_⟩
  rcases (hU x).mp hx with hx₁ | hx₂
  · obtain ⟨m, hm, N₁, hN₁D, hm₁, hxN₁⟩ := hcov₁ x hx₁
    obtain ⟨N, hND, hmN⟩ := hF_fn.2.2 m hm
    obtain ⟨_, N₁', N₂', hN₁D', _, hm₁', _, hN_un⟩ := (gF m N).mp hmN
    have e₁ : N₁ = N₁' := hF₁.2.2 m hm N₁ hN₁D N₁' hN₁D' hm₁ hm₁'
    exact ⟨m, hm, N, hND, hmN, (hN_un x).mpr (Or.inl (e₁ ▸ hxN₁))⟩
  · obtain ⟨m, hm, N₂, hN₂D, hm₂, hxN₂⟩ := hcov₂ x hx₂
    obtain ⟨N, hND, hmN⟩ := hF_fn.2.2 m hm
    obtain ⟨_, N₁', N₂', _, hN₂D', _, hm₂', hN_un⟩ := (gF m N).mp hmN
    have e₂ : N₂ = N₂' := hF₂.2.2 m hm N₂ hN₂D N₂' hN₂D' hm₂ hm₂'
    exact ⟨m, hm, N, hND, hmN, (hN_un x).mpr (Or.inr (e₂ ▸ hxN₂))⟩

/-- 免 Zorn 统一局部 Banach 纲定理：一步函数替换 W_α = V_α \ cl(⋃_{β∈α} V_β) + hκ.least_eq_l，
零 Zorn、零 recursiveSequence、零 ω 奇偶移位，兼容一切非标准 ω 与非第二可数空间。 -/
theoremₛ tp_banach_local_meager_l (hZFC : M.Models ZFC) {ω X τ S : M.Domain}
    (hw : M.IsOmega ω) (hτ : Top_d X τ) (hSX : M.MemberSubset S X) :
    ∃ G_fam U_S T_S,
      (∀ V, M.mem V G_fam ↔ M.mem V τ ∧
        ∃ T, (∀ x, M.mem x T ↔ M.mem x V ∧ M.mem x S) ∧ Tp_meager_d ω X τ T) ∧
      M.IsUnionOf U_S G_fam ∧ M.mem U_S τ ∧
      (∀ x, M.mem x T_S ↔ M.mem x U_S ∧ M.mem x S) ∧
      Tp_meager_d ω X τ T_S := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  letₛ G_fam := ⟪V ∈ τ | ∃ T, (∀ x, x ∈ T ↔ x ∈ V ∧ x ∈ S) ∧ Tp_meager_d(ω, X, τ, T)⟫
  have hG_sub : M.MemberSubset G_fam τ := fun V hV => ((hG_fam V).mp hV).1
  obtain ⟨U_S, hU_union, hU_open⟩ := hτ.2.2.2.2 G_fam hG_sub
  letₛ T_S := ⟪x ∈ U_S | x ∈ S⟫
  refine ⟨G_fam, U_S, T_S, hG_fam, hU_union, hU_open, hT_S, ?_⟩
  by_cases hneG : ∃ V, M.mem V G_fam
  · obtain ⟨κ, E_en, hκ, hE_fn, hE_onto⟩ := ZFC.ordinal_enum_l hZFC I G_fam
    let ρW : Env M 3 := envₛ[X, τ, E_en]
    let φW : BinarySchema 3 := {
      code := closedₛ .existsE (.existsE (.existsE (.existsE
        (.conj (rd_entry0_m (.bound 5) (.bound 3) (.bound 6))
          (.conj (.forallE (.iff (.mem .newest (.bound 3))
              (.existsMem (.bound 6) (.existsE
                (.conj (rd_entry0_m (.bound 1) .newest (.bound 8)) (.mem (.bound 2) .newest))))))
            (.conj (.forallE (.iff (.mem .newest (.bound 2))
                (.conj (.mem .newest (.bound 7)) (tp_closure_point_m (.bound 8) (.bound 3) .newest))))
              (.conj (.mem .newest (.bound 7))
                (.conj (.forallE (.iff (.mem .newest (.bound 1))
                    (.conj (.mem .newest (.bound 7)) (.neg (.mem .newest (.bound 2))))))
                  (.forallE (.iff (.mem .newest (.bound 5))
                    (.conj (.mem .newest (.bound 4)) (.mem .newest (.bound 1))))))))))))) }
    have satW α Wα : φW.denote ρW α Wα ↔
        ∃ Vα Pα Lα Oα, M.PairMember I α Vα E_en ∧
          (∀ x, M.mem x Pα ↔ ∃ β, M.mem β α ∧ ∃ Vβ, M.PairMember I β Vβ E_en ∧ M.mem x Vβ) ∧
          (∀ x, M.mem x Lα ↔ M.mem x X ∧ Tp_closure_point_d τ Pα x) ∧
          M.mem Oα τ ∧ (∀ x, M.mem x Oα ↔ M.mem x X ∧ ¬ M.mem x Lα) ∧
          (∀ x, M.mem x Wα ↔ M.mem x Vα ∧ M.mem x Oα) := by
      simp only [φW, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
        Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1,
        tp_closure_point_sat_l, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      rfl
    obtainₛ (point) W_map, hW_fn, gW := ⟪α ∈ κ ↦ Wα ∈ τ | satW(α, Wα)⟫ using I
    case value =>
      intro α hα
      obtain ⟨Vα, hVαG, hαV⟩ := hE_fn.2.2 α hα
      letₛ Pα := ⟪x ∈ X | ∃ β ∈ α, ∃ Vβ, ⟨β, Vβ⟩[_] ∈ E_en ∧ x ∈ Vβ⟫ using I
      have hPα_iff x : M.mem x Pα ↔
          ∃ β, M.mem β α ∧ ∃ Vβ, M.PairMember I β Vβ E_en ∧ M.mem x Vβ :=
        (hPα x).trans ⟨And.right, fun ⟨β, hβα, Vβ, hβV, hxV⟩ =>
          ⟨hτ.1 Vβ (hG_sub Vβ (hE_fn.output_mem_of_pairMember hβV)) x hxV, β, hβα, Vβ, hβV, hxV⟩⟩
      obtain ⟨Lα, ⟨_, Oα, hOατ, hOα⟩, _, hLα⟩ :=
        Topology.tp_closure_l hZF hτ (fun x hx => ((hPα x).mp hx).1)
      obtain ⟨Wα, hWα, hWατ⟩ := hτ.2.2.2.1 Vα Oα (hG_sub Vα hVαG) hOατ
      refine ⟨Wα, hWατ, ⟨Vα, Pα, Lα, Oα, hαV, hPα_iff, hLα, hOατ, hOα, hWα⟩, ?_⟩
      rintro Wα' ⟨Vα', Pα', Lα', Oα', hαV', hPα', hLα', _, hOα', hWα'⟩
      have eV : Vα' = Vα := hE_fn.1.2 α Vα' Vα hαV' hαV
      subst eV
      have eP : Pα' = Pα := hZF.1.eq_of_same_members Pα' Pα fun x => (hPα' x).trans (hPα_iff x).symm
      subst eP
      have eL : Lα' = Lα := hZF.1.eq_of_same_members Lα' Lα fun x => (hLα' x).trans (hLα x).symm
      subst eL
      have eO : Oα' = Oα := hZF.1.eq_of_same_members Oα' Oα fun x => (hOα' x).trans (hOα x).symm
      subst eO
      exact hZF.1.eq_of_same_members Wα' Wα fun x => (hWα' x).trans (hWα x).symm
    have disjW {α γ Wα Wγ x} (hαW : M.PairMember I α Wα W_map) (hγW : M.PairMember I γ Wγ W_map)
        (hxα : M.mem x Wα) (hxγ : M.mem x Wγ) : α = γ := by
      obtain ⟨hα, Vα, Pα, Lα, Oα, hαV, hPα, hLα, _, hOα, hWα⟩ := (gW α Wα).mp hαW
      obtain ⟨hγ, Vγ, Pγ, Lγ, Oγ, hγV, hPγ, hLγ, _, hOγ, hWγ⟩ := (gW γ Wγ).mp hγW
      rcases hκ.compare_eq_l hZF.1 hα hγ with rfl | hαγ | hγα
      · rfl
      · have hxPγ : M.mem x Pγ := (hPγ x).mpr ⟨α, hαγ, Vα, hαV, ((hWα x).mp hxα).1⟩
        have hxLγ : M.mem x Lγ := (hLγ x).mpr
          ⟨hτ.1 Wγ (hW_fn.output_mem_of_pairMember hγW) x hxγ, fun U _ hxU => ⟨x, hxPγ, hxU⟩⟩
        exact (((hOγ x).mp ((hWγ x).mp hxγ).2).2 hxLγ).elim
      · have hxPα : M.mem x Pα := (hPα x).mpr ⟨γ, hγα, Vγ, hγV, ((hWγ x).mp hxγ).1⟩
        have hxLα : M.mem x Lα := (hLα x).mpr
          ⟨hτ.1 Wα (hW_fn.output_mem_of_pairMember hαW) x hxα, fun U _ hxU => ⟨x, hxPα, hxU⟩⟩
        exact (((hOα x).mp ((hWα x).mp hxα).2).2 hxLα).elim
    letₛ W_fam := ⟪ranₛ(W_map)⟫
    have hW_fam_sub : M.MemberSubset W_fam τ := fun W hW =>
      ((hW_fam W).mp hW).elim fun α hαW => hW_fn.output_mem_of_pairMember hαW
    obtain ⟨W_tot, hW_tot_un, hW_tot_open⟩ := hτ.2.2.2.2 W_fam hW_fam_sub
    obtain ⟨L_tot, _, hW_tot_subL, hL_tot⟩ :=
      Topology.tp_closure_l hZF hτ (hτ.1 W_tot hW_tot_open)
    letₛ N_bd := ⟪x ∈ L_tot | x ∉ W_tot⟫
    have hN_bd_nwd : Tp_nwd_d X τ N_bd :=
      tp_closure_diff_nwd_l hZF hτ hW_tot_open hW_tot_subL hL_tot hN_bd
    have hUS_sub_L : M.MemberSubset U_S L_tot := by
      intro x hxUS
      refine (hL_tot x).mpr ⟨hτ.1 U_S hU_open x hxUS, fun U hUτ hxU => ?_⟩
      obtain ⟨V₀, hV₀G, hxV₀⟩ := (hU_union x).mp hxUS
      obtain ⟨α₀, hα₀, hα₀V⟩ := hE_onto V₀ hV₀G
      letₛ J := ⟪α ∈ κ | ∃ Vα, ⟨α, Vα⟩[_] ∈ E_en ∧ ∃ y ∈ U, y ∈ Vα⟫ using I
      obtain ⟨α_m, hα_mJ, hmin⟩ := hκ.least_eq_l hZF.1 (fun α h => ((hJ α).mp h).1)
        ⟨α₀, (hJ α₀).mpr ⟨hα₀, V₀, hα₀V, x, hxU, hxV₀⟩⟩
      obtain ⟨hα_m, Vm, hmV, y, hyU, hyVm⟩ := (hJ α_m).mp hα_mJ
      obtain ⟨Wm, hmτ, hmW⟩ := hW_fn.2.2 α_m hα_m
      obtain ⟨_, Vm', Pm, Lm, Om, hmV', hPm, hLm, _, hOm, hWm⟩ := (gW α_m Wm).mp hmW
      have eVm : Vm' = Vm := hE_fn.1.2 α_m Vm' Vm hmV' hmV
      subst eVm
      have hy_not_Lm : ¬ M.mem y Lm := by
        intro hyLm
        obtain ⟨U_int, hU_int, hU_intτ⟩ := hτ.2.2.2.1 U Vm' hUτ (hG_sub Vm' (hE_fn.output_mem_of_pairMember hmV'))
        obtain ⟨z, hzPm, hzInt⟩ := ((hLm y).mp hyLm).2 U_int hU_intτ ((hU_int y).mpr ⟨hyU, hyVm⟩)
        obtain ⟨β, hβα, Vβ, hβV, hzVβ⟩ := (hPm z).mp hzPm
        have hβJ : M.mem β J := (hJ β).mpr
          ⟨hκ.transitive α_m hα_m β hβα, Vβ, hβV, z, ((hU_int z).mp hzInt).1, hzVβ⟩
        rcases hmin β hβJ with rfl | hlt
        · exact KP.mem_irrefl_d hKP β hβα
        · exact KP.mem_irrefl_d hKP β ((hκ.mem hα_m).transitive β hβα α_m hlt)
      have hyWm : M.mem y Wm := (hWm y).mpr ⟨hyVm, (hOm y).mpr ⟨hτ.1 U hUτ y hyU, hy_not_Lm⟩⟩
      exact ⟨y, (hW_tot_un y).mpr ⟨Wm, (hW_fam Wm).mpr ⟨α_m, hmW⟩, hyWm⟩, hyU⟩
    letₛ P_X := ⟪𝒫(X)⟫
    letₛ D_nwd := ⟪N ∈ P_X | Tp_nwd_d(X, τ, N)⟫
    obtainₛ F_sp, hF_sp := ⟪ω ⟶ D_nwd⟫ using I
    let ρU : Env M 4 := envₛ[ω, D_nwd, S, W_map]
    let φU : BinarySchema 4 := {
      code := closedₛ .existsE
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 6))
          (.forallMem .newest (.imp (.mem .newest (.bound 6))
            (.existsMem (.bound 4) (.existsMem (.bound 6)
              (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (.mem (.bound 2) .newest))))))) }
    have satU α Fα : φU.denote ρU α Fα ↔
        ∃ Wα, M.PairMember I α Wα W_map ∧
          ∀ x, M.mem x Wα → M.mem x S →
            ∃ m, M.mem m ω ∧ ∃ N, M.mem N D_nwd ∧ Rd_entry_d m N Fα ∧ M.mem x N := by
      simp only [φU, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_existsMem_iff,
        Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1, Definitional.Term.eval_weaken,
        Definitional.Term.eval_newest]
      rfl
    obtain ⟨Φ, hΦ_fn, hΦ_spec⟩ := ZFC.uniformize_formula_l I hZFC φU ρU (X := κ) (Y := F_sp) (by
      intro α hα
      obtain ⟨Wα, _, hαW⟩ := hW_fn.2.2 α hα
      obtain ⟨_, Vα, _, _, _, hαV, _, _, _, _, hWα⟩ := (gW α Wα).mp hαW
      obtain ⟨_, Tα, hTα, _, D₀, F₀, hF₀, hnwd₀, hcov₀⟩ :=
        (hG_fam Vα).mp (hE_fn.output_mem_of_pairMember hαV)
      have hD₀_sub : M.MemberSubset D₀ D_nwd := fun N hN =>
        (hD_nwd N).mpr ⟨(hP_X N).mpr (hnwd₀ N hN).1, hnwd₀ N hN⟩
      exact ⟨F₀, (hF_sp F₀).mpr (fn0_function_l hKP (hF₀.mono_target_l hD₀_sub)),
        (satU α F₀).mpr ⟨Wα, hαW, fun x hxW hxS =>
          (hcov₀ x ((hTα x).mpr ⟨((hWα x).mp hxW).1, hxS⟩)).imp fun m ⟨hm, N, hND₀, hmN, hxN⟩ =>
            ⟨hm, N, hD₀_sub N hND₀, hmN, hxN⟩⟩⟩)
    let ρM : Env M 6 := envₛ[X, κ, W_map, D_nwd, Φ, N_bd]
    let φM : BinarySchema 6 := {
      code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
        (.disj (.mem .newest (.bound 8))
          (.conj (.mem .newest (.bound 3))
            (.existsMem (.bound 4) (.existsE (.existsE (.existsMem (.bound 8)
              (.conj (rd_entry0_m (.bound 3) (.bound 2) (.bound 8))
                (.conj (.mem (.bound 4) (.bound 2))
                  (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 10))
                    (.conj (rd_entry0_m (.bound 6) .newest (.bound 1))
                      (.mem (.bound 4) .newest)))))))))))) }
    have satM m N' : φM.denote ρM m N' ↔
        ∀ x, M.mem x N' ↔ M.mem x N_bd ∨
          (M.mem x X ∧ ∃ α, M.mem α κ ∧ ∃ Wα Fα, ∃ N, M.mem N D_nwd ∧
            M.PairMember I α Wα W_map ∧ M.mem x Wα ∧
            M.PairMember I α Fα Φ ∧ Rd_entry_d m N Fα ∧ M.mem x N) := by
      simp only [φM, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
        Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1,
        Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      rfl
    obtainₛ (point) F_fin, hF_fin, gF_fin := ⟪m ∈ ω ↦ N' ∈ D_nwd | satM(m, N')⟫ using I
    case value =>
      intro m hm
      letₛ Mm := ⟪x ∈ X | ∃ α ∈ κ, ∃ Wα Fα, ∃ N ∈ D_nwd,
        ⟨α, Wα⟩[_] ∈ W_map ∧ x ∈ Wα ∧ ⟨α, Fα⟩[_] ∈ Φ ∧ ⟨m, N⟩[_] ∈ Fα ∧ x ∈ N⟫ using I
      have hMm_nwd : Tp_nwd_d X τ Mm := by
        refine ⟨fun x hx => ((hMm x).mp hx).1, fun U hUτ ⟨x₀, hx₀, _⟩ => ?_⟩
        by_cases hhit : ∃ α, M.mem α κ ∧ ∃ Wα, M.PairMember I α Wα W_map ∧ ∃ y, M.mem y U ∧ M.mem y Wα
        · obtain ⟨α, hα, Wα, hαW, y, hyU, hyWα⟩ := hhit
          obtain ⟨U₁, hU₁, hU₁τ⟩ := hτ.2.2.2.1 U Wα hUτ (hW_fn.output_mem_of_pairMember hαW)
          obtain ⟨Fα, hFα_sp, hαF⟩ := hΦ_fn.2.2 α hα
          obtain ⟨Nα, hNαD, hmNα⟩ := ((hF_sp Fα).mp hFα_sp).2.2 m hm
          obtain ⟨V, hVτ, hneV, hVU₁, hdisjV⟩ :=
            (((hD_nwd Nα).mp hNαD).2).2 U₁ hU₁τ ⟨y, (hU₁ y).mpr ⟨hyU, hyWα⟩, trivial⟩
          refine ⟨V, hVτ, hneV, fun z hz => ((hU₁ z).mp (hVU₁ z hz)).1, fun z hzV hzMm => ?_⟩
          obtain ⟨_, γ, _, Wγ, Fγ, Nγ, _, hγW, hzWγ, hγF, hmNγ, hzNγ⟩ := (hMm z).mp hzMm
          have eγ : γ = α := disjW hγW hαW hzWγ ((hU₁ z).mp (hVU₁ z hzV)).2
          subst eγ
          have eF : Fγ = Fα := hΦ_fn.1.2 γ Fγ Fα hγF hαF
          subst eF
          have eN : Nγ = Nα := ((hF_sp Fγ).mp hFα_sp).1.2 m Nγ Nα hmNγ hmNα
          exact hdisjV z hzV (eN ▸ hzNγ)
        · refine ⟨U, hUτ, ⟨x₀, hx₀, trivial⟩, fun _ h => h, fun z hzU hzMm => ?_⟩
          obtain ⟨_, α, hα, Wα, _, _, _, hαW, hzWα, _⟩ := (hMm z).mp hzMm
          exact hhit ⟨α, hα, Wα, hαW, z, hzU, hzWα⟩
      letₛ N' := ⟪N_bd ∪ Mm⟫
      have hN'_nwd : Tp_nwd_d X τ N' := tp_nwd_union_l hN_bd_nwd hMm_nwd hN'
      have hN'_sat : ∀ x, M.mem x N' ↔ _ := fun x =>
        (hN' x).trans (or_congr_right (hMm x))
      refine ⟨N', (hD_nwd N').mpr ⟨(hP_X N').mpr hN'_nwd.1, hN'_nwd⟩, hN'_sat, ?_⟩
      intro N'' hN''
      exact hZF.1.eq_of_same_members N'' N' fun x => (hN'' x).trans (hN'_sat x).symm
    refine ⟨fun x hx => hSX x ((hT_S x).mp hx).2,
      D_nwd, F_fin, fn0_of_function_l hKP hF_fin, fun N hN => ((hD_nwd N).mp hN).2, fun x hxTS => ?_⟩
    obtain ⟨hxUS, hxS⟩ := (hT_S x).mp hxTS
    by_cases hxW : M.mem x W_tot
    · obtain ⟨Wα, hWα_fam, hxWα⟩ := (hW_tot_un x).mp hxW
      obtain ⟨α, hαW⟩ := (hW_fam Wα).mp hWα_fam
      have hα : M.mem α κ := hW_fn.input_mem_of_pairMember hαW
      obtain ⟨Fα, _, hαF⟩ := hΦ_fn.2.2 α hα
      obtain ⟨Wα', hαW', hcovα⟩ := (satU α Fα).mp (hΦ_spec α Fα hαF)
      have eW : Wα' = Wα := hW_fn.1.2 α Wα' Wα hαW' hαW
      subst eW
      obtain ⟨m, hm, N, hND, hmN, hxN⟩ := hcovα x hxWα hxS
      obtain ⟨N', hN'D, hmN'⟩ := hF_fin.2.2 m hm
      exact ⟨m, hm, N', hN'D, hmN',
        (((gF_fin m N').mp hmN').2 x).mpr
          (Or.inr ⟨hSX x hxS, α, hα, Wα', Fα, N, hND, hαW', hxWα, hαF, hmN, hxN⟩)⟩
    · obtain ⟨z₀, _, hz₀ω⟩ := hw.1.1
      obtain ⟨N', hN'D, hzN'⟩ := hF_fin.2.2 z₀ hz₀ω
      exact ⟨z₀, hz₀ω, N', hN'D, hzN',
        (((gF_fin z₀ N').mp hzN').2 x).mpr (Or.inl ((hN_bd x).mpr ⟨hUS_sub_L x hxUS, hxW⟩))⟩
  · have heTS : ∀ x, ¬ M.mem x T_S := fun x hx =>
      ((hU_union x).mp ((hT_S x).mp hx).1).elim fun V ⟨hVG, _⟩ => hneG ⟨V, hVG⟩
    exact tp_meager_empty_l hZF hw heTS

/-- 树分支及其首坐标投影的闭公式核（6 槽：[ω, Y, F, T, x, q]）。 -/
noncomputable def ub_branch_proj0_m : Formula 1 6 :=
  .conj (Formula.isFunctionFromTo kpair_convention_l (.bound 5) (.bound 0) (.bound 1))
    (.conj (branch_m (.bound 2) (.bound 3) (.bound 5))
      (Formula.isLeftFunctionProjection kpair_convention_l (.bound 4) (.bound 5) (.bound 0) (.bound 0)))

@[simp] theoremₛ ub_branch_proj0_closed_l : ub_branch_proj0_m.FreeClosed := by
  closedₛ [ub_branch_proj0_m, Formula.isFunctionFromTo, Formula.isLeftFunctionProjection]

/-- 分支截断与实数前缀包含的闭公式核（5 槽：[c_u, q_nm, c_m, c_s, τ_f]）。 -/
noncomputable def ub_cut_sub0_m : Formula 1 5 :=
  .conj (Formula.isRestriction kpair_convention_l (.bound 0) (.bound 1) (.bound 2))
    (Formula.subset (.bound 3) (.bound 4))

@[simp] theoremₛ ub_cut_sub0_closed_l : ub_cut_sub0_m.FreeClosed := by
  closedₛ [ub_cut_sub0_m, Formula.isRestriction]

/-- 固定顶元 U₁ 基准标签的连续映射实数名 τ_f 一阶刻画。 -/
set_predicate Ub_real_name_d / ub_real_name_m (ω C_X e₀ U₁ f τ_f) in M :=
  ⟪∀ v, v ∈ τ_f ↔ ∃ s, ∃ W ∈ C_X, W ≠ e₀ ∧ ∃ p, ∃ n ∈ ω, ∃ m ∈ ω,
    kpair_sat_l(p, n, m) ∧ check_sat_l(U₁, p, s) ∧ kpair_sat_l(v, s, W) ∧
    ∀ x ∈ W, ∀ y, rd_entry0_sat_l(x, y, f) → rd_entry0_sat_l(n, m, y)⟫

/-- 3 行柱集连续原像：f⁻¹[[s]_B] ∈ τX（零归纳，兼容一切非标准长度 s ∈ S_B）。 -/
theoremₛ ub_cont_cyl_open_l (hZF : M.Models ZF) {ω B τB S_B X τX f s : M.Domain}
    (fseqB : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω ω S_B)
    (topB : ∀ U, M.mem U τB ↔ Open_d S_B B U)
    (cont : Topology.Tp_cont_d (kp_pair_l (ZF.modelsKP hZF)) X B τX τB f)
    (hs : M.mem s S_B) :
    ∃ O_s, M.mem O_s τX ∧ ∀ x, M.mem x O_s ↔
      M.mem x X ∧ ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) x y f → M.MemberSubset s y := by
  let hKP := ZF.modelsKP hZF
  obtain ⟨V_s, hVs⟩ := cyl_exists_l hKP B s
  obtain ⟨O_s, hOsτ, hOs⟩ := cont.2 V_s ((topB V_s).mpr (ds_open_cyl_l hs hVs))
  refine ⟨O_s, hOsτ, fun x => (hOs x).trans ⟨fun ⟨y, hyV, hxy⟩ =>
    ⟨cont.1.input_mem_of_pairMember hxy, fun y' hxy' =>
      cont.1.1.2 x y' y hxy' hxy ▸ ((hVs y).mp hyV).2⟩,
    fun ⟨hxX, hsub⟩ => (cont.1.2.2 x hxX).elim fun y ⟨hyB, hxy⟩ =>
      ⟨y, (hVs y).mpr ⟨hyB, hsub y hxy⟩, hxy⟩⟩⟩

/-- 在 Ck_pool_d 并集上分离出 τ_f，并证 Name_d M C_X τ_f。 -/
theoremₛ ub_real_name_exists_l (hZF : M.Models ZF) {ω C_X e₀ U₁ f : M.Domain}
    (hU₁ : M.mem U₁ C_X) :
    ∃ τ_f, Name_d M C_X τ_f ∧ Ub_real_name_d ω C_X e₀ U₁ f τ_f := by
  let hKP := ZF.modelsKP hZF
  obtain ⟨P_ω, hP_ω⟩ := KP.kprod_exists_l hKP ω ω
  obtain ⟨W_pool, hpool⟩ := ck_pool_exists_l hZF hU₁ P_ω
  obtainₛ Z_pool, hZ_pool := ⟪⋃W_pool⟫
  letₛ τ_f := ⟪v ∈ Z_pool | ∃ s, ∃ W ∈ C_X, W ≠ e₀ ∧ ∃ p, ∃ n ∈ ω, ∃ m ∈ ω,
    kpair_sat_l(p, n, m) ∧ check_sat_l(U₁, p, s) ∧ kpair_sat_l(v, s, W) ∧
    ∀ x ∈ W, ∀ y, rd_entry0_sat_l(x, y, f) → rd_entry0_sat_l(n, m, y)⟫
  have hbound : Ck_bound_d C_X U₁ P_ω τ_f := fun v hv => by
    obtain ⟨_, s, W, hWC, _, p, n, hn, m, hm, hpnm, hck, hvsw, _⟩ := (hτ_f v).mp hv
    exact ⟨s, W, p, hvsw, hWC, (hP_ω p).mpr ⟨n, hn, m, hm, hpnm⟩, hck⟩
  refine ⟨τ_f, hbound.name_l hZF hU₁, fun v => (hτ_f v).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨s, W, hWC, _, p, n, hn, m, hm, hpnm, hck, hvsw, _⟩ := h
  letₛ sg := ⟪{v, v}⟫
  have hsg_bd : Ck_bound_d C_X U₁ P_ω sg := fun u hu =>
    (((hsg u).mp hu).elim id id) ▸ ⟨s, W, p, hvsw, hWC, (hP_ω p).mpr ⟨n, hn, m, hm, hpnm⟩, hck⟩
  exact (hZ_pool v).mpr ⟨sg, (hpool sg).mpr hsg_bd, (hsg v).mpr (Or.inl rfl)⟩

/-- 在任意 ZF 模型 N 与残余开集泛型滤子 G 上，U₁ ∈ G 自动成立且 val_G(τ_f) : k(ω) → k(ω)。 -/
theoremₛ ub_real_name_val_l {N : Structure.{u}} (hN : N.Models ZF)
    {C_X R_X e₀ U₁ ω B τB S_B X τX f τ_f : N.Domain}
    (O : Cond_order_d N C_X R_X e₀)
    (baire : Baire_d (kp_pair_l (ZF.modelsKP hN)) ω B)
    (fseqB : Fseq_space_d (kp_pair_l (ZF.modelsKP hN)) ω ω S_B)
    (topB : ∀ U, N.mem U τB ↔ Open_d S_B B U)
    (topX : Top_d X τX)
    (cont : Topology.Tp_cont_d (kp_pair_l (ZF.modelsKP hN)) X B τX τB f)
    (he₀ : ∀ x, ¬ N.mem x e₀)
    (hCX : ∀ W, N.mem W C_X ↔ N.mem W τX ∧ N.MemberSubset W U₁)
    (hRX : ∀ W V, Entry_d N W V R_X ↔ N.mem W C_X ∧ N.mem V C_X ∧ N.MemberSubset W V)
    (hU₁ : N.mem U₁ C_X)
    (hτ_nm : Name_d N C_X τ_f) (hτ_spec : Ub_real_name_d ω C_X e₀ U₁ f τ_f)
    {G : N.Domain → Prop} (gen : Generic_d N C_X R_X e₀ G)
    {k : N.Domain → (extension_l N hN C_X R_X e₀ G).Domain}
    (kc : ∀ a t, Check_d N U₁ a t → Qval_d N C_X R_X e₀ G t (k a))
    (kf : ∀ a y, (extension_l N hN C_X R_X e₀ G).mem y (k a) ↔ ∃ c, N.mem c a ∧ k c = y)
    (ki : Function.Injective k)
    {x_gen : (extension_l N hN C_X R_X e₀ G).Domain}
    (hx_val : Qval_d N C_X R_X e₀ G τ_f x_gen) :
    let hE := preserves_zf_l O hN gen
    let IE := kp_pair_l (ZF.modelsKP hE)
    G U₁ ∧ (extension_l N hN C_X R_X e₀ G).IsSetFunctionFromTo IE x_gen (k ω) (k ω) ∧
      ∀ W n m, G W → N.mem n ω → N.mem m ω →
        (∀ x, N.mem x W → ∀ y, N.PairMember (kp_pair_l (ZF.modelsKP hN)) x y f →
          N.PairMember (kp_pair_l (ZF.modelsKP hN)) n m y) →
        (extension_l N hN C_X R_X e₀ G).PairMember IE (k n) (k m) x_gen := by
  let hKP := ZF.modelsKP hN
  let IN := kp_pair_l hKP
  let E := extension_l N hN C_X R_X e₀ G
  have hE : E.Models ZF := preserves_zf_l O hN gen
  let IE := kp_pair_l (ZF.modelsKP hE)
  obtain ⟨W_init, hW_init⟩ := gen.inhabited
  have hW_initC := (gen.proper W_init hW_init).1
  have hU₁G : G U₁ := gen.upward W_init U₁ hW_init hU₁
    ((hRX W_init U₁).mpr ⟨hW_initC, hU₁, ((hCX W_init).mp hW_initC).2⟩)
  have mem_x z : E.mem z x_gen ↔ ∃ n m p W, N.mem n ω ∧ N.mem m ω ∧ KPair_d N p n m ∧
      z = k p ∧ G W ∧ ∀ x, N.mem x W → ∀ y, N.PairMember IN x y f → N.PairMember IN n m y := by
    refine (qval_mem_l O hN gen hx_val).trans ⟨?_, ?_⟩
    · rintro ⟨s, W, ⟨v, hvsw, hvτ⟩, hWG, hsv⟩
      obtain ⟨s', W', _, _, p, n, hn, m, hm, hpnm, hck, hvsw', hloc⟩ := (hτ_spec v).mp hvτ
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hvsw hvsw'
      exact ⟨n, m, p, W, hn, hm, hpnm, qval_unique_l hsv (kc p s hck), hWG, hloc⟩
    · rintro ⟨n, m, p, W, hn, hm, hpnm, rfl, hWG, hloc⟩
      obtain ⟨s, hck, _, _⟩ := zf_check_l N hN hU₁ p
      obtain ⟨v, hvsw⟩ := IN.total s W
      have hWC := gen.proper W hWG
      have hvτ : N.mem v τ_f :=
        (hτ_spec v).mpr ⟨s, W, hWC.1, hWC.2, p, n, hn, m, hm, hpnm, hck, hvsw, hloc⟩
      exact ⟨s, W, ⟨v, hvsw, hvτ⟩, hWG, kc p s hck⟩
  have edge_in {W n m} (hWG : G W) (hn : N.mem n ω) (hm : N.mem m ω)
      (hloc : ∀ x, N.mem x W → ∀ y, N.PairMember IN x y f → N.PairMember IN n m y) :
      E.PairMember IE (k n) (k m) x_gen := by
    obtain ⟨p, hpnm⟩ := IN.total n m
    exact ⟨k p, image_kpair_l k kf hpnm, (mem_x (k p)).mpr ⟨n, m, p, W, hn, hm, hpnm, rfl, hWG, hloc⟩⟩
  have hrel : ∀ z, E.mem z x_gen → ∃ a b, KPair_d E z a b := fun z hz => by
    obtain ⟨n, m, p, _, _, _, hpnm, rfl, _⟩ := (mem_x z).mp hz
    exact ⟨k n, k m, image_kpair_l k kf hpnm⟩
  have hsingle : ∀ a b₁ b₂, E.PairMember IE a b₁ x_gen → E.PairMember IE a b₂ x_gen → b₁ = b₂ := by
    rintro a b₁ b₂ ⟨z₁, hz₁, hz₁x⟩ ⟨z₂, hz₂, hz₂x⟩
    obtain ⟨n₁, m₁, p₁, W₁, _, _, hp₁, rfl, hW₁G, hloc₁⟩ := (mem_x z₁).mp hz₁x
    obtain ⟨n₂, m₂, p₂, W₂, _, _, hp₂, rfl, hW₂G, hloc₂⟩ := (mem_x z₂).mp hz₂x
    obtain ⟨rfl, rfl⟩ := kpair_injective_l E (image_kpair_l k kf hp₁) hz₁
    obtain ⟨ha, rfl⟩ := kpair_injective_l E (image_kpair_l k kf hp₂) hz₂
    have en : n₁ = n₂ := ki ha
    subst en
    obtain ⟨W₃, hW₃G, hW₃₁, hW₃₂⟩ := gen.directed W₁ W₂ hW₁G hW₂G
    have hW₃_ne := (gen.proper W₃ hW₃G).2
    have hne₃ : ∃ x₀, N.mem x₀ W₃ := Classical.byContradiction fun hno =>
      hW₃_ne (hN.1.eq_of_same_members W₃ e₀ fun x => iff_of_false (fun hx => hno ⟨x, hx⟩) (he₀ x))
    obtain ⟨x₀, hx₀⟩ := hne₃
    have hx₀X : N.mem x₀ X := topX.1 W₃ (((hCX W₃).mp (gen.proper W₃ hW₃G).1).1) x₀ hx₀
    obtain ⟨y₀, hy₀B, hxy₀⟩ := cont.1.2.2 x₀ hx₀X
    have hm₁ := hloc₁ x₀ (((hRX W₃ W₁).mp hW₃₁).2.2 x₀ hx₀) y₀ hxy₀
    have hm₂ := hloc₂ x₀ (((hRX W₃ W₂).mp hW₃₂).2.2 x₀ hx₀) y₀ hxy₀
    exact congrArg k (((baire.2 y₀).mp hy₀B).1.2 n₁ m₁ m₂ hm₁ hm₂)
  have htot : ∀ a, E.mem a (k ω) → ∃ b, E.mem b (k ω) ∧ E.PairMember IE a b x_gen := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := (kf ω a).mp ha
    letₛ D_n := ⟪W ∈ C_X | W ≠ e₀ ∧ ∃ m ∈ ω, ∀ x ∈ W, ∀ y,
      rd_entry0_sat_l(x, y, f) → rd_entry0_sat_l(n, m, y)⟫
    have hdense : Dense_d N C_X R_X e₀ (fun W => N.mem W D_n) U₁ := by
      intro W₀ hW₀
      have hne₀ : ∃ x₀, N.mem x₀ W₀ := Classical.byContradiction fun hno =>
        hW₀.2.1 (hN.1.eq_of_same_members W₀ e₀ fun x => iff_of_false (fun hx => hno ⟨x, hx⟩) (he₀ x))
      obtain ⟨x₀, hx₀⟩ := hne₀
      have hx₀X : N.mem x₀ X := topX.1 W₀ (((hCX W₀).mp hW₀.1).1) x₀ hx₀
      obtain ⟨y₀, hy₀B, hxy₀⟩ := cont.1.2.2 x₀ hx₀X
      have fy₀ := (baire.2 y₀).mp hy₀B
      obtain ⟨m, hm, hnm⟩ := fy₀.2.2 n hn
      obtain ⟨n₁, hn₁s, hn₁ω⟩ := baire.1.1.2 n hn
      obtain ⟨s, hs, hrs, _⟩ := ds_prefix_l IN hN baire.1 fy₀ hn₁ω
      obtain ⟨O_s, hOsτ, hOs⟩ := ub_cont_cyl_open_l hN fseqB topB cont ((fseqB s).mpr ⟨n₁, hn₁ω, hs⟩)
      obtain ⟨W, hW_iff, hWτ⟩ := topX.2.2.2.1 W₀ O_s (((hCX W₀).mp hW₀.1).1) hOsτ
      have hx₀W : N.mem x₀ W := (hW_iff x₀).mpr
        ⟨hx₀, (hOs x₀).mpr ⟨hx₀X, fun y hxy =>
          cont.1.1.2 x₀ y y₀ hxy hxy₀ ▸ (ds_restrict_iff_l IN hs fy₀.1).mp hrs⟩⟩
      have hWC : N.mem W C_X := (hCX W).mpr
        ⟨hWτ, fun z hz => ((hCX W₀).mp hW₀.1).2 z ((hW_iff z).mp hz).1⟩
      have hW_ne : W ≠ e₀ := fun eq => he₀ x₀ (eq ▸ hx₀W)
      refine ⟨W, ⟨hWC, hW_ne, (hRX W W₀).mpr ⟨hWC, hW₀.1, fun z hz => ((hW_iff z).mp hz).1⟩⟩,
        (hD_n W).mpr ⟨hWC, hW_ne, m, hm, fun z hz y hzy => ?_⟩⟩
      have hsub := ((hOs z).mp ((hW_iff z).mp hz).2).2 y hzy
      obtain ⟨q, hq, hqs⟩ := (hrs.2 n m).mpr ⟨hn₁s.predecessor_mem, hnm⟩
      exact ⟨q, hq, hsub q hqs⟩
    obtain ⟨W, hWG, hWD⟩ := gen.meets U₁ hU₁G D_n hdense
    obtain ⟨_, _, m, hm, hloc⟩ := (hD_n W).mp hWD
    exact ⟨k m, (image_member_l k ki kf).mpr hm, edge_in hWG hn hm hloc⟩
  refine ⟨hU₁G, ⟨⟨hrel, hsingle⟩, fun a => ⟨fun ha => (htot a ha).elim fun b hb => ⟨b, hb.2⟩, ?_⟩, htot⟩,
    fun W n m => edge_in⟩
  rintro ⟨b, q, hq, hqx⟩
  obtain ⟨n, _, p, _, hn, _, hp, rfl, _⟩ := (mem_x q).mp hqx
  obtain ⟨rfl, _⟩ := kpair_injective_l E (image_kpair_l k kf hp) hq
  exact (image_member_l k ki kf).mpr hn

section PosetTreesTop
variable (hZF : M.Models ZF)

/-- 残余偏序反射上下文（22 槽：0..21），供第 3、4 步全部反射共享。 -/
set_predicate Ub_res_ctx_d / ub_res_ctx_m (v:assign[22]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)) satisfies ub_res_ctx_read_l :=
  ⟪Baire_d(v[4], v[5]) ∧ Fseq_space_d(v[4], v[4], v[7]) ∧
    (∀ U, U ∈ v[6] ↔ Open_d(v[7], v[5], U)) ∧ Top_d(v[8], v[9]) ∧
    tp_cont_sat_l(v[8], v[5], v[9], v[6], v[10]) ∧
    Formula.satisfies_isEmpty_iff(v[2]) ∧
    (∀ W, W ∈ v[0] ↔ W ∈ v[9] ∧ W ⊆ v[3]) ∧
    (∀ W V, entry_sat_l(W, V, v[1]) ↔ W ∈ v[0] ∧ V ∈ v[0] ∧ W ⊆ V) ∧
    v[3] ∈ v[0] ∧ v[3] ≠ v[2] ∧
    Formula.satisfies_isCartesianProduct_iff(v[12], v[4], v[11]) ∧
    Fseq_space_d(v[4], v[12], v[13]) ∧ Tree_d(v[13], v[14]) ∧ Tree_d(v[13], v[15]) ∧
    ub_force_cover_sat_l(v[0], v[1], v[2], v[4], v[12], v[13], v[14], v[15]) ∧
    name_sat_l(v[0], v[16]) ∧ ub_real_name_sat_l(v[4], v[0], v[2], v[3], v[10], v[16]) ∧
    check_sat_l(v[3], v[4], v[17]) ∧ check_sat_l(v[3], v[12], v[18]) ∧
    check_sat_l(v[3], v[13], v[19]) ∧ check_sat_l(v[3], v[14], v[20]) ∧
    check_sat_l(v[3], v[15], v[21])⟫

attribute [local simp] ub_branch_proj0_closed_l in
set_predicate Ub_pick_out_d / ub_pick_out_m (v:assign[22]) bound in M
    using hZF.1, ub_branch_proj0_m, ub_branch_proj0_closed_l satisfies ub_pick_out_read_l :=
  ⟪∃ V_s ∈ v[0], V_s ≠ v[2] ∧ ∃ q_nm, name_sat_l(v[0], q_nm) ∧
    (force_at_anchor_sat_l[ub_branch_proj0_m] (rowₛ[v[17], v[18], v[19], v[20], v[16], q_nm],
      v[0], v[1], v[2], V_s, v[0]) ∨
     force_at_anchor_sat_l[ub_branch_proj0_m] (rowₛ[v[17], v[18], v[19], v[21], v[16], q_nm],
      v[0], v[1], v[2], V_s, v[0]))⟫

attribute [local simp] ub_branch_proj0_closed_l in
set_predicate Ub_step_in_d / ub_step_in_m (v:assign[28]) bound in M
    using hZF, hZF.1, (kp_pair_l (ZF.modelsKP hZF)), ub_branch_proj0_m, ub_branch_proj0_closed_l
    satisfies ub_step_in_read_l :=
  ⟪ub_res_ctx_read_l(selectₛ(v, fun i : Fin 22 => ⟨i.val, by omega⟩)) ∧
    Tree_d(v[13], v[22]) ∧ check_sat_l(v[3], v[22], v[23]) ∧
    v[24] ∈ v[0] ∧ v[24] ≠ v[2] ∧ name_sat_l(v[0], v[25]) ∧
    force_at_anchor_sat_l[ub_branch_proj0_m] (rowₛ[v[17], v[18], v[19], v[23], v[16], v[25]],
      v[0], v[1], v[2], v[24], v[0]) ∧
    v[26] ∈ v[4] ∧ v[27] ∈ v[0] ∧ v[27] ≠ v[2] ∧ v[27] ⊆ v[24]⟫

attribute [local simp] ub_cut_sub0_closed_l in
set_predicate Ub_step_out_d / ub_step_out_m (v:assign[28]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)), ub_cut_sub0_m, ub_cut_sub0_closed_l
    satisfies ub_step_out_read_l :=
  ⟪∃ W₁ ∈ v[0], W₁ ≠ v[2] ∧ W₁ ⊆ v[27] ∧
    ∃ u ∈ v[22], ∃ s ∈ v[7], fn0_sat_l(v[26], v[12], u) ∧
      Formula.satisfies_isLeftFunctionProjection_iff(s, u, v[26], v[4]) ∧
      ∃ c_m c_u c_s, check_sat_l(v[3], v[26], c_m) ∧
        check_sat_l(v[3], u, c_u) ∧ check_sat_l(v[3], s, c_s) ∧
        force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[c_u, v[25], c_m, c_s, v[16]],
          v[0], v[1], v[2], W₁, v[0])⟫

attribute [local simp] ub_cut_sub0_closed_l in
set_predicate Ub_mismatch_in_d / ub_mismatch_in_m (v:assign[34]) bound in M
    using hZF, hZF.1, (kp_pair_l (ZF.modelsKP hZF)), ub_cut_sub0_m, ub_cut_sub0_closed_l
    satisfies ub_mismatch_in_read_l :=
  ⟪ub_res_ctx_read_l(selectₛ(v, fun i : Fin 22 => ⟨i.val, by omega⟩)) ∧
    name_sat_l(v[0], v[22]) ∧ check_sat_l(v[3], v[23], v[27]) ∧
    check_sat_l(v[3], v[24], v[28]) ∧ check_sat_l(v[3], v[25], v[29]) ∧
    v[26] ∈ v[0] ∧ v[26] ≠ v[2] ∧
    force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[v[28], v[22], v[27], v[29], v[16]],
      v[0], v[1], v[2], v[26], v[0]) ∧
    v[30] ∈ v[4] ∧ v[31] ∈ v[4] ∧ v[32] ∈ v[4] ∧ v[31] ≠ v[32] ∧
    rd_entry0_sat_l(v[30], v[31], v[25]) ∧
    v[33] ∈ v[0] ∧ v[33] ≠ v[2] ∧ v[33] ⊆ v[26] ∧
    ∀ x ∈ v[33], ∀ y, rd_entry0_sat_l(x, y, v[10]) → rd_entry0_sat_l(v[30], v[32], y)⟫

attribute [local simp] ub_cut_sub0_closed_l in
set_predicate Ub_compat_in_d / ub_compat_in_m (v:assign[38]) bound in M
    using hZF, hZF.1, (kp_pair_l (ZF.modelsKP hZF)), ub_cut_sub0_m, ub_cut_sub0_closed_l
    satisfies ub_compat_in_read_l :=
  ⟪ub_res_ctx_read_l(selectₛ(v, fun i : Fin 22 => ⟨i.val, by omega⟩)) ∧
    name_sat_l(v[0], v[22]) ∧
    check_sat_l(v[3], v[23], v[27]) ∧ check_sat_l(v[3], v[24], v[28]) ∧ check_sat_l(v[3], v[25], v[29]) ∧
    v[26] ∈ v[0] ∧ v[26] ≠ v[2] ∧
    force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[v[28], v[22], v[27], v[29], v[16]],
      v[0], v[1], v[2], v[26], v[0]) ∧
    check_sat_l(v[3], v[30], v[34]) ∧ check_sat_l(v[3], v[31], v[35]) ∧ check_sat_l(v[3], v[32], v[36]) ∧
    v[33] ∈ v[0] ∧ v[33] ≠ v[2] ∧
    force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[v[35], v[22], v[34], v[36], v[16]],
      v[0], v[1], v[2], v[33], v[0]) ∧
    v[23] ⊆ v[30] ∧ ¬ (v[24] ⊆ v[31]) ∧
    v[37] ∈ v[0] ∧ v[37] ≠ v[2] ∧ v[37] ⊆ v[26] ∧ v[37] ⊆ v[33]⟫

end PosetTreesTop

/-- 定理 4.2（FMW92 (2) ⇒ (1)）：只要对残余开集偏序 C_X ⊆ τX 存在互补树包 Ub_poset_trees_d，
连续映射 f : (X, τX) → (B, τB) 对 A ⊆ B 的原像 E = f⁻¹[A] 必具有 Baire 性质（零布尔代数、零第二可数假设）。 -/
theoremₛ ub_poset_trees_top_l (hZFC : M.Models ZFC)
    {ω B τB S_B A X τX f E : M.Domain}
    (baire : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (fseqB : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω S_B)
    (topB : ∀ U, M.mem U τB ↔ Open_d S_B B U)
    (subA : M.MemberSubset A B)
    (topX : Top_d X τX)
    (cont : Topology.Tp_cont_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) X B τX τB f)
    (hE_pre : ∀ x, M.mem x E ↔ M.mem x X ∧
      ∃ y, M.mem y A ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) x y f)
    (has_trees : ∀ C_X R_X z_X, M.MemberSubset C_X τX → Cond_order_d M C_X R_X z_X →
      ∃ Γ Y F U_pos U_neg,
        Ub_poset_trees_d (ZFC.models_zf_l hZFC) C_X R_X z_X ω B A Γ Y F U_pos U_neg) :
    Tp_bp_d ω X τX E := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hEX : M.MemberSubset E X := fun x hx => ((hE_pre x).mp hx).1
  letₛ E_c := ⟪x ∈ X | x ∉ E⟫
  obtain ⟨G_m, O_m, T_m, hG_m, hOm_un, hOm_τ, hTm, hTm_mg⟩ :=
    tp_banach_local_meager_l hZFC baire.1 topX (fun _ h => h)
  have hOm_mg : Tp_meager_d ω X τX O_m :=
    tp_meager_mono_l hTm_mg fun x hx => (hTm x).mpr ⟨hx, topX.1 O_m hOm_τ x hx⟩
  obtain ⟨G_p, U_p, T_p, hG_p, hUp_un, hUp_τ, hTp, hTp_mg⟩ :=
    tp_banach_local_meager_l hZFC baire.1 topX (fun x hx => ((hE_c x).mp hx).1)
  obtain ⟨G_n, U_n, T_n, hG_n, hUn_un, hUn_τ, hTn, hTn_mg⟩ :=
    tp_banach_local_meager_l hZFC baire.1 topX hEX
  letₛ P_pn := ⟪{U_p, U_n}⟫
  obtain ⟨U_pn, hUpn_un, hUpn_τ⟩ := topX.2.2.2.2 P_pn
    (fun V hV => ((hP_pn V).mp hV).elim (fun e => e ▸ hUp_τ) (fun e => e ▸ hUn_τ))
  have hUpn_iff x : M.mem x U_pn ↔ M.mem x U_p ∨ M.mem x U_n :=
    (hUpn_un x).trans ⟨fun ⟨V, hV, hxV⟩ => ((hP_pn V).mp hV).elim
      (fun e => Or.inl (e ▸ hxV)) (fun e => Or.inr (e ▸ hxV)),
      fun h => h.elim (fun hx => ⟨U_p, (hP_pn U_p).mpr (Or.inl rfl), hx⟩)
        (fun hx => ⟨U_n, (hP_pn U_n).mpr (Or.inr rfl), hx⟩)⟩
  obtain ⟨L_pn, hLpn_cl, hUpn_subL, hLpn_pt⟩ :=
    Topology.tp_closure_l hZF topX (topX.1 U_pn hUpn_τ)
  obtain ⟨L_m, hLm_cl, hOm_subL, hLm_pt⟩ :=
    Topology.tp_closure_l hZF topX (topX.1 O_m hOm_τ)
  letₛ L_bad := ⟪L_pn ∪ L_m⟫
  obtain ⟨_, U₁, hU₁_τ, hU₁_mem⟩ :=
    Topology.tp_closed_union_l topX hLpn_cl hLm_cl hL_bad
  by_cases hneU₁ : ∃ x, M.mem x U₁
  · exfalso
    obtain ⟨e₀, he₀, he₀_τ⟩ := topX.2.2.1
    letₛ C_X := ⟪W ∈ τX | W ⊆ U₁⟫
    have hCX_sub : M.MemberSubset C_X τX := fun W hW => ((hC_X W).mp hW).1
    obtainₛ R_X, _, gRX := ⟪W, V ∈ C_X | W ⊆ V⟫ using I
    have hRX W V : Entry_d M W V R_X ↔ M.mem W C_X ∧ M.mem V C_X ∧ M.MemberSubset W V := gRX W V
    have O_X : Cond_order_d M C_X R_X e₀ :=
      ⟨fun W hW => (hRX W W).mpr ⟨hW, hW, fun _ h => h⟩,
       fun W V K hW _ hK hWV hVK => (hRX W K).mpr
        ⟨hW, hK, fun z hz => ((hRX V K).mp hVK).2.2 z (((hRX W V).mp hWV).2.2 z hz)⟩,
       fun W _ hWe => hZF.1.eq_of_same_members W e₀ fun z =>
        iff_of_false (fun hz => he₀ z (((hRX W e₀).mp hWe).2.2 z hz)) (he₀ z)⟩
    have hU₁C : M.mem U₁ C_X := (hC_X U₁).mpr ⟨hU₁_τ, fun _ h => h⟩
    have hU₁_ne : U₁ ≠ e₀ := fun eq => hneU₁.elim fun x hx => he₀ x (eq ▸ hx)
    obtain ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := has_trees C_X R_X e₀ hCX_sub O_X
    obtain ⟨τ_f, hτ_nm, hτ_spec⟩ := ub_real_name_exists_l hZF (ω := ω) (e₀ := e₀) (f := f) hU₁C
    obtain ⟨c_ω, hc_ω, _, _⟩ := zf_check_l M hZF hU₁C ω
    obtain ⟨c_Y, hc_Y, _, _⟩ := zf_check_l M hZF hU₁C Y
    obtain ⟨c_F, hc_F, _, _⟩ := zf_check_l M hZF hU₁C F
    obtain ⟨c_pos, hc_pos, _, _⟩ := zf_check_l M hZF hU₁C U_pos
    obtain ⟨c_neg, hc_neg, _, _⟩ := zf_check_l M hZF hU₁C U_neg
    let ρ₂₂ : Env M 22 := ⟨[C_X, R_X, e₀, U₁, ω, B, τB, S_B, X, τX, f,
      Γ, Y, F, U_pos, U_neg, τ_f, c_ω, c_Y, c_F, c_pos, c_neg].get, fun _ => C_X⟩
    have hctx : Formula.satisfies ρ₂₂ ub_res_ctx_m :=
      (ub_res_ctx_read_l hZF ρ₂₂).mpr
        ⟨baire, fseqB, topB, topX, cont, he₀, hC_X, hRX, hU₁C, hU₁_ne,
         trees.pair, trees.space, trees.tree_pos, trees.tree_neg, trees.force_cover,
         hτ_nm, hτ_spec, hc_ω, hc_Y, hc_F, hc_pos, hc_neg⟩
    have hpick : Formula.satisfies ρ₂₂ ub_pick_out_m :=
      source_of_generics_l ub_res_ctx_m ub_pick_out_m
        ub_res_ctx_m_freeClosed ub_pick_out_m_freeClosed
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl
        (fun N hN η L hα G gen _ => by
          obtain ⟨baire', fseqB', topB', topX', cont', he₀', hCX', hRX', hU₁', hU₁_ne',
            pair', space', tpos', tneg', fcov', hτ_nm', hτ_sp',
            hc_ω', hc_Y', hc_F', hc_pos', hc_neg'⟩ := (ub_res_ctx_read_l hN η).mp hα
          let E_N := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
          have hEN : E_N.Models ZF := preserves_zf_l L hN gen
          let IE := kp_pair_l (ZF.modelsKP hEN)
          obtain ⟨W_i, hW_i⟩ := gen.inhabited
          have hW_iC := (gen.proper W_i hW_i).1
          have hU₁G : G (η.bound 3) := gen.upward W_i (η.bound 3) hW_i hU₁'
            ((hRX' W_i (η.bound 3)).mpr ⟨hW_iC, hU₁', ((hCX' W_i).mp hW_iC).2⟩)
          obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hU₁G
          have hk_gv : ∀ a, Gval_d N (η.bound 0) (η.bound 1) (η.bound 2) G a (k a) :=
            fun a => (gval_check_map_l L hN gen hU₁G k kc a (k a)).mpr rfl
          obtain ⟨x_gen, hx_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hτ_nm'
          obtain ⟨_, fx_gen, _⟩ := ub_real_name_val_l hN L baire' fseqB' topB' topX' cont'
            he₀' hCX' hRX' hU₁' hτ_nm' hτ_sp' gen kc kf ki hx_val
          have hcovE := fcov'.cover_extension_l hN L gen hk_gv
          apply (ub_pick_out_read_l hN η).mpr
          rcases hcovE x_gen fx_gen with ⟨q, fq, br, lft⟩ | ⟨q, fq, br, lft⟩
          · obtain ⟨q_nm, hq_nm, hq_val⟩ := value_name_l q
            let ρ_b : Env N 6 := ⟨[η.bound 17, η.bound 18, η.bound 19, η.bound 20, η.bound 16, q_nm].get,
              fun _ => η.bound 0⟩
            let ξ_b : Env E_N 6 := ⟨[k (η.bound 4), k (η.bound 12), k (η.bound 13), k (η.bound 14),
              x_gen, q].get, fun _ => k (η.bound 0)⟩
            obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hU₁' (η.bound 0)
            let ρ_b' : Env N 6 := ⟨ρ_b.bound, fun _ => c0⟩
            have hval : Env_val_d hN ρ_b' ξ_b := fun t => by
              cases t with
              | free _ => exact kc (η.bound 0) c0 hck0
              | bound i =>
                exact Fin.cases (kc _ _ hc_ω') (Fin.cases (kc _ _ hc_Y')
                  (Fin.cases (kc _ _ hc_F') (Fin.cases (kc _ _ hc_pos')
                    (Fin.cases hx_val (Fin.cases hq_val fun j => Fin.elim0 j))))) i
            have hsat_b : Formula.satisfies ξ_b ub_branch_proj0_m := by
              simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
                Formula.satisfies_isFunctionFromTo_iff IE, branch_sat_l,
                Formula.satisfies_isLeftFunctionProjection_iff IE]
              exact ⟨fq, br, lft⟩
            obtain ⟨V_s, hVsG, hVs_f⟩ :=
              (forcing_truth_l L hN gen ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b' ξ_b hval).mpr hsat_b
            have hVsP := gen.proper V_s hVsG
            exact ⟨V_s, hVsP.1, hVsP.2, q_nm, hq_nm, Or.inl
              ((forces_env_l hN.1 ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b' ρ_b (fun _ => rfl) V_s).mp hVs_f)⟩
          · obtain ⟨q_nm, hq_nm, hq_val⟩ := value_name_l q
            let ρ_b : Env N 6 := ⟨[η.bound 17, η.bound 18, η.bound 19, η.bound 21, η.bound 16, q_nm].get,
              fun _ => η.bound 0⟩
            let ξ_b : Env E_N 6 := ⟨[k (η.bound 4), k (η.bound 12), k (η.bound 13), k (η.bound 15),
              x_gen, q].get, fun _ => k (η.bound 0)⟩
            obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hU₁' (η.bound 0)
            let ρ_b' : Env N 6 := ⟨ρ_b.bound, fun _ => c0⟩
            have hval : Env_val_d hN ρ_b' ξ_b := fun t => by
              cases t with
              | free _ => exact kc (η.bound 0) c0 hck0
              | bound i =>
                exact Fin.cases (kc _ _ hc_ω') (Fin.cases (kc _ _ hc_Y')
                  (Fin.cases (kc _ _ hc_F') (Fin.cases (kc _ _ hc_neg')
                    (Fin.cases hx_val (Fin.cases hq_val fun j => Fin.elim0 j))))) i
            have hsat_b : Formula.satisfies ξ_b ub_branch_proj0_m := by
              simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
                Formula.satisfies_isFunctionFromTo_iff IE, branch_sat_l,
                Formula.satisfies_isLeftFunctionProjection_iff IE]
              exact ⟨fq, br, lft⟩
            obtain ⟨V_s, hVsG, hVs_f⟩ :=
              (forcing_truth_l L hN gen ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b' ξ_b hval).mpr hsat_b
            have hVsP := gen.proper V_s hVsG
            exact ⟨V_s, hVsP.1, hVsP.2, q_nm, hq_nm, Or.inr
              ((forces_env_l hN.1 ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b' ρ_b (fun _ => rfl) V_s).mp hVs_f)⟩)
        hZF ρ₂₂ O_X hU₁C hU₁_ne hctx
    have close_side {b_pos : Bool} {T_sd c_sd V_s q_nm : M.Domain}
        (hT_eq : T_sd = if b_pos then U_pos else U_neg)
        (hc_eq : c_sd = if b_pos then c_pos else c_neg)
        (hVsC : M.mem V_s C_X) (hVs_ne : V_s ≠ e₀) (hq_nm : Name_d M C_X q_nm)
        (hVs_f : Forces_d M C_X R_X e₀ ub_branch_proj0_m
          ⟨[c_ω, c_Y, c_F, c_sd, τ_f, q_nm].get, fun _ => C_X⟩ V_s) : False := by
      have hT_tree : Tree_d F T_sd := by subst hT_eq; cases b_pos <;> [exact trees.tree_neg; exact trees.tree_pos]
      have hc_sd : Check_d M U₁ T_sd c_sd := by subst hT_eq hc_eq; cases b_pos <;> [exact hc_neg; exact hc_pos]
      have dense_m (m : M.Domain) (hm : M.mem m ω) (W₀ : M.Domain)
          (hW₀C : M.mem W₀ C_X) (hW₀_ne : W₀ ≠ e₀) (hW₀V : M.MemberSubset W₀ V_s) :
          ∃ W₁, M.mem W₁ C_X ∧ W₁ ≠ e₀ ∧ M.MemberSubset W₁ W₀ ∧
            ∃ u, M.mem u T_sd ∧ ∃ s, M.mem s S_B ∧ Fn0_d m Y u ∧
              M.IsLeftFunctionProjection I s u m ω ∧
              (∀ z₀, M.mem z₀ W₁ → ∀ y₀, M.PairMember I z₀ y₀ f → M.MemberSubset s y₀) ∧
              ∃ c_m c_u c_s, Check_d M U₁ m c_m ∧ Check_d M U₁ u c_u ∧ Check_d M U₁ s c_s ∧
                Forces_d M C_X R_X e₀ ub_cut_sub0_m
                  ⟨[c_u, q_nm, c_m, c_s, τ_f].get, fun _ => C_X⟩ W₁ := by
        let ρ₂₈ : Env M 28 := ⟨[C_X, R_X, e₀, U₁, ω, B, τB, S_B, X, τX, f,
          Γ, Y, F, U_pos, U_neg, τ_f, c_ω, c_Y, c_F, c_pos, c_neg,
          T_sd, c_sd, V_s, q_nm, m, W₀].get, fun _ => C_X⟩
        have hin₂₈ : Formula.satisfies ρ₂₈ ub_step_in_m :=
          (ub_step_in_read_l hZF ρ₂₈).mpr
            ⟨(ub_res_ctx_read_l hZF ρ₂₂).mp hctx, hT_tree, hc_sd, hVsC, hVs_ne, hq_nm, hVs_f,
             hm, hW₀C, hW₀_ne, hW₀V⟩
        have hout₂₈ : Formula.satisfies ρ₂₈ ub_step_out_m :=
          source_of_generics_l ub_step_in_m ub_step_out_m
            ub_step_in_m_freeClosed ub_step_out_m_freeClosed
            (.bound 0) (.bound 1) (.bound 2) (.bound 27) rfl rfl rfl rfl
            (fun N hN η L hα G gen hW₀G => by
              obtain ⟨⟨baire', fseqB', topB', topX', cont', he₀', hCX', hRX', hU₁', _,
                pair', space', _, _, _, hτ_nm', hτ_sp',
                hc_ω', hc_Y', hc_F', _, _⟩,
                t_sd', hc_sd', hVsC', _, hq_nm', hVs_f', hm', hW₀C', _, hW₀V'⟩ :=
                (ub_step_in_read_l hN η).mp hα
              let hKPN := ZF.modelsKP hN
              let IN := kp_pair_l hKPN
              let E_N := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
              have hEN : E_N.Models ZF := preserves_zf_l L hN gen
              let IE := kp_pair_l (ZF.modelsKP hEN)
              have hU₁G : G (η.bound 3) := gen.upward (η.bound 27) (η.bound 3) hW₀G hU₁'
                ((hRX' (η.bound 27) (η.bound 3)).mpr ⟨hW₀C', hU₁', ((hCX' (η.bound 27)).mp hW₀C').2⟩)
              have hVsG : G (η.bound 24) := gen.upward (η.bound 27) (η.bound 24) hW₀G hVsC'
                ((hRX' (η.bound 27) (η.bound 24)).mpr ⟨hW₀C', hVsC', hW₀V'⟩)
              obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hU₁G
              obtain ⟨x_gen, hx_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hτ_nm'
              obtain ⟨_, fx_gen, _⟩ := ub_real_name_val_l hN L baire' fseqB' topB' topX' cont'
                he₀' hCX' hRX' hU₁' hτ_nm' hτ_sp' gen kc kf ki hx_val
              obtain ⟨q_val, hq_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hq_nm'
              obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hU₁' (η.bound 0)
              let ρ_b : Env N 6 := ⟨[η.bound 17, η.bound 18, η.bound 19, η.bound 23, η.bound 16, η.bound 25].get,
                fun _ => c0⟩
              let ξ_b : Env E_N 6 := ⟨[k (η.bound 4), k (η.bound 12), k (η.bound 13), k (η.bound 22),
                x_gen, q_val].get, fun _ => k (η.bound 0)⟩
              have hval_b : Env_val_d hN ρ_b ξ_b := fun t => by
                cases t with
                | free _ => exact kc (η.bound 0) c0 hck0
                | bound i =>
                  exact Fin.cases (kc _ _ hc_ω') (Fin.cases (kc _ _ hc_Y')
                    (Fin.cases (kc _ _ hc_F') (Fin.cases (kc _ _ hc_sd')
                      (Fin.cases hx_val (Fin.cases hq_val fun j => Fin.elim0 j))))) i
              have hVs_f'' := (forces_env_l hN.1 ub_branch_proj0_m ub_branch_proj0_closed_l
                _ ρ_b (fun _ => rfl) (η.bound 24)).mp hVs_f'
              have hsat_b := (forcing_truth_l L hN gen ub_branch_proj0_m ub_branch_proj0_closed_l
                ρ_b ξ_b hval_b).mp ⟨η.bound 24, hVsG, hVs_f''⟩
              simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
                Formula.satisfies_isFunctionFromTo_iff IE, branch_sat_l,
                Formula.satisfies_isLeftFunctionProjection_iff IE] at hsat_b
              obtain ⟨fq_v, br_v, lft_v⟩ := hsat_b
              have hwE : E_N.IsOmega (k (η.bound 4)) :=
                image_omega_kp_l k ki kf hN (ZF.modelsKP hEN) baire'.1
              have spaceE := image_fseq_l hN hEN k ki kf baire'.1 hwE space'
              have hmE : E_N.mem (k (η.bound 26)) (k (η.bound 4)) :=
                (image_member_l k ki kf).mpr hm'
              obtain ⟨u', fu', hru', _⟩ := ds_prefix_l IE hEN hwE fq_v hmE
              have hu'T : E_N.mem u' (k (η.bound 22)) :=
                br_v u' ((spaceE u').mpr ⟨k (η.bound 26), hmE, fu'⟩)
                  ((ds_restrict_iff_l IE fu' fq_v.1).mp hru')
              obtain ⟨u, huT, rfl⟩ := (kf (η.bound 22) u').mp hu'T
              obtain ⟨n_u, _, fu₀⟩ := (space' u).mp (t_sd'.1 u huT)
              have fu₀E := image_function_l (hEM := hN.1) (hPM := KP.exists_pair hKPN)
                (hEN := hEN.1) (hPN := KP.exists_pair (ZF.modelsKP hEN)) k ki kf fu₀
              have en_u : n_u = η.bound 26 := ki (fu₀E.2.1.eq hEN.1 fu'.2.1)
              subst en_u
              obtain ⟨d_Y, leftY⟩ := tp_left_l IN hN pair'
              obtain ⟨s, fs, rec_s⟩ := ZF.fseq_compose_l IN hN leftY.1 fu₀
              have lft_s := (leftY.projection_l IN hN fu₀).mp rec_s
              have hs_SB : N.mem s (η.bound 7) := (fseqB' s).mpr ⟨η.bound 26, hm', fs⟩
              have lft_sE : E_N.IsLeftFunctionProjection IE (k s) (k u) (k (η.bound 26)) (k (η.bound 4)) :=
                ((leftY.image_l hN hEN k ki kf).projection_l IE hEN fu').mp
                  (image_fseq_recode_l hN hEN k ki kf leftY.1 fu₀ rec_s)
              have hks_sub : E_N.MemberSubset (k s) x_gen := by
                intro p hp
                obtain ⟨i, a, hpia⟩ := (image_function_l (hEM := hN.1) (hPM := KP.exists_pair hKPN)
                  (hEN := hEN.1) (hPN := KP.exists_pair (ZF.modelsKP hEN)) k ki kf fs).1.1 p hp
                obtain ⟨v, z, hiv, hvz⟩ := (lft_sE.2 i a).mp ⟨p, hpia, hp⟩
                have hiv_q : E_N.PairMember IE i v q_val := ((hru'.2 i v).mp hiv).2
                obtain ⟨q_p, hqp, hqpx⟩ := (lft_v.2 i a).mpr ⟨v, z, hiv_q, hvz⟩
                exact kpair_unique_l E_N hEN.1 hqp hpia ▸ hqpx
              obtain ⟨c_m, hc_m, _, _⟩ := zf_check_l N hN hU₁' (η.bound 26)
              obtain ⟨c_u, hc_u, _, _⟩ := zf_check_l N hN hU₁' u
              obtain ⟨c_s, hc_s, _, _⟩ := zf_check_l N hN hU₁' s
              let ρ_c : Env N 5 := ⟨[c_u, η.bound 25, c_m, c_s, η.bound 16].get, fun _ => c0⟩
              let ξ_c : Env E_N 5 := ⟨[k u, q_val, k (η.bound 26), k s, x_gen].get, fun _ => k (η.bound 0)⟩
              have hval_c : Env_val_d hN ρ_c ξ_c := fun t => by
                cases t with
                | free _ => exact kc (η.bound 0) c0 hck0
                | bound i =>
                  exact Fin.cases (kc _ _ hc_u) (Fin.cases hq_val
                    (Fin.cases (kc _ _ hc_m) (Fin.cases (kc _ _ hc_s)
                      (Fin.cases hx_val fun j => Fin.elim0 j)))) i
              have hsat_c : Formula.satisfies ξ_c ub_cut_sub0_m := by
                simp only [ub_cut_sub0_m, Formula.satisfies_conj_iff,
                  Formula.satisfies_isRestriction_iff IE, Formula.satisfies_subset_iff]
                exact ⟨hru', hks_sub⟩
              obtain ⟨W_a, hWaG, hWa_f⟩ :=
                (forcing_truth_l L hN gen ub_cut_sub0_m ub_cut_sub0_closed_l ρ_c ξ_c hval_c).mpr hsat_c
              obtain ⟨W₁, hW₁G, hW₁₀, hW₁a⟩ := gen.directed (η.bound 27) W_a hW₀G hWaG
              have hW₁P := gen.proper W₁ hW₁G
              have hρ_nm : ∀ t : Term 5, Name_d N (η.bound 0) (t.eval ρ_c) :=
                env_val_name_l hN hval_c
              have hW₁_f := (forces_regular_l L hN ub_cut_sub0_m ρ_c hρ_nm).1 W_a W₁
                (gen.proper W_a hWaG).1 ⟨hW₁P.1, hW₁P.2, hW₁a⟩ hWa_f
              apply (ub_step_out_read_l hN η).mpr
              exact ⟨W₁, hW₁P.1, hW₁P.2, ((hRX' W₁ (η.bound 27)).mp hW₁₀).2.2,
                u, huT, s, hs_SB, fn0_of_function_l hKPN fu₀, lft_s, c_m, c_u, c_s,
                hc_m, hc_u, hc_s,
                (forces_env_l hN.1 ub_cut_sub0_m ub_cut_sub0_closed_l ρ_c _ (fun _ => rfl) W₁).mp hW₁_f⟩)
            hZF ρ₂₈ O_X hW₀C hW₀_ne hin₂₈
        obtain ⟨W₁, hW₁C, hW₁_ne, hW₁₀, u, huT, s, hs_SB, hfu, hlft,
          c_m, c_u, c_s, hc_m, hc_u, hc_s, hW₁_f⟩ := (ub_step_out_read_l hZF ρ₂₈).mp hout₂₈
        have hW₁_sub_cyl : ∀ z₀, M.mem z₀ W₁ → ∀ y₀, M.PairMember I z₀ y₀ f → M.MemberSubset s y₀ := by
          intro z₀ hz₀ y₀ hzy₀ p hps
          by_contra hp_not
          obtain ⟨i, a₁, hpia₁⟩ := hlft.1.1.1 p hps
          have hia₁ : M.PairMember I i a₁ s := ⟨p, hpia₁, hps⟩
          have hi_m : M.mem i m := hlft.1.input_mem_of_pairMember hia₁
          have hi_ω : M.mem i ω := baire.1.transitive hKP m hm i hi_m
          have ha₁_ω : M.mem a₁ ω := hlft.1.output_mem_of_pairMember hia₁
          have fy₀ := (baire.2 y₀).mp (cont.1.output_mem_of_pairMember hzy₀)
          obtain ⟨a₂, ha₂_ω, hia₂⟩ := fy₀.2.2 i hi_ω
          have ha_ne : a₁ ≠ a₂ := fun eq => hp_not (by
            obtain ⟨q, hq, hqy₀⟩ := eq ▸ hia₂
            exact kpair_unique_l M hZF.1 hq hpia₁ ▸ hqy₀)
          obtain ⟨i₁, hi₁s, hi₁ω⟩ := baire.1.1.2 i hi_ω
          obtain ⟨t_y, ft_y, hrt_y, _⟩ := ds_prefix_l I hZF baire.1 fy₀ hi₁ω
          obtain ⟨O_t, hOt_τ, hOt⟩ := ub_cont_cyl_open_l hZF fseqB topB cont
            ((fseqB t_y).mpr ⟨i₁, hi₁ω, ft_y⟩)
          obtain ⟨W', hW'_iff, hW'_τ⟩ := topX.2.2.2.1 W₁ O_t (hCX_sub W₁ hW₁C) hOt_τ
          have hz₀W' : M.mem z₀ W' := (hW'_iff z₀).mpr ⟨hz₀, (hOt z₀).mpr
            ⟨cont.1.input_mem_of_pairMember hzy₀, fun y' hzy' =>
              cont.1.1.2 z₀ y' y₀ hzy' hzy₀ ▸ (ds_restrict_iff_l I ft_y fy₀.1).mp hrt_y⟩⟩
          have hW'C : M.mem W' C_X := (hC_X W').mpr
            ⟨hW'_τ, fun w hw => ((hC_X W₁).mp hW₁C).2 w ((hW'_iff w).mp hw).1⟩
          have hW'_ne : W' ≠ e₀ := fun eq => he₀ z₀ (eq ▸ hz₀W')
          have hW'_loc : ∀ w, M.mem w W' → ∀ y, M.PairMember I w y f → M.PairMember I i a₂ y := by
            intro w hw y hwy
            have hsub := ((hOt w).mp ((hW'_iff w).mp hw).2).2 y hwy
            obtain ⟨q, hq, hqt⟩ := (hrt_y.2 i a₂).mpr ⟨hi₁s.predecessor_mem, hia₂⟩
            exact ⟨q, hq, hsub q hqt⟩
          let ρ₃₄ : Env M 34 := ⟨[C_X, R_X, e₀, U₁, ω, B, τB, S_B, X, τX, f,
            Γ, Y, F, U_pos, U_neg, τ_f, c_ω, c_Y, c_F, c_pos, c_neg,
            q_nm, m, u, s, W₁, c_m, c_u, c_s, i, a₁, a₂, W'].get, fun _ => C_X⟩
          have hin₃₄ : Formula.satisfies ρ₃₄ ub_mismatch_in_m :=
            (ub_mismatch_in_read_l hZF ρ₃₄).mpr
              ⟨(ub_res_ctx_read_l hZF ρ₂₂).mp hctx, hq_nm, hc_m, hc_u, hc_s, hW₁C, hW₁_ne,
               hW₁_f, hi_ω, ha₁_ω, ha₂_ω, ha_ne, hia₁, hW'C, hW'_ne,
               fun w hw => ((hW'_iff w).mp hw).1, hW'_loc⟩
          exact (Formula.satisfies_falsum_iff ⟨Fin.elim0, ρ₃₄.free⟩).mp
            (forces_of_generics_l (.falsum : Formula 1 0) trivial
              ub_mismatch_in_m ub_mismatch_in_m_freeClosed Fin.elim0
              (.bound 0) (.bound 1) (.bound 2) (.bound 33)
              (fun j => Fin.elim0 j) rfl rfl rfl rfl
              (fun N hN η L _ _ _ hα G gen hW'G ξ _ => by
                obtain ⟨⟨baire', fseqB', topB', topX', cont', he₀', hCX', hRX', hU₁', _,
                  _, _, _, _, _, hτ_nm', hτ_sp', _, _, _, _, _⟩,
                  hq_nm', hc_m', hc_u', hc_s', hW₁C', _, hW₁_f',
                  hi', ha₁', ha₂', ha_ne', hia₁', hW'C', _, hW'₁', hW'_loc'⟩ :=
                  (ub_mismatch_in_read_l hN η).mp hα
                let E_N := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
                have hEN : E_N.Models ZF := preserves_zf_l L hN gen
                let IE := kp_pair_l (ZF.modelsKP hEN)
                have hU₁G : G (η.bound 3) := gen.upward (η.bound 33) (η.bound 3) hW'G hU₁'
                  ((hRX' (η.bound 33) (η.bound 3)).mpr ⟨hW'C', hU₁', ((hCX' (η.bound 33)).mp hW'C').2⟩)
                have hW₁G : G (η.bound 26) := gen.upward (η.bound 33) (η.bound 26) hW'G hW₁C'
                  ((hRX' (η.bound 33) (η.bound 26)).mpr ⟨hW'C', hW₁C', hW'₁'⟩)
                obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hU₁G
                obtain ⟨x_gen, hx_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hτ_nm'
                obtain ⟨_, fx_gen, hedge_in⟩ := ub_real_name_val_l hN L baire' fseqB' topB' topX' cont'
                  he₀' hCX' hRX' hU₁' hτ_nm' hτ_sp' gen kc kf ki hx_val
                obtain ⟨q_val, hq_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hq_nm'
                obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hU₁' (η.bound 0)
                let ρ_c : Env N 5 := ⟨[η.bound 28, η.bound 22, η.bound 27, η.bound 29, η.bound 16].get,
                  fun _ => c0⟩
                let ξ_c : Env E_N 5 := ⟨[k (η.bound 24), q_val, k (η.bound 23), k (η.bound 25), x_gen].get,
                  fun _ => k (η.bound 0)⟩
                have hval_c : Env_val_d hN ρ_c ξ_c := fun t => by
                  cases t with
                  | free _ => exact kc (η.bound 0) c0 hck0
                  | bound j =>
                    exact Fin.cases (kc _ _ hc_u') (Fin.cases hq_val
                      (Fin.cases (kc _ _ hc_m') (Fin.cases (kc _ _ hc_s')
                        (Fin.cases hx_val fun l => Fin.elim0 l)))) j
                have hW₁_f'' := (forces_env_l hN.1 ub_cut_sub0_m ub_cut_sub0_closed_l
                  _ ρ_c (fun _ => rfl) (η.bound 26)).mp hW₁_f'
                have hsat_c := (forcing_truth_l L hN gen ub_cut_sub0_m ub_cut_sub0_closed_l
                  ρ_c ξ_c hval_c).mp ⟨η.bound 26, hW₁G, hW₁_f''⟩
                simp only [ub_cut_sub0_m, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff] at hsat_c
                obtain ⟨p₀, hp₀, hp₀s⟩ := hia₁'
                have he₁ : E_N.PairMember IE (k (η.bound 30)) (k (η.bound 31)) x_gen :=
                  ⟨k p₀, image_kpair_l k kf hp₀, hsat_c.2 (k p₀) ((image_member_l k ki kf).mpr hp₀s)⟩
                have he₂ : E_N.PairMember IE (k (η.bound 30)) (k (η.bound 32)) x_gen :=
                  hedge_in (η.bound 33) (η.bound 30) (η.bound 32) hW'G hi' ha₂' hW'_loc'
                exact (ha_ne' (ki (fx_gen.1.2 (k (η.bound 30)) (k (η.bound 31)) (k (η.bound 32)) he₁ he₂))).elim)
              hZF ρ₃₄ O_X (fun j => Fin.elim0 j) hW'C hW'_ne hin₃₄)
        exact ⟨W₁, hW₁C, hW₁_ne, hW₁₀, u, huT, s, hs_SB, hfu, hlft, hW₁_sub_cyl,
          c_m, c_u, c_s, hc_m, hc_u, hc_s, hW₁_f⟩
      letₛ P_X := ⟪𝒫(X)⟫
      letₛ D_nwd := ⟪N ∈ P_X | Tp_nwd_d(X, τX, N)⟫
      let Em_pred (m W : M.Domain) : Prop :=
        M.mem W C_X ∧ W ≠ e₀ ∧ M.MemberSubset W V_s ∧
          ∃ u, M.mem u T_sd ∧ ∃ s, M.mem s S_B ∧ Fn0_d m Y u ∧
            M.IsLeftFunctionProjection I s u m ω ∧
            (∀ z₀, M.mem z₀ W → ∀ y₀, M.PairMember I z₀ y₀ f → M.MemberSubset s y₀) ∧
            ∃ c_m c_u c_s, Check_d M U₁ m c_m ∧ Check_d M U₁ u c_u ∧ Check_d M U₁ s c_s ∧
              Forces_d M C_X R_X e₀ ub_cut_sub0_m
                ⟨[c_u, q_nm, c_m, c_s, τ_f].get, fun _ => C_X⟩ W
      have compat_u {m₁ u₁ s₁ W₁ c_m₁ c_u₁ c_s₁ m₂ u₂ s₂ W₂ c_m₂ c_u₂ c_s₂ z : M.Domain}
          (hW₁C : M.mem W₁ C_X) (hW₁_ne : W₁ ≠ e₀) (hz₁ : M.mem z W₁)
          (hc_m₁ : Check_d M U₁ m₁ c_m₁) (hc_u₁ : Check_d M U₁ u₁ c_u₁) (hc_s₁ : Check_d M U₁ s₁ c_s₁)
          (hf₁ : Forces_d M C_X R_X e₀ ub_cut_sub0_m ⟨[c_u₁, q_nm, c_m₁, c_s₁, τ_f].get, fun _ => C_X⟩ W₁)
          (hW₂C : M.mem W₂ C_X) (hW₂_ne : W₂ ≠ e₀) (hz₂ : M.mem z W₂)
          (hc_m₂ : Check_d M U₁ m₂ c_m₂) (hc_u₂ : Check_d M U₁ u₂ c_u₂) (hc_s₂ : Check_d M U₁ s₂ c_s₂)
          (hf₂ : Forces_d M C_X R_X e₀ ub_cut_sub0_m ⟨[c_u₂, q_nm, c_m₂, c_s₂, τ_f].get, fun _ => C_X⟩ W₂)
          (hm₁₂ : M.MemberSubset m₁ m₂) : M.MemberSubset u₁ u₂ := by
        by_contra hnot_sub
        obtain ⟨W₁₂, hW₁₂_iff, hW₁₂_τ⟩ := topX.2.2.2.1 W₁ W₂ (hCX_sub W₁ hW₁C) (hCX_sub W₂ hW₂C)
        have hz₁₂ : M.mem z W₁₂ := (hW₁₂_iff z).mpr ⟨hz₁, hz₂⟩
        have hW₁₂C : M.mem W₁₂ C_X := (hC_X W₁₂).mpr
          ⟨hW₁₂_τ, fun w hw => ((hC_X W₁).mp hW₁C).2 w ((hW₁₂_iff w).mp hw).1⟩
        have hW₁₂_ne : W₁₂ ≠ e₀ := fun eq => he₀ z (eq ▸ hz₁₂)
        let ρ₃₈ : Env M 38 := ⟨[C_X, R_X, e₀, U₁, ω, B, τB, S_B, X, τX, f,
          Γ, Y, F, U_pos, U_neg, τ_f, c_ω, c_Y, c_F, c_pos, c_neg,
          q_nm, m₁, u₁, s₁, W₁, c_m₁, c_u₁, c_s₁, m₂, u₂, s₂, W₂, c_m₂, c_u₂, c_s₂, W₁₂].get,
          fun _ => C_X⟩
        have hin₃₈ : Formula.satisfies ρ₃₈ ub_compat_in_m :=
          (ub_compat_in_read_l hZF ρ₃₈).mpr
            ⟨(ub_res_ctx_read_l hZF ρ₂₂).mp hctx, hq_nm, hc_m₁, hc_u₁, hc_s₁, hW₁C, hW₁_ne, hf₁,
             hc_m₂, hc_u₂, hc_s₂, hW₂C, hW₂_ne, hf₂, hm₁₂, hnot_sub, hW₁₂C, hW₁₂_ne,
             fun w hw => ((hW₁₂_iff w).mp hw).1, fun w hw => ((hW₁₂_iff w).mp hw).2⟩
        exact (Formula.satisfies_falsum_iff ⟨Fin.elim0, ρ₃₈.free⟩).mp
          (forces_of_generics_l (.falsum : Formula 1 0) trivial
            ub_compat_in_m ub_compat_in_m_freeClosed Fin.elim0
            (.bound 0) (.bound 1) (.bound 2) (.bound 37)
            (fun j => Fin.elim0 j) rfl rfl rfl rfl
            (fun N hN η L _ _ _ hα G gen hW₁₂G ξ _ => by
              obtain ⟨⟨_, _, _, _, _, _, hCX', hRX', hU₁', _,
                _, _, _, _, _, hτ_nm', _, _, _, _, _, _⟩,
                hq_nm', hc_m₁', hc_u₁', hc_s₁', hW₁C', _, hf₁',
                hc_m₂', hc_u₂', hc_s₂', hW₂C', _, hf₂',
                hm₁₂', hnot_sub', hW₁₂C', _, hW₁₂_₁', hW₁₂_₂'⟩ :=
                (ub_compat_in_read_l hN η).mp hα
              let E_N := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
              have hEN : E_N.Models ZF := preserves_zf_l L hN gen
              let IE := kp_pair_l (ZF.modelsKP hEN)
              have hU₁G : G (η.bound 3) := gen.upward (η.bound 37) (η.bound 3) hW₁₂G hU₁'
                ((hRX' (η.bound 37) (η.bound 3)).mpr ⟨hW₁₂C', hU₁', ((hCX' (η.bound 37)).mp hW₁₂C').2⟩)
              have hW₁G : G (η.bound 26) := gen.upward (η.bound 37) (η.bound 26) hW₁₂G hW₁C'
                ((hRX' (η.bound 37) (η.bound 26)).mpr ⟨hW₁₂C', hW₁C', hW₁₂_₁'⟩)
              have hW₂G : G (η.bound 33) := gen.upward (η.bound 37) (η.bound 33) hW₁₂G hW₂C'
                ((hRX' (η.bound 37) (η.bound 33)).mpr ⟨hW₁₂C', hW₂C', hW₁₂_₂'⟩)
              obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hU₁G
              obtain ⟨x_gen, hx_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hτ_nm'
              obtain ⟨q_val, hq_val⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hq_nm'
              obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hU₁' (η.bound 0)
              let ρ₁ : Env N 5 := ⟨[η.bound 28, η.bound 22, η.bound 27, η.bound 29, η.bound 16].get, fun _ => c0⟩
              let ξ₁ : Env E_N 5 := ⟨[k (η.bound 24), q_val, k (η.bound 23), k (η.bound 25), x_gen].get, fun _ => k (η.bound 0)⟩
              have hv₁ : Env_val_d hN ρ₁ ξ₁ := fun t => by
                cases t with
                | free _ => exact kc (η.bound 0) c0 hck0
                | bound j => exact Fin.cases (kc _ _ hc_u₁') (Fin.cases hq_val
                    (Fin.cases (kc _ _ hc_m₁') (Fin.cases (kc _ _ hc_s₁') (Fin.cases hx_val fun l => Fin.elim0 l)))) j
              have hr₁ := (forcing_truth_l L hN gen ub_cut_sub0_m ub_cut_sub0_closed_l ρ₁ ξ₁ hv₁).mp
                ⟨η.bound 26, hW₁G, (forces_env_l hN.1 ub_cut_sub0_m ub_cut_sub0_closed_l _ ρ₁ (fun _ => rfl) _).mp hf₁'⟩
              let ρ₂ : Env N 5 := ⟨[η.bound 35, η.bound 22, η.bound 34, η.bound 36, η.bound 16].get, fun _ => c0⟩
              let ξ₂ : Env E_N 5 := ⟨[k (η.bound 31), q_val, k (η.bound 30), k (η.bound 32), x_gen].get, fun _ => k (η.bound 0)⟩
              have hv₂ : Env_val_d hN ρ₂ ξ₂ := fun t => by
                cases t with
                | free _ => exact kc (η.bound 0) c0 hck0
                | bound j => exact Fin.cases (kc _ _ hc_u₂') (Fin.cases hq_val
                    (Fin.cases (kc _ _ hc_m₂') (Fin.cases (kc _ _ hc_s₂') (Fin.cases hx_val fun l => Fin.elim0 l)))) j
              have hr₂ := (forcing_truth_l L hN gen ub_cut_sub0_m ub_cut_sub0_closed_l ρ₂ ξ₂ hv₂).mp
                ⟨η.bound 33, hW₂G, (forces_env_l hN.1 ub_cut_sub0_m ub_cut_sub0_closed_l _ ρ₂ (fun _ => rfl) _).mp hf₂'⟩
              simp only [ub_cut_sub0_m, Formula.satisfies_conj_iff, Formula.satisfies_isRestriction_iff IE] at hr₁ hr₂
              have hku_sub : E_N.MemberSubset (k (η.bound 24)) (k (η.bound 31)) := by
                intro p hp
                obtain ⟨i, y, hpiy⟩ := hr₁.1.1 p hp
                have hiy₁ := (hr₁.1.2 i y).mp ⟨p, hpiy, hp⟩
                have hiy₂ : E_N.PairMember IE i y (k (η.bound 31)) :=
                  (hr₂.1.2 i y).mpr ⟨((image_subset_iff_l k ki kf).mpr hm₁₂') i hiy₁.1, hiy₁.2⟩
                obtain ⟨q_p, hqp, hqpu₂⟩ := hiy₂
                exact kpair_unique_l E_N hEN.1 hqp hpiy ▸ hqpu₂
              exact (hnot_sub' ((image_subset_iff_l k ki kf).mp hku_sub)).elim)
            hZF ρ₃₈ O_X (fun j => Fin.elim0 j) hW₁₂C hW₁₂_ne hin₃₈)
      letI : Nonempty M.Domain := M.nonempty
      have hNm_exists (m : M.Domain) (hm : M.mem m ω) :
          ∃ N_m, M.mem N_m D_nwd ∧
            ∀ z, M.mem z V_s → ¬ M.mem z N_m → ∃ W, Em_pred m W ∧ M.mem z W := by
        let ρE : Env M 13 := ⟨[C_X, R_X, e₀, U₁, ω, S_B, f, Y, T_sd, V_s, q_nm, τ_f, m].get, fun _ => C_X⟩
        let φE : UnarySchema 13 := {
          code := closedₛ[by simp [ub_cut_sub0_closed_l, Definitional.Formula.FreeClosed]]
            set! (W C_X R_X e₀ U₁ ω S_B f Y T_sd V_s q_nm τ_f m)
            ⟪W ∈ C_X ∧ W ≠ e₀ ∧ W ⊆ V_s ∧
              ∃ u ∈ T_sd, ∃ s ∈ S_B, fn0_sat_l(m, Y, u) ∧
                Formula.satisfies_isLeftFunctionProjection_iff(s, u, m, ω) ∧
                (∀ z₀ ∈ W, ∀ y₀, rd_entry0_sat_l(z₀, y₀, f) → s ⊆ y₀) ∧
                ∃ c_m c_u c_s, check_sat_l(U₁, m, c_m) ∧ check_sat_l(U₁, u, c_u) ∧
                  check_sat_l(U₁, s, c_s) ∧
                  force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[c_u, q_nm, c_m, c_s, τ_f],
                    C_X, R_X, e₀, W, C_X)⟫ }
        obtain ⟨E_m, hE_m⟩ := ZF.separation_exists_d hZF φE ρE C_X
        have hEm_iff W : M.mem W E_m ↔ Em_pred m W := by
          rw [hE_m W]
          simp only [schema_read, φE, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
            Formula.satisfies_exists_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
            Formula.satisfies_imp_iff, Formula.satisfies_subset_iff, Formula.satisfies_neg_iff,
            Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
            fn0_sat_l hZF.1, Formula.satisfies_isLeftFunctionProjection_iff I,
            rd_entry0_sat_l hZF.1, check_sat_l M hZF.1,
            force_at_anchor_sat_l hZF.1 ub_cut_sub0_m ub_cut_sub0_closed_l]
          exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
        obtain ⟨U_m, hUm_un, hUm_τ⟩ := topX.2.2.2.2 E_m
          (fun W hW => hCX_sub W ((hEm_iff W).mp hW).1)
        letₛ N_m := ⟪z ∈ V_s | z ∉ U_m⟫
        have hNm_nwd : Tp_nwd_d X τX N_m := by
          refine ⟨fun z hz => topX.1 V_s (hCX_sub V_s hVsC) z ((hN_m z).mp hz).1,
            fun U hUτ ⟨x₀, hx₀, _⟩ => ?_⟩
          by_cases hhit : ∃ y, M.mem y U ∧ M.mem y V_s
          · obtain ⟨y, hyU, hyVs⟩ := hhit
            obtain ⟨W₀, hW₀_iff, hW₀_τ⟩ := topX.2.2.2.1 U V_s hUτ (hCX_sub V_s hVsC)
            have hyW₀ : M.mem y W₀ := (hW₀_iff y).mpr ⟨hyU, hyVs⟩
            have hW₀C : M.mem W₀ C_X := (hC_X W₀).mpr
              ⟨hW₀_τ, fun w hw => ((hC_X V_s).mp hVsC).2 w ((hW₀_iff w).mp hw).2⟩
            have hW₀_ne : W₀ ≠ e₀ := fun eq => he₀ y (eq ▸ hyW₀)
            obtain ⟨W₁, hW₁C, hW₁_ne, hW₁₀, rest⟩ :=
              dense_m m hm W₀ hW₀C hW₀_ne fun w hw => ((hW₀_iff w).mp hw).2
            have hne₁ : ∃ z₁, M.mem z₁ W₁ := Classical.byContradiction fun hno =>
              hW₁_ne (hZF.1.eq_of_same_members W₁ e₀ fun w => iff_of_false (fun hw => hno ⟨w, hw⟩) (he₀ w))
            obtain ⟨z₁, hz₁⟩ := hne₁
            have hW₁_Em : M.mem W₁ E_m := (hEm_iff W₁).mpr ⟨hW₁C, hW₁_ne,
              fun w hw => ((hW₀_iff w).mp (hW₁₀ w hw)).2, rest⟩
            exact ⟨W₁, hCX_sub W₁ hW₁C, ⟨z₁, hz₁, trivial⟩,
              fun w hw => ((hW₀_iff w).mp (hW₁₀ w hw)).1,
              fun w hw hNm => ((hN_m w).mp hNm).2 ((hUm_un w).mpr ⟨W₁, hW₁_Em, hw⟩)⟩
          · exact ⟨U, hUτ, ⟨x₀, hx₀, trivial⟩, fun _ h => h,
              fun w hwU hNm => hhit ⟨w, hwU, ((hN_m w).mp hNm).1⟩⟩
        exact ⟨N_m, (hD_nwd N_m).mpr ⟨(hP_X N_m).mpr hNm_nwd.1, hNm_nwd⟩,
          fun z hzVs hnz => (Classical.not_not.mp fun hnu => hnz ((hN_m z).mpr ⟨hzVs, hnu⟩)) |>
            fun hzUm => ((hUm_un z).mp hzUm).imp fun W ⟨hWE, hzW⟩ => ⟨(hEm_iff W).mp hWE, hzW⟩⟩
      let ρN : Env M 14 := ⟨[C_X, R_X, e₀, U₁, ω, S_B, f, Y, T_sd, V_s, q_nm, τ_f, τX, D_nwd].get,
        fun _ => C_X⟩
      let φN : BinarySchema 14 := {
        code := closedₛ[by simp [ub_cut_sub0_closed_l, Definitional.Formula.FreeClosed]]
          set! (N_m m C_X R_X e₀ U₁ ω S_B f Y T_sd V_s q_nm τ_f _ D_nwd)
          ⟪N_m ∈ D_nwd ∧ ∀ z ∈ V_s, z ∉ N_m → ∃ W ∈ C_X, W ≠ e₀ ∧ W ⊆ V_s ∧ z ∈ W ∧
            ∃ u ∈ T_sd, ∃ s ∈ S_B, fn0_sat_l(m, Y, u) ∧
              Formula.satisfies_isLeftFunctionProjection_iff(s, u, m, ω) ∧
              (∀ z₀ ∈ W, ∀ y₀, rd_entry0_sat_l(z₀, y₀, f) → s ⊆ y₀) ∧
              ∃ c_m c_u c_s, check_sat_l(U₁, m, c_m) ∧ check_sat_l(U₁, u, c_u) ∧
                check_sat_l(U₁, s, c_s) ∧
                force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[c_u, q_nm, c_m, c_s, τ_f],
                  C_X, R_X, e₀, W, C_X)⟫ }
      obtain ⟨F_nwd, hFnwd_fn, hFnwd_sp⟩ := ZFC.uniformize_formula_l I hZFC φN ρN
        (X := ω) (Y := D_nwd) fun m hm => by
          obtain ⟨N_m, hNmD, hNm_hit⟩ := hNm_exists m hm
          refine ⟨N_m, hNmD, ?_⟩
          apply (BinarySchema.read_open _ _ ρN m N_m).trans _ |>.mpr
          · refine ⟨hNmD, fun z hzVs hnz => ?_⟩
            obtain ⟨W, ⟨hWC, hW_ne, hWV, rest⟩, hzW⟩ := hNm_hit z hzVs hnz
            exact ⟨W, hWC, hW_ne, hWV, hzW, rest⟩
          · simp only [φN, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
              Formula.satisfies_imp_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
              Formula.satisfies_forall_iff, Formula.satisfies_subset_iff, Formula.satisfies_neg_iff,
              Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
              fn0_sat_l hZF.1, Formula.satisfies_isLeftFunctionProjection_iff I,
              rd_entry0_sat_l hZF.1, check_sat_l M hZF.1,
              force_at_anchor_sat_l hZF.1 ub_cut_sub0_m ub_cut_sub0_closed_l]
            rfl
      have synth_point (z : M.Domain) (hzVs : M.mem z V_s)
          (hgood : ∀ m N_m, M.mem m ω → M.PairMember I m N_m F_nwd → ¬ M.mem z N_m) :
          ∃ y_z, M.PairMember I z y_z f ∧ Tp_projection_d I ω ω Y F T_sd y_z := by
        have hzX : M.mem z X := topX.1 V_s (hCX_sub V_s hVsC) z hzVs
        obtain ⟨y_z, hy_zB, hzy_z⟩ := cont.1.2.2 z hzX
        have fy_z := (baire.2 y_z).mp hy_zB
        have hit_m (m : M.Domain) (hm : M.mem m ω) : ∃ W, Em_pred m W ∧ M.mem z W := by
          obtain ⟨N_m, _, hmN⟩ := hFnwd_fn.2.2 m hm
          have hraw := (BinarySchema.read_open _ _ ρN m N_m).mp (hFnwd_sp m N_m hmN)
          simp only [φN, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
            Formula.satisfies_imp_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
            Formula.satisfies_forall_iff, Formula.satisfies_subset_iff, Formula.satisfies_neg_iff,
            Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
            fn0_sat_l hZF.1, Formula.satisfies_isLeftFunctionProjection_iff I,
            rd_entry0_sat_l hZF.1, check_sat_l M hZF.1,
            force_at_anchor_sat_l hZF.1 ub_cut_sub0_m ub_cut_sub0_closed_l] at hraw
          obtain ⟨W, hWC, hW_ne, hWV, hzW, rest⟩ := hraw.2 z hzVs (hgood m N_m hm hmN)
          exact ⟨W, ⟨hWC, hW_ne, hWV, rest⟩, hzW⟩
        obtain ⟨P_ωY, hP_ωY⟩ := KP.kprod_exists_l hKP ω Y
        let ρG : Env M 13 := ⟨[C_X, R_X, e₀, U₁, ω, S_B, f, Y, T_sd, V_s, q_nm, τ_f, z].get,
          fun _ => C_X⟩
        let φG : UnarySchema 13 := {
          code := closedₛ[by simp [ub_cut_sub0_closed_l, Definitional.Formula.FreeClosed]]
            set! (p C_X R_X e₀ U₁ ω S_B f Y T_sd V_s q_nm τ_f z)
            ⟪∃ m ∈ ω, ∃ W ∈ C_X, W ≠ e₀ ∧ W ⊆ V_s ∧ z ∈ W ∧
              ∃ u ∈ T_sd, ∃ s ∈ S_B, p ∈ u ∧ fn0_sat_l(m, Y, u) ∧
                Formula.satisfies_isLeftFunctionProjection_iff(s, u, m, ω) ∧
                (∀ z₀ ∈ W, ∀ y₀, rd_entry0_sat_l(z₀, y₀, f) → s ⊆ y₀) ∧
                ∃ c_m c_u c_s, check_sat_l(U₁, m, c_m) ∧ check_sat_l(U₁, u, c_u) ∧
                  check_sat_l(U₁, s, c_s) ∧
                  force_at_anchor_sat_l[ub_cut_sub0_m] (rowₛ[c_u, q_nm, c_m, c_s, τ_f],
                    C_X, R_X, e₀, W, C_X)⟫ }
        obtain ⟨g_z, hg_z⟩ := ZF.separation_exists_d hZF φG ρG P_ωY
        have hgz_iff p : M.mem p g_z ↔ ∃ m, M.mem m ω ∧ ∃ W, M.mem W C_X ∧ W ≠ e₀ ∧
            M.MemberSubset W V_s ∧ M.mem z W ∧ ∃ u, M.mem u T_sd ∧ ∃ s, M.mem s S_B ∧
              M.mem p u ∧ Fn0_d m Y u ∧ M.IsLeftFunctionProjection I s u m ω ∧
              (∀ z₀, M.mem z₀ W → ∀ y₀, M.PairMember I z₀ y₀ f → M.MemberSubset s y₀) ∧
              ∃ c_m c_u c_s, Check_d M U₁ m c_m ∧ Check_d M U₁ u c_u ∧ Check_d M U₁ s c_s ∧
                Forces_d M C_X R_X e₀ ub_cut_sub0_m
                  ⟨[c_u, q_nm, c_m, c_s, τ_f].get, fun _ => C_X⟩ W := by
          rw [hg_z p]
          simp only [schema_read, φG, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
            Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
            Formula.satisfies_imp_iff, Formula.satisfies_subset_iff, Formula.satisfies_neg_iff,
            Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
            fn0_sat_l hZF.1, Formula.satisfies_isLeftFunctionProjection_iff I,
            rd_entry0_sat_l hZF.1, check_sat_l M hZF.1,
            force_at_anchor_sat_l hZF.1 ub_cut_sub0_m ub_cut_sub0_closed_l]
          refine ⟨And.right, fun h => ⟨?_, h⟩⟩
          obtain ⟨m, hm, _, _, _, _, _, u, _, _, _, hpu, hfu, _⟩ := h
          obtain ⟨i, hi_m, y, hyY, hp⟩ := hfu.1 p hpu
          exact (hP_ωY p).mpr ⟨i, baire.1.transitive hKP m hm i hi_m, y, hyY, hp⟩
        have hfg_z : M.IsSetFunctionFromTo I g_z ω Y := by
          have htot i (hi : M.mem i ω) : ∃ y, M.mem y Y ∧ M.PairMember I i y g_z := by
            obtain ⟨m, hms, hmω⟩ := baire.1.1.2 i hi
            obtain ⟨W, ⟨hWC, hW_ne, hWV, u, huT, s, hs_SB, hfu, hlft, hcyl,
              c_m, c_u, c_s, hc_m, hc_u, hc_s, hfW⟩, hzW⟩ := hit_m m hmω
            obtain ⟨y, hyY, q_p, hqp, hqpu⟩ := hfu.2.1 i hms.predecessor_mem
            exact ⟨y, hyY, q_p, hqp, (hgz_iff q_p).mpr
              ⟨m, hmω, W, hWC, hW_ne, hWV, hzW, u, huT, s, hs_SB, hqpu, hfu, hlft, hcyl,
               c_m, c_u, c_s, hc_m, hc_u, hc_s, hfW⟩⟩
          refine ⟨⟨fun p hp => by
            obtain ⟨i, _, y, _, hp'⟩ := (hP_ωY p).mp ((hg_z p).mp hp).1
            exact ⟨i, y, hp'⟩, ?_⟩,
            fun i => ⟨fun hi => (htot i hi).elim fun y hy => ⟨y, hy.2⟩, fun ⟨y, q_p, hqp, hqpg⟩ => by
              obtain ⟨i', hi', y', _, hqp'⟩ := (hP_ωY q_p).mp ((hg_z q_p).mp hqpg).1
              exact (kpair_injective_l M hqp hqp').1 ▸ hi'⟩, htot⟩
          rintro i y₁ y₂ ⟨p₁, hp₁, hp₁g⟩ ⟨p₂, hp₂, hp₂g⟩
          obtain ⟨m₁, hm₁, W₁, hW₁C, hW₁_ne, _, hz₁, u₁, _, s₁, _, hpu₁, hfu₁, _, _,
            c_m₁, c_u₁, c_s₁, hc_m₁, hc_u₁, hc_s₁, hf₁⟩ := (hgz_iff p₁).mp hp₁g
          obtain ⟨m₂, hm₂, W₂, hW₂C, hW₂_ne, _, hz₂, u₂, _, s₂, _, hpu₂, hfu₂, _, _,
            c_m₂, c_u₂, c_s₂, hc_m₂, hc_u₂, hc_s₂, hf₂⟩ := (hgz_iff p₂).mp hp₂g
          rcases (baire.1.isOrdinal hKP).compare_eq_l hZF.1 hm₁ hm₂ with rfl | h₁₂ | h₂₁
          · have hsub := compat_u hW₁C hW₁_ne hz₁ hc_m₁ hc_u₁ hc_s₁ hf₁
              hW₂C hW₂_ne hz₂ hc_m₂ hc_u₂ hc_s₂ hf₂ fun _ h => h
            exact (fn0_function_l hKP hfu₂).1.2 i y₁ y₂ ⟨p₁, hp₁, hsub p₁ hpu₁⟩ ⟨p₂, hp₂, hpu₂⟩
          · have hsub := compat_u hW₁C hW₁_ne hz₁ hc_m₁ hc_u₁ hc_s₁ hf₁
              hW₂C hW₂_ne hz₂ hc_m₂ hc_u₂ hc_s₂ hf₂ ((baire.1.members_areOrdinals hKP m₂ hm₂).transitive m₁ h₁₂)
            exact (fn0_function_l hKP hfu₂).1.2 i y₁ y₂ ⟨p₁, hp₁, hsub p₁ hpu₁⟩ ⟨p₂, hp₂, hpu₂⟩
          · have hsub := compat_u hW₂C hW₂_ne hz₂ hc_m₂ hc_u₂ hc_s₂ hf₂
              hW₁C hW₁_ne hz₁ hc_m₁ hc_u₁ hc_s₁ hf₁ ((baire.1.members_areOrdinals hKP m₁ hm₁).transitive m₂ h₂₁)
            exact (fn0_function_l hKP hfu₁).1.2 i y₁ y₂ ⟨p₁, hp₁, hpu₁⟩ ⟨p₂, hp₂, hsub p₂ hpu₂⟩
        have hbr : Branch_d F T_sd g_z := (tree_branch_l I hZF baire.1 trees.space hfg_z).mpr fun m hm => by
          obtain ⟨W, ⟨hWC, hW_ne, hWV, u, huT, s, hs_SB, hfu, hlft, hcyl,
            c_m, c_u, c_s, hc_m, hc_u, hc_s, hfW⟩, hzW⟩ := hit_m m hm
          have hsub : M.MemberSubset u g_z := fun p hpu => (hgz_iff p).mpr
            ⟨m, hm, W, hWC, hW_ne, hWV, hzW, u, huT, s, hs_SB, hpu, hfu, hlft, hcyl,
             c_m, c_u, c_s, hc_m, hc_u, hc_s, hfW⟩
          exact ⟨u, huT, (ds_restrict_iff_l I (fn0_function_l hKP hfu) hfg_z.1).mpr hsub⟩
        have hlft_gz : M.IsLeftFunctionProjection I y_z g_z ω ω := ⟨fy_z, fun i a => by
          constructor
          · intro hia
            have hi : M.mem i ω := fy_z.input_mem_of_pairMember hia
            obtain ⟨m, hms, hmω⟩ := baire.1.1.2 i hi
            obtain ⟨W, ⟨hWC, hW_ne, hWV, u, huT, s, hs_SB, hfu, hlft, hcyl,
              c_m, c_u, c_s, hc_m, hc_u, hc_s, hfW⟩, hzW⟩ := hit_m m hmω
            obtain ⟨a', _, hia'⟩ := hlft.1.2.2 i hms.predecessor_mem
            have hia'_y : M.PairMember I i a' y_z :=
              hia'.elim fun q hq => ⟨q, hq.1, hcyl z hzW y_z hzy_z q hq.2⟩
            have ea : a' = a := fy_z.1.2 i a' a hia'_y hia
            subst ea
            obtain ⟨v, γ_v, ⟨q_u, hqu, hqu_m⟩, hvγ⟩ := (hlft.2 i a').mp hia'
            exact ⟨v, γ_v, ⟨q_u, hqu, (hgz_iff q_u).mpr
              ⟨m, hmω, W, hWC, hW_ne, hWV, hzW, u, huT, s, hs_SB, hqu_m, hfu, hlft, hcyl,
               c_m, c_u, c_s, hc_m, hc_u, hc_s, hfW⟩⟩, hvγ⟩
          · rintro ⟨v, γ_v, ⟨q_g, hqg, hqgg⟩, hvγ⟩
            obtain ⟨m, _, W, _, _, _, hzW, u, _, s, _, hqgu, _, hlft, hcyl, _⟩ := (hgz_iff q_g).mp hqgg
            obtain ⟨q_s, hqs, hqss⟩ := (hlft.2 i a).mpr ⟨v, γ_v, ⟨q_g, hqg, hqgu⟩, hvγ⟩
            exact ⟨q_s, hqs, hcyl z hzW y_z hzy_z q_s hqss⟩⟩
        exact ⟨y_z, hzy_z, g_z, hfg_z, hbr, hlft_gz⟩
      have hneVs : ∃ z_s, M.mem z_s V_s := Classical.byContradiction fun hno =>
        hVs_ne (hZF.1.eq_of_same_members V_s e₀ fun w => iff_of_false (fun hw => hno ⟨w, hw⟩) (he₀ w))
      obtain ⟨z_s, hz_s⟩ := hneVs
      have hz_sU₁ : M.mem z_s U₁ := ((hC_X V_s).mp hVsC).2 z_s hz_s
      cases b_pos
      · subst hT_eq
        letₛ T_ve := ⟪z ∈ V_s | z ∈ E⟫
        have hTve_mg : Tp_meager_d ω X τX T_ve :=
          ⟨fun z hz => hEX z ((hT_ve z).mp hz).2,
           D_nwd, F_nwd, fn0_of_function_l hKP hFnwd_fn, fun N hN => ((hD_nwd N).mp hN).2,
           fun z hz => by
            obtain ⟨hzVs, hzE⟩ := (hT_ve z).mp hz
            by_contra hno
            obtain ⟨y_z, hzy_z, hproj⟩ := synth_point z hzVs
              fun m N_m hm hmN hzN => hno ⟨m, hm, N_m, hFnwd_fn.output_mem_of_pairMember hmN, hmN, hzN⟩
            obtain ⟨_, y', hy'A, hzy'⟩ := (hE_pre z).mp hzE
            have ey : y' = y_z := cont.1.1.2 z y' y_z hzy' hzy_z
            exact ((trees.proj_neg y_z).mp hproj).2 (ey ▸ hy'A)⟩
        have hVs_Gn : M.mem V_s G_n := (hG_n V_s).mpr ⟨hCX_sub V_s hVsC, T_ve, hT_ve, hTve_mg⟩
        have hz_Un : M.mem z_s U_n := (hUn_un z_s).mpr ⟨V_s, hVs_Gn, hz_s⟩
        have hz_Lpn : M.mem z_s L_pn := hUpn_subL z_s ((hUpn_iff z_s).mpr (Or.inr hz_Un))
        exact ((hU₁_mem z_s).mp hz_sU₁).2 ((hL_bad z_s).mpr (Or.inl hz_Lpn))
      · subst hT_eq
        letₛ T_vc := ⟪z ∈ V_s | z ∈ E_c⟫
        have hTvc_mg : Tp_meager_d ω X τX T_vc :=
          ⟨fun z hz => ((hE_c z).mp ((hT_vc z).mp hz).2).1,
           D_nwd, F_nwd, fn0_of_function_l hKP hFnwd_fn, fun N hN => ((hD_nwd N).mp hN).2,
           fun z hz => by
            obtain ⟨hzVs, hzEc⟩ := (hT_vc z).mp hz
            by_contra hno
            obtain ⟨y_z, hzy_z, hproj⟩ := synth_point z hzVs
              fun m N_m hm hmN hzN => hno ⟨m, hm, N_m, hFnwd_fn.output_mem_of_pairMember hmN, hmN, hzN⟩
            exact ((hE_c z).mp hzEc).2
              ((hE_pre z).mpr ⟨((hE_c z).mp hzEc).1, y_z, (trees.proj_pos y_z).mp hproj, hzy_z⟩)⟩
        have hVs_Gp : M.mem V_s G_p := (hG_p V_s).mpr ⟨hCX_sub V_s hVsC, T_vc, hT_vc, hTvc_mg⟩
        have hz_Up : M.mem z_s U_p := (hUp_un z_s).mpr ⟨V_s, hVs_Gp, hz_s⟩
        have hz_Lpn : M.mem z_s L_pn := hUpn_subL z_s ((hUpn_iff z_s).mpr (Or.inl hz_Up))
        exact ((hU₁_mem z_s).mp hz_sU₁).2 ((hL_bad z_s).mpr (Or.inl hz_Lpn))
    obtain ⟨V_s, hVsC, hVs_ne, q_nm, hq_nm, hside⟩ := (ub_pick_out_read_l hZF ρ₂₂).mp hpick
    rcases hside with hpos_f | hneg_f
    · exact close_side (b_pos := true) rfl rfl hVsC hVs_ne hq_nm hpos_f
    · exact close_side (b_pos := false) rfl rfl hVsC hVs_ne hq_nm hneg_f
  · letₛ N_bd_pn := ⟪x ∈ L_pn | x ∉ U_pn⟫
    letₛ N_bd_m := ⟪x ∈ L_m | x ∉ O_m⟫
    have hbd_pn_mg : Tp_meager_d ω X τX N_bd_pn :=
      tp_nwd_meager_l hZF baire.1 (tp_closure_diff_nwd_l hZF topX hUpn_τ hUpn_subL hLpn_pt hN_bd_pn)
    have hbd_m_mg : Tp_meager_d ω X τX N_bd_m :=
      tp_nwd_meager_l hZF baire.1 (tp_closure_diff_nwd_l hZF topX hOm_τ hOm_subL hLm_pt hN_bd_m)
    letₛ S₁₂ := ⟪T_p ∪ T_n⟫
    letₛ S₁₂₃ := ⟪S₁₂ ∪ O_m⟫
    letₛ S₁₂₃₄ := ⟪S₁₂₃ ∪ N_bd_pn⟫
    letₛ S_all := ⟪S₁₂₃₄ ∪ N_bd_m⟫
    have hS_mg : Tp_meager_d ω X τX S_all :=
      tp_meager_union_l hZF
        (tp_meager_union_l hZF
          (tp_meager_union_l hZF (tp_meager_union_l hZF hTp_mg hTn_mg hS₁₂) hOm_mg hS₁₂₃)
          hbd_pn_mg hS₁₂₃₄)
        hbd_m_mg hS_all
    refine ⟨hEX, U_p, hUp_τ, S_all, fun x hx_sym => ?_, hS_mg⟩
    rcases hx_sym with ⟨hxE, hnxUp⟩ | ⟨hxUp, hnxE⟩
    · have hxX : M.mem x X := hEX x hxE
      have hxLbad : M.mem x L_bad := Classical.byContradiction fun hnL =>
        hneU₁ ⟨x, (hU₁_mem x).mpr ⟨hxX, hnL⟩⟩
      rcases (hL_bad x).mp hxLbad with hxLpn | hxLm
      · by_cases hxUn : M.mem x U_n
        · exact (hS_all x).mpr (Or.inl ((hS₁₂₃₄ x).mpr (Or.inl ((hS₁₂₃ x).mpr
            (Or.inl ((hS₁₂ x).mpr (Or.inr ((hTn x).mpr ⟨hxUn, hxE⟩))))))))
        · have hnxUpn : ¬ M.mem x U_pn := fun h => ((hUpn_iff x).mp h).elim hnxUp hxUn
          exact (hS_all x).mpr (Or.inl ((hS₁₂₃₄ x).mpr (Or.inr ((hN_bd_pn x).mpr ⟨hxLpn, hnxUpn⟩))))
      · by_cases hxOm : M.mem x O_m
        · exact (hS_all x).mpr (Or.inl ((hS₁₂₃₄ x).mpr (Or.inl ((hS₁₂₃ x).mpr (Or.inr hxOm)))))
        · exact (hS_all x).mpr (Or.inr ((hN_bd_m x).mpr ⟨hxLm, hxOm⟩))
    · have hxX : M.mem x X := topX.1 U_p hUp_τ x hxUp
      exact (hS_all x).mpr (Or.inl ((hS₁₂₃₄ x).mpr (Or.inl ((hS₁₂₃ x).mpr
        (Or.inl ((hS₁₂ x).mpr (Or.inl ((hTp x).mpr ⟨hxUp, (hE_c x).mpr ⟨hxX, hnxE⟩⟩))))))))

section EmptyPosetTrees
variable (hZF : M.Models ZF)

set_predicate Ub_empty_in_d / ub_empty_in_m (v:assign[17]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)) satisfies ub_empty_in_read_l :=
  ⟪Formula.satisfies_isOmega_iff(v[4]) ∧ Formula.satisfies_isEmpty_iff(v[5]) ∧
    v[5] ∈ v[6] ∧ Formula.satisfies_isCartesianProduct_iff(v[7], v[4], v[6]) ∧
    Fseq_space_d(v[4], v[7], v[8]) ∧
    check_sat_l(v[3], v[4], v[9]) ∧ check_sat_l(v[3], v[4], v[10]) ∧
    check_sat_l(v[3], v[7], v[11]) ∧ check_sat_l(v[3], v[8], v[12]) ∧
    check_sat_l(v[3], v[5], v[13]) ∧ check_sat_l(v[3], v[7], v[14]) ∧
    check_sat_l(v[3], v[8], v[15]) ∧ check_sat_l(v[3], v[8], v[16])⟫

end EmptyPosetTrees

/-- A = ∅ 零成本退化（纯 ZF 最弱前提，零 AC！）：空正树 e 与单点字母表 Γ = {e} 上的全序列空间 F = (ω × {e})^{<ω}
直接构成 Ub_poset_trees_d hZF C R_C z_C ω B e Γ Y F e F（3 行将 wd_lar_trees_ad_l 特化为 wd_lr_ad_l）。 -/
theoremₛ ub_empty_poset_trees_l (hZF : M.Models ZF)
    {C R_C z_C ω B e : M.Domain} (O : Cond_order_d M C R_C z_C)
    (baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B)
    (he : ∀ x, ¬ M.mem x e) :
    ∃ Γ Y F, Ub_poset_trees_d hZF C R_C z_C ω B e Γ Y F e F := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  letₛ Γ := ⟪{e, e}⟫
  have heΓ : M.mem e Γ := (hΓ e).mpr (Or.inl rfl)
  obtain ⟨Y, hY⟩ := KP.kprod_exists_l hKP ω Γ
  obtain ⟨F, hF⟩ := ZF.fseq_space_exists_l I hZF baire.1 Y
  have full_proj : ∀ {N : Structure.{u}} (hN : N.Models ZF) {ω₀ e₀ Γ₀ Y₀ F₀ x : N.Domain},
      N.mem e₀ Γ₀ →
      N.IsCartesianProduct (kp_pair_l (ZF.modelsKP hN)) Y₀ ω₀ Γ₀ →
      N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hN)) x ω₀ ω₀ →
      Tp_projection_d (kp_pair_l (ZF.modelsKP hN)) ω₀ ω₀ Y₀ F₀ F₀ x := by
    intro N hN ω₀ e₀ Γ₀ Y₀ F₀ x he₀Γ hY₀ fx
    let IN := kp_pair_l (ZF.modelsKP hN)
    let ρq : Env N 2 := envₛ[x, e₀]
    let φq : BinarySchema 2 := {
      code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
        (kpair_m (.bound 1) .newest (.bound 4))) }
    have satq i y : φq.denote ρq i y ↔ ∃ a, N.PairMember IN i a x ∧ KPair_d N y a e₀ := by
      simp only [φq, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l hN.1, kpair_sat_l N hN.1, Definitional.Term.eval_weaken,
        Definitional.Term.eval_newest]
      rfl
    obtainₛ (point) q, fq, gq := ⟪i ∈ ω₀ ↦ y ∈ Y₀ | satq(i, y)⟫ using IN
    case value =>
      intro i hi
      obtain ⟨a, ha, hia⟩ := fx.2.2 i hi
      obtain ⟨y, hya⟩ := IN.total a e₀
      refine ⟨y, (hY₀ y).mpr ⟨a, ha, e₀, he₀Γ, hya⟩, ⟨a, hia, hya⟩, ?_⟩
      rintro y' ⟨a', hia', hya'⟩
      have ea : a' = a := fx.1.2 i a' a hia' hia
      subst ea
      exact kpair_unique_l N hN.1 hya' hya
    refine ⟨q, fq, fun _ hs _ => hs, fx, fun i a => ⟨fun hia => ?_, fun ⟨y, c, hiy, hyac⟩ => ?_⟩⟩
    · have hi : N.mem i ω₀ := fx.input_mem_of_pairMember hia
      obtain ⟨y, _, hiy⟩ := fq.2.2 i hi
      obtain ⟨_, a', hia', hya'⟩ := (gq i y).mp hiy
      have ea : a' = a := fx.1.2 i a' a hia' hia
      exact ⟨y, e₀, hiy, ea ▸ hya'⟩
    · obtain ⟨_, a', hia', hya'⟩ := (gq i y).mp hiy
      obtain ⟨rfl, _⟩ := kpair_injective_l N hyac hya'
      exact hia'
  have htree_pos : Tree_d F e := ⟨fun s hs => (he s hs).elim, fun s hs => (he s hs).elim⟩
  have htree_neg : Tree_d F F := ⟨fun _ h => h, fun _ _ _ ht _ => ht⟩
  have hfc : Ub_force_cover_d C R_C z_C ω Y F e F := by
    intro p hpC hp_ne η hck
    let ρ₁₇ : Env M 17 := ⟨[C, R_C, z_C, p, ω, e, Γ, Y, F,
      η.bound 0, η.bound 1, η.bound 2, η.bound 3,
      η.bound 4, η.bound 5, η.bound 6, η.bound 7].get, η.free⟩
    have hin₁₇ : Formula.satisfies ρ₁₇ ub_empty_in_m :=
      (ub_empty_in_read_l hZF ρ₁₇).mpr
        ⟨baire.1, he, heΓ, hY, hF,
         hck 0, hck 1, hck 2, hck 3, hck 4, hck 5, hck 6, hck 7⟩
    let e_tm : Fin 8 → Term 17 := fun i => .bound ⟨i.val + 9, by omega⟩
    have hnames : ∀ i : Fin 8, Name_d M C ((e_tm i).eval ρ₁₇) :=
      Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 0))
        (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 1))
          (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 2))
            (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 3))
              (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 4))
                (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 5))
                  (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 6))
                    (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 7))
                      fun i => Fin.elim0 i)))))))
    have hraw := forces_of_generics_l td_cover0_m td_cover0_closed_l
      ub_empty_in_m ub_empty_in_m_freeClosed e_tm
      (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (fun _ => rfl) rfl rfl rfl rfl
      (fun N hN ηN L _ _ _ hα G gen hpG ξ hξ => by
        obtain ⟨hw', _, heΓ', hY', _, c0, c1, c2, c3, c4, c5, c6, c7⟩ :=
          (ub_empty_in_read_l hN ηN).mp hα
        let E_N := extension_l N hN (ηN.bound 0) (ηN.bound 1) (ηN.bound 2) G
        have hEN : E_N.Models ZF := preserves_zf_l L hN gen
        let IE := kp_pair_l (ZF.modelsKP hEN)
        obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hpG
        have e0 := qval_unique_l (hξ 0) (kc _ _ c0)
        have e1 := qval_unique_l (hξ 1) (kc _ _ c1)
        have e2 := qval_unique_l (hξ 2) (kc _ _ c2)
        have e3 := qval_unique_l (hξ 3) (kc _ _ c3)
        have e4 := qval_unique_l (hξ 4) (kc _ _ c4)
        have e5 := qval_unique_l (hξ 5) (kc _ _ c5)
        have e6 := qval_unique_l (hξ 6) (kc _ _ c6)
        have e7 := qval_unique_l (hξ 7) (kc _ _ c7)
        apply (td_cover_sat_l IE hEN.1 ξ
          (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr
        dsimp only [Definitional.Term.eval]
        rw [e0, e1, e2, e3, e4, e5, e6, e7]
        have hY_E := image_product_l (hEM := hN.1) (hPM := KP.exists_pair (ZF.modelsKP hN))
          (hEN := hEN.1) (hPN := KP.exists_pair (ZF.modelsKP hEN)) k ki kf hY'
        exact fun x fx => Or.inr (full_proj hEN ((image_member_l k ki kf).mpr heΓ') hY_E fx))
      hZF ρ₁₇ O hnames hpC hp_ne hin₁₇
    exact (forces_env_l hZF.1 td_cover0_m td_cover0_closed_l _ η (by rowₛ) p).mp hraw
  refine ⟨Γ, Y, F, ⟨⟨baire.1, O, hY, hF, htree_pos, htree_neg, hfc⟩,
    baire, fun x hx => (he x hx).elim, ?_, ?_⟩⟩
  · intro x
    refine ⟨?_, fun hx => (he x hx).elim⟩
    rintro ⟨q, _, br, _⟩
    obtain ⟨z₀, hz₀, hz₀ω⟩ := baire.1.1.1
    have hz₀F : M.mem z₀ F := (hF z₀).mpr ⟨z₀, hz₀ω, ds_empty_fun_l I hz₀⟩
    exact (he z₀ (br z₀ hz₀F fun u hu => (hz₀ u hu).elim)).elim
  · intro x
    exact ⟨fun ⟨_, _, _, fx, _⟩ => ⟨(baire.2 x).mpr fx, he x⟩,
      fun ⟨hxB, _⟩ => full_proj hZF heΓ hY ((baire.2 x).mp hxB)⟩


/-! ## 四、FMW92 `(1) ⇒ (2)`：从拓扑泛 Baire 构造任意偏序互补树对 `ub_top_poset_trees_l`（零布尔代数、零 `Collapse/*`、零 `sorry`） -/

/-! ### 1. 纯 Δ₀ 反射条件茎、好实数名与树节点核（与 Layer 4 `UbTreeCompression` 共享） -/

/-- 纯 Δ₀ 反射加强序：r, p ∈ C \ {z} 且 r = p 或 ⟨r, p⟩ ∈ Q（兼容含极小原子条件的偏序）。 -/
set_predicate Below0_d / below0_m (C Q z r p) in M :=
  ⟪r ∈ C ∧ p ∈ C ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(r, z) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) ∧
    (Formula.satisfies_extensionalEq_iff_eq(r, p) ∨ rd_entry0_sat_l(r, p, Q))⟫

theoremₛ below0_delta_l {d} (C Q z r p : Term d) : (below0_m C Q z r p).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _)
    (.conj (.neg (.atom _ _ _)) (.conj (.neg (.atom _ _ _))
      (.disj (.atom _ _ _) (rd_entry0_delta_l ..)))))

theoremₛ below0_refl_l {C Q z p : M.Domain} (hp : M.mem p C) (hne : p ≠ z) :
    Below0_d C Q z p p :=
  ⟨hp, hp, hne, hne, Or.inl rfl⟩

theoremₛ below0_trans_l {C Q z r q p : M.Domain} (O : Cond_order_d M C Q z)
    (h₁ : Below0_d C Q z r q) (h₂ : Below0_d C Q z q p) : Below0_d C Q z r p := by
  obtain ⟨hrC, hqC, hrz, _, hrq⟩ := h₁
  obtain ⟨_, hpC, _, hpz, hqp⟩ := h₂
  have erq : Entry_d M r q Q := hrq.elim (fun e => e ▸ O.refl q hqC) id
  have eqp : Entry_d M q p Q := hqp.elim (fun e => e ▸ O.refl p hpC) id
  exact ⟨hrC, hpC, hrz, hpz, Or.inr (O.trans r q p hrC hqC hpC erq eqp)⟩

theoremₛ below0_iff_below_l {C Q z r p : M.Domain} (O : Cond_order_d M C Q z)
    (hp : M.mem p C) (hpz : p ≠ z) : Below0_d C Q z r p ↔ Below_d M C Q z r p :=
  ⟨fun ⟨hrC, _, hrz, _, hrp⟩ => ⟨hrC, hrz, hrp.elim (fun e => e ▸ O.refl p hp) id⟩,
   fun ⟨hrC, hrz, hrp⟩ => ⟨hrC, hp, hrz, hpz, Or.inr hrp⟩⟩

/-- 纯 Δ₀ 二层有序对读取：∃ u, u = ⟨n, m⟩ ∧ ⟨u, q⟩ ∈ σ（全部中间元有界于 σ 的两层成员，零 ω×ω 参数）。 -/
set_predicate Nice_mem0_d / nice_mem0_m (σ n m q) in M :=
  ⟪∃ w ∈ σ, ∃ a ∈ w, ∃ u ∈ a, kpair0_sat_l(u, n, m) ∧ kpair0_sat_l(w, u, q)⟫

theoremₛ nice_mem0_delta_l {d} (σ n m q : Term d) : (nice_mem0_m σ n m q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

theoremₛ nice_mem0_iff_l {σ n m q : M.Domain} :
    Nice_mem0_d σ n m q ↔ ∃ u, KPair_d M u n m ∧ Rd_entry_d u q σ :=
  ⟨fun ⟨w, hwσ, _, _, u, _, hunm, hwuq⟩ => ⟨u, hunm, w, hwuq, hwσ⟩,
   fun ⟨u, hunm, w, hwuq, hwσ⟩ =>
     ((kpair_union_l M hwuq u).mpr (Or.inl rfl)).elim fun a ⟨haw, hua⟩ =>
       ⟨w, hwσ, a, haw, u, hua, hunm, hwuq⟩⟩

/-- 纯 Δ₀ 好实数名谓词（5 参 `(C, Q, z, ω, σ)` 与 `UbTreeCompression` 严格对齐）。 -/
set_predicate Nice_real0_d / nice_real0_m (C Q z ω σ) in M :=
  ⟪(∀ w ∈ σ, ∃ a ∈ w, ∃ u ∈ a, ∃ n ∈ ω, ∃ m ∈ ω, ∃ q ∈ C,
     ¬ Formula.satisfies_extensionalEq_iff_eq(q, z) ∧
     kpair0_sat_l(u, n, m) ∧ kpair0_sat_l(w, u, q)) ∧
   (∀ n ∈ ω, ∀ m₁ ∈ ω, ∀ m₂ ∈ ω, ∀ q₁ ∈ C, ∀ q₂ ∈ C,
     Nice_mem0_d(σ, n, m₁, q₁) → Nice_mem0_d(σ, n, m₂, q₂) →
     (∃ v ∈ C, Below0_d(C, Q, z, v, q₁) ∧ Below0_d(C, Q, z, v, q₂)) →
     Formula.satisfies_extensionalEq_iff_eq(m₁, m₂)) ∧
   (∀ n ∈ ω, ∀ p ∈ C, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) →
     ∃ r ∈ C, ∃ m ∈ ω, Below0_d(C, Q, z, r, p) ∧ Nice_mem0_d(σ, n, m, r))⟫

theoremₛ nice_real0_delta_l {d} (C Q z ω σ : Term d) : (nice_real0_m C Q z ω σ).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (.neg (.atom _ _ _)) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))))))))
    (.conj (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (nice_mem0_delta_l ..) (.imp (nice_mem0_delta_l ..)
          (.imp (.existsMem _ (.conj (below0_delta_l ..) (below0_delta_l ..))) (.atom _ _ _)))))))))
      (.forallMem _ (.forallMem _ (.imp (.neg (.atom _ _ _))
        (.existsMem _ (.existsMem _ (.conj (below0_delta_l ..) (nice_mem0_delta_l ..))))))))

/-- 纯 Δ₀ 非空反射单调有限条件茎：长度 l = succ(m) ∈ ω，各项 ∈ C \ {z} 且相邻步满足 Below0_d。 -/
set_predicate Ch_stem_d / ch_stem_m (C Q z ω t) in M :=
  ⟪∃ l ∈ ω, ∃ m ∈ ω, KP.succ0_sat_l(l, m) ∧ Fn0_d(l, C, t) ∧
    (∀ i ∈ l, ∀ p ∈ C, rd_entry0_sat_l(i, p, t) → ¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧
    (∀ i ∈ l, ∀ j ∈ l, KP.succ0_sat_l(j, i) → ∀ p ∈ C, ∀ q ∈ C,
      rd_entry0_sat_l(i, p, t) → rd_entry0_sat_l(j, q, t) → Below0_d(C, Q, z, q, p))⟫

theoremₛ ch_stem_delta_l {d} (C Q z ω t : Term d) : (ch_stem_m C Q z ω t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (.atom _ _ _)))))
      (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
        (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
          (.imp (rd_entry0_delta_l ..) (below0_delta_l ..))))))))))))

/-- 纯 Δ₀ 非空茎末项读取：dom(t) = l = succ(m) ∈ ω 且 t(m) = q ∈ C。 -/
set_predicate Last0_d / last0_m (ω C t q) in M :=
  ⟪q ∈ C ∧ ∃ l ∈ ω, ∃ m ∈ ω, KP.succ0_sat_l(l, m) ∧ Fn0_d(l, C, t) ∧ rd_entry0_sat_l(m, q, t)⟫

theoremₛ last0_delta_l {d} (ω C t q : Term d) : (last0_m ω C t q).IsDelta0 :=
  .conj (.mem _ _) (.existsMem _ (.existsMem _
    (.conj (KP.succ0_delta_l ..) (.conj (fn0_delta_l ..) (rd_entry0_delta_l ..)))))

theoremₛ ch_stem_last_l {C Q z ω t : M.Domain} (ht : Ch_stem_d C Q z ω t) :
    ∃ q, M.mem q C ∧ q ≠ z ∧ Last0_d ω C t q := by
  obtain ⟨l, hlω, m, hmω, hlm, hfn, hnz, _⟩ := ht
  have hml : M.mem m l := hlm.predecessor_mem
  obtain ⟨q, hqC, hmq⟩ := hfn.2.1 m hml
  exact ⟨q, hqC, hnz m hml q hqC hmq, hqC, l, hlω, m, hmω, hlm, hfn, hmq⟩

theoremₛ last0_unique_l (hKP : M.Models KP) {ω C t q₁ q₂ : M.Domain}
    (hw : M.IsOmega ω) (h₁ : Last0_d ω C t q₁) (h₂ : Last0_d ω C t q₂) : q₁ = q₂ := by
  obtain ⟨hq₁C, l₁, _, m₁, hm₁ω, hlm₁, hfn₁, hm₁q₁⟩ := h₁
  obtain ⟨hq₂C, l₂, _, m₂, _, hlm₂, hfn₂, hm₂q₂⟩ := h₂
  have el : l₁ = l₂ := hfn₁.domain_eq_l hKP.1 hfn₂
  subst el
  have em : m₁ = m₂ := by
    rcases (hlm₂ m₁).mp hlm₁.predecessor_mem with h₁₂ | hsm
    · rcases (hlm₁ m₂).mp hlm₂.predecessor_mem with h₂₁ | hsm'
      · exact (KP.mem_irrefl_d hKP m₁ (((hw.isOrdinal hKP).mem hm₁ω).transitive m₂ h₂₁ m₁ h₁₂)).elim
      · exact (hKP.1.eq_of_same_members m₂ m₁ hsm').symm
    · exact hKP.1.eq_of_same_members m₁ m₂ hsm
  subst em
  exact hfn₁.2.2 m₁ hlm₁.predecessor_mem q₁ hq₁C q₂ hq₂C hm₁q₁ hm₂q₂

/-- 纯 Δ₀ 决定链纤维点：单调链 c : ω → C \ {z} 对每个 n ∈ ω 皆有某步 c(k) 决定 σ(n)。 -/
set_predicate Ch_point_d / ch_point_m (C Q z ω σ c) in M :=
  ⟪Fn0_d(ω, C, c) ∧
    (∀ i ∈ ω, ∀ p ∈ C, rd_entry0_sat_l(i, p, c) → ¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧
    (∀ i ∈ ω, ∀ j ∈ ω, KP.succ0_sat_l(j, i) → ∀ p ∈ C, ∀ q ∈ C,
      rd_entry0_sat_l(i, p, c) → rd_entry0_sat_l(j, q, c) → Below0_d(C, Q, z, q, p)) ∧
    (∀ n ∈ ω, ∃ k ∈ ω, ∃ m ∈ ω, ∃ p ∈ C, ∃ r ∈ C,
      rd_entry0_sat_l(k, p, c) ∧ Below0_d(C, Q, z, p, r) ∧ Nice_mem0_d(σ, n, m, r))⟫

theoremₛ ch_point_delta_l {d} (C Q z ω σ c : Term d) : (ch_point_m C Q z ω σ c).IsDelta0 :=
  .conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (.atom _ _ _)))))
      (.conj (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
          (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
            (.imp (rd_entry0_delta_l ..) (below0_delta_l ..))))))))
        (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
          (.conj (rd_entry0_delta_l ..) (.conj (below0_delta_l ..) (nice_mem0_delta_l ..))))))))))

/-- 纯 Δ₀ 逐位求值关系：链 c 在某步 k ∈ ω 决定 σ(n) = m。 -/
set_predicate Nice_eval_d / nice_eval_m (C Q z ω σ c n m) in M :=
  ⟪∃ k ∈ ω, ∃ p ∈ C, ∃ r ∈ C,
    rd_entry0_sat_l(k, p, c) ∧ Below0_d(C, Q, z, p, r) ∧ Nice_mem0_d(σ, n, m, r)⟫

theoremₛ nice_eval_delta_l {d} (C Q z ω σ c n m : Term d) :
    (nice_eval_m C Q z ω σ c n m).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (below0_delta_l ..) (nice_mem0_delta_l ..)))))

/-- 纯 Δ₀ 互补树节点谓词（由地面集合 W_root, V_avoid 参数化，正负两树共享同一公式核）。 -/
set_predicate Ub_node0_d / ub_node0_m (C Q z ω P_nice S_ch Γ Y W_root V_avoid u) in M :=
  ⟪∃ l ∈ ω, Fn0_d(l, Y, u) ∧
    ∀ k ∈ l, ∀ y_k ∈ Y, rd_entry0_sat_l(k, y_k, u) →
      ∀ s_k ∈ ω, ∀ γ_k ∈ Γ, ∀ σ_k ∈ P_nice, ∀ t_k ∈ S_ch,
        kpair0_sat_l(y_k, s_k, γ_k) → kpair0_sat_l(γ_k, σ_k, t_k) →
          ((∀ a ∈ k, ⊥) → γ_k ∈ W_root) ∧
          rd_entry0_sat_l(γ_k, k, V_avoid) ∧
          (∃ q ∈ C, ∃ r ∈ C, Last0_d(ω, C, t_k, q) ∧ Below0_d(C, Q, z, q, r) ∧ Nice_mem0_d(σ_k, k, s_k, r)) ∧
          (∀ j ∈ k, ∀ y_j ∈ Y, rd_entry0_sat_l(j, y_j, u) →
            ∀ s_j ∈ ω, ∀ γ_j ∈ Γ, ∀ σ_j ∈ P_nice, ∀ t_j ∈ S_ch,
              kpair0_sat_l(y_j, s_j, γ_j) → kpair0_sat_l(γ_j, σ_j, t_j) →
                Formula.satisfies_extensionalEq_iff_eq(σ_j, σ_k) ∧ t_j ⊆ t_k ∧ ¬ (t_k ⊆ t_j))⟫

theoremₛ ub_node0_delta_l {d} (C Q z ω P_nice S_ch Γ Y W_root V_avoid u : Term d) :
    (ub_node0_m C Q z ω P_nice S_ch Γ Y W_root V_avoid u).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..)
          (.conj (.imp (.forallMem _ .falsum) (.mem _ _))
            (.conj (rd_entry0_delta_l ..)
              (.conj (.existsMem _ (.existsMem _ (.conj (last0_delta_l ..)
                  (.conj (below0_delta_l ..) (nice_mem0_delta_l ..)))))
                (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
                  (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
                    (.imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..)
                      (.conj (.atom _ _ _) (.conj (.atom _ _ _) (.neg (.atom _ _ _))))))))))))))))))))))))))

/-- 任意地面根集 W_root 分离出的 Ub_node0_d 子集自动对前缀封闭（正负双树一次证毕）。 -/
theoremₛ ub_node0_tree_l (hKP : M.Models KP)
    {C Q z ω P_nice S_ch Γ Y F W_root V_avoid U_root : M.Domain}
    (spaceF : Fseq_space_d (kp_pair_l hKP) ω Y F)
    (hU : ∀ u, M.mem u U_root ↔ M.mem u F ∧
      Ub_node0_d C Q z ω P_nice S_ch Γ Y W_root V_avoid u) :
    Tree_d F U_root := by
  refine ⟨fun u hu => ((hU u).mp hu).1, fun u hu u' hu'F hsub => (hU u').mpr ⟨hu'F, ?_⟩⟩
  obtain ⟨_, l, _, hfn_u, hbody⟩ := (hU u).mp hu
  obtain ⟨l', hl'ω, hfn_u'⟩ := (spaceF u').mp hu'F
  refine ⟨l', hl'ω, fn0_of_function_l hKP hfn_u', fun k _ y_k hy_k hk_u' => ?_⟩
  have hk_u : Rd_entry_d k y_k u := hk_u'.elim fun p ⟨hp, hp_u'⟩ => ⟨p, hp, hsub p hp_u'⟩
  have hkl : M.mem k l := (hfn_u.bound_l hk_u).1
  intro s_k hs_k γ_k hγ_k σ_k hσ_k t_k ht_k hy_pair hγ_pair
  obtain ⟨hroot, havoid, hdec, hprev⟩ :=
    hbody k hkl y_k hy_k hk_u s_k hs_k γ_k hγ_k σ_k hσ_k t_k ht_k hy_pair hγ_pair
  refine ⟨hroot, havoid, hdec, fun j hjk y_j hy_j hj_u' => ?_⟩
  exact hprev j hjk y_j hy_j (hj_u'.elim fun p ⟨hp, hp_u'⟩ => ⟨p, hp, hsub p hp_u'⟩)

/-! ### 2. 单调链传递性、有限茎操作与非标准 ω 严格增长茎并引理 -/

private set_predicate Below0_rev_d / below0_rev_m (C Q z p q) in M :=
  ⟪Below0_d(C, Q, z, q, p)⟫

/-- 沿 ω-单调链传播 Below0_d（基于 RelationChain.lean `ZF.rel_chain_l`，兼容非标准 ω）。 -/
theoremₛ ch_chain_le_l (hZF : M.Models ZF) {C Q z ω c : M.Domain}
    (O : Cond_order_d M C Q z) (hw : M.IsOmega ω) (hfn : Fn0_d ω C c)
    (hnz : ∀ i, M.mem i ω → ∀ p, M.mem p C → Rd_entry_d i p c → p ≠ z)
    (hstep : ∀ i, M.mem i ω → ∀ j, M.mem j ω → M.SuccessorOf j i →
      ∀ p, M.mem p C → ∀ q, M.mem q C → Rd_entry_d i p c → Rd_entry_d j q c → Below0_d C Q z q p) :
    ∀ i j, M.mem i ω → M.mem j ω → (i = j ∨ M.mem i j) →
      ∀ p q, Rd_entry_d i p c → Rd_entry_d j q c → Below0_d C Q z q p := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hc_fn := fn0_function_l hKP hfn
  let ρ : Env M 3 := ⟨fun k => [C, Q, z].get k, fun _ => C⟩
  let φ : BinarySchema 3 := {
    code := closedₛ below0_rev_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have hφ p q : φ.denote ρ p q ↔ Below0_d C Q z q p :=
    readₛ below0_rev_sat_l hZF.1 ((ρ.push p).push q) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  have hchain := ZF.rel_chain_l I hZF φ ρ hw hc_fn
    (fun x y w _ _ _ hxy hyw => (hφ x w).mpr (below0_trans_l O ((hφ y w).mp hyw) ((hφ x y).mp hxy)))
    (fun i j x y hsucc hix hjy => (hφ x y).mpr (hstep i (hc_fn.input_mem_of_pairMember hix)
      j (hc_fn.input_mem_of_pairMember hjy) hsucc x (hc_fn.output_mem_of_pairMember hix)
      y (hc_fn.output_mem_of_pairMember hjy) hix hjy))
  intro i j hi hj hij p q hip hjq
  rcases hij with rfl | hlt
  · have epq : p = q := hc_fn.1.2 i p q hip hjq
    subst epq
    have hpC : M.mem p C := hc_fn.output_mem_of_pairMember hip
    exact below0_refl_l hpC (hnz i hi p hpC hip)
  · exact (hφ p q).mp (hchain i j p q hlt hip hjq)

private set_predicate Pad_entry_d / pad_entry_m (l t q j p) in M :=
  ⟪(j ∈ l ∧ rd_entry0_sat_l(j, p, t)) ∨ (j ∉ l ∧ Formula.satisfies_extensionalEq_iff_eq(p, q))⟫

/-- 有限单调茎的末项 q 加强茎中一切较早项 t(i)（通过末项常值延拓直接复用 `ch_chain_le_l`）。 -/
theoremₛ ch_stem_last_le_l (hZF : M.Models ZF) {C Q z ω t q : M.Domain}
    (O : Cond_order_d M C Q z) (hw : M.IsOmega ω)
    (ht : Ch_stem_d C Q z ω t) (hlast : Last0_d ω C t q) :
    ∀ i p, Rd_entry_d i p t → Below0_d C Q z q p := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain ⟨l₁, hl₁ω, m₁, hm₁ω, hlm₁, hfn₁, hnz, hst⟩ := ht
  obtain ⟨hqC, l, hlω, m, hmω, hlm, hfn, hmq⟩ := hlast
  have el : l₁ = l := hfn₁.domain_eq_l hZF.1 hfn
  subst el
  have hml : M.mem m l := hlm.predecessor_mem
  have hqz : q ≠ z := hnz m hml q hqC hmq
  let ρ : Env M 3 := ⟨fun k => [l, t, q].get k, fun _ => l⟩
  let φ : BinarySchema 3 := {
    code := closedₛ pad_entry_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat j p : φ.denote ρ j p ↔ (M.mem j l ∧ Rd_entry_d j p t) ∨ (¬ M.mem j l ∧ p = q) :=
    readₛ pad_entry_sat_l hZF.1 ((ρ.push j).push p) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  obtainₛ (point) c, hc_fn, gc := ⟪j ∈ ω ↦ p ∈ C | sat(j, p)⟫ using I
  case value =>
    intro j _
    by_cases hjl : M.mem j l
    · obtain ⟨p, hpC, hjp⟩ := hfn.2.1 j hjl
      refine ⟨p, hpC, Or.inl ⟨hjl, hjp⟩, ?_⟩
      rintro p' (⟨_, hjp'⟩ | ⟨hnjl, _⟩)
      · exact hfn.2.2 j hjl p' (hfn.bound_l hjp').2 p hpC hjp' hjp
      · exact (hnjl hjl).elim
    · refine ⟨q, hqC, Or.inr ⟨hjl, rfl⟩, ?_⟩
      rintro p' (⟨hjl', _⟩ | ⟨_, rfl⟩)
      · exact (hjl hjl').elim
      · rfl
  have hle := ch_chain_le_l hZF O hw (fn0_of_function_l hKP hc_fn)
    (fun j _ p hpC hjp => by
      rcases ((gc j p).mp hjp).2 with ⟨hjl, hjpt⟩ | ⟨_, rfl⟩
      · exact hnz j hjl p hpC hjpt
      · exact hqz)
    (fun j hjω j' hj'ω hsucc p hpC p' hp'C hjp hj'p' => by
      rcases ((gc j' p').mp hj'p').2 with ⟨hj'l, hj'pt⟩ | ⟨hnj'l, rfl⟩
      · have hjl : M.mem j l := ((hw.isOrdinal hKP).mem hlω).transitive j' hj'l j hsucc.predecessor_mem
        rcases ((gc j p).mp hjp).2 with ⟨_, hjpt⟩ | ⟨hnjl, _⟩
        · exact hst j hjl j' hj'l hsucc p hpC p' hp'C hjpt hj'pt
        · exact (hnjl hjl).elim
      · rcases ((gc j p).mp hjp).2 with ⟨hjl, hjpt⟩ | ⟨_, rfl⟩
        · rcases (hlm j).mp hjl with hjm | hsm
          · have hsub : M.MemberSubset j' m := fun u hu =>
              ((hsucc u).mp hu).elim (((hw.isOrdinal hKP).mem hmω).transitive j hjm u)
                fun hsm' => (hZF.1.eq_of_same_members u j hsm') ▸ hjm
            rcases (hw.isOrdinal hKP).compare_eq_l hZF.1 hj'ω hmω with rfl | hj'm | hmj'
            · exact (hnj'l hml).elim
            · exact (hnj'l (((hw.isOrdinal hKP).mem hlω).transitive m hml j' hj'm)).elim
            · exact (KP.mem_irrefl_d hKP m (hsub m hmj')).elim
          · have ejm : j = m := hZF.1.eq_of_same_members j m hsm
            subst ejm
            have epq : p = q := hfn.2.2 j hml p hpC q hqC hjpt hmq
            subst epq
            exact below0_refl_l hqC hqz
        · exact below0_refl_l hqC hqz)
  intro i p hipt
  have hil : M.mem i l := (hfn.bound_l hipt).1
  have hiω : M.mem i ω := hw.transitive hKP l hlω i hil
  have him : i = m ∨ M.mem i m := ((hlm i).mp hil).elim Or.inr (Or.inl ∘ hZF.1.eq_of_same_members i m)
  exact hle i m hiω hmω him p q
    ((gc i p).mpr ⟨hiω, Or.inl ⟨hil, hipt⟩⟩) ((gc m q).mpr ⟨hmω, Or.inl ⟨hml, hmq⟩⟩)

/-- 单元素条件 p ∈ C \ {z} 构成长度 1 的合法茎 ⟨p⟩ ∈ S_ch。 -/
theoremₛ ch_stem_singleton_l (hZF : M.Models ZF) {C Q z ω p : M.Domain}
    (hw : M.IsOmega ω) (hp : M.mem p C) (hpz : p ≠ z) :
    ∃ t, Ch_stem_d C Q z ω t ∧ Last0_d ω C t p ∧
      ∀ c, Fn0_d ω C c → (M.MemberSubset t c ↔ ∀ z₀, (∀ u, ¬ M.mem u z₀) → Rd_entry_d z₀ p c) := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
  obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
  obtainₛ (point) t, ht_fn, gt := ⟪i ∈ z₁ ↦ q ∈ C | Formula.satisfies_extensionalEq_iff_eq(q, p)⟫ using I
  case value => exact fun _ _ => ⟨p, hp, rfl, fun _ h => h⟩
  have hfn0 : Fn0_d z₁ C t := fn0_of_function_l hKP ht_fn
  have hz₀_in : M.mem z₀ z₁ := hz₁.predecessor_mem
  have hz₀p : Rd_entry_d z₀ p t := (gt z₀ p).mpr ⟨hz₀_in, rfl⟩
  have hstem : Ch_stem_d C Q z ω t := by
    refine ⟨z₁, hz₁ω, z₀, hz₀ω, hz₁, hfn0, fun i _ q _ hiq => ?_, fun i _ j hjl hji => ?_⟩
    · exact ((gt i q).mp hiq).2 ▸ hpz
    · rcases (hz₁ j).mp hjl with hj₀ | hsm
      · exact (hz₀ j hj₀).elim
      · exact (hz₀ i ((hZF.1.eq_of_same_members j z₀ hsm) ▸ hji.predecessor_mem)).elim
  refine ⟨t, hstem, ⟨hp, z₁, hz₁ω, z₀, hz₀ω, hz₁, hfn0, hz₀p⟩, fun c _ => ⟨?_, ?_⟩⟩
  · intro hsub z₀' hz₀'
    have ez : z₀' = z₀ := hZF.1.eq_of_same_members z₀' z₀ fun u => iff_of_false (hz₀' u) (hz₀ u)
    subst ez
    exact hz₀p.elim fun v ⟨hv, hvt⟩ => ⟨v, hv, hsub v hvt⟩
  · intro hcz₀ v hvt
    obtain ⟨i, x, hvix⟩ := ht_fn.1.1 v hvt
    obtain ⟨hi₁, rfl⟩ := (gt i x).mp ⟨v, hvix, hvt⟩
    have ei : i = z₀ := ((hz₁ i).mp hi₁).elim (fun h => (hz₀ i h).elim) (hZF.1.eq_of_same_members i z₀)
    subst ei
    obtain ⟨w, hw, hwc⟩ := hcz₀ i hz₀
    exact kpair_unique_l M hZF.1 hw hvix ▸ hwc

/-- 在非空单调茎 t 末尾追加 r ≤₀ last(t)，得到严格真延长茎 t' ∈ S_ch 且 last(t') = r。 -/
theoremₛ ch_stem_append_l (hZF : M.Models ZF) {C Q z ω t q r : M.Domain}
    (hw : M.IsOmega ω) (ht : Ch_stem_d C Q z ω t) (hlast : Last0_d ω C t q)
    (hr : Below0_d C Q z r q) :
    ∃ t', Ch_stem_d C Q z ω t' ∧ Last0_d ω C t' r ∧
      M.MemberSubset t t' ∧ ¬ M.MemberSubset t' t := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain ⟨l₁, _, _, _, _, hfn₁, hnz, hst⟩ := ht
  obtain ⟨hqC, l, hlω, m, hmω, hlm, hfn, hmq⟩ := hlast
  have el : l₁ = l := hfn₁.domain_eq_l hZF.1 hfn
  subst el
  have ht_fn := fn0_function_l hKP hfn
  obtain ⟨l', t', hl'ω, ht'_fn, hend⟩ := ZF.fseq_end_exists_l I hZF hw hlω ht_fn hr.1
  have hfn' : Fn0_d l' C t' := fn0_of_function_l hKP ht'_fn
  have hll' : M.SuccessorOf l' l := by
    obtain ⟨n', m', hd⟩ := hend
    have em : m' = l := hd.prefix_sequence.2.2.2.eq hZF.1 ht_fn.2.1
    have en : n' = l' := hd.source.2.2.2.eq hZF.1 ht'_fn.2.1
    subst em en
    exact hd.length_successor
  have hentries := hend.entries_l I hZF.1 ht_fn.2.1
  have hsub : M.MemberSubset t t' := hend.subset_l I
  have hnsub : ¬ M.MemberSubset t' t := by
    intro hback
    obtain ⟨w, hw, hwt'⟩ := (hentries l r).mpr (Or.inr ⟨rfl, rfl⟩)
    exact KP.mem_irrefl_d hKP l ((hfn.bound_l ⟨w, hw, hback w hwt'⟩).1)
  have hstem' : Ch_stem_d C Q z ω t' := by
    refine ⟨l', hl'ω, l, hlω, hll', hfn', fun i _ p hpC hip => ?_,
      fun i hil' j hjl' hji p hpC p' hp'C hip hjp' => ?_⟩
    · rcases (hentries i p).mp hip with hipt | ⟨rfl, rfl⟩
      · exact hnz i (hfn.bound_l hipt).1 p hpC hipt
      · exact hr.2.2.1
    · rcases (hentries j p').mp hjp' with hjpt | ⟨rfl, rfl⟩
      · have hjl : M.mem j l := (hfn.bound_l hjpt).1
        have hil : M.mem i l := ((hw.isOrdinal hKP).mem hlω).transitive j hjl i hji.predecessor_mem
        rcases (hentries i p).mp hip with hipt | ⟨rfl, _⟩
        · exact hst i hil j hjl hji p hpC p' hp'C hipt hjpt
        · exact (KP.mem_irrefl_d hKP i hil).elim
      · have eim : i = m := by
          rcases (hlm i).mp hji.predecessor_mem with him | hsm
          · have hsub_m : M.MemberSubset j m := fun u hu =>
              ((hji u).mp hu).elim (((hw.isOrdinal hKP).mem hmω).transitive i him u)
                fun hsm' => (hZF.1.eq_of_same_members u i hsm') ▸ him
            exact (KP.mem_irrefl_d hKP m (hsub_m m hlm.predecessor_mem)).elim
          · exact hZF.1.eq_of_same_members i m hsm
        subst eim
        rcases (hentries i p).mp hip with hipt | ⟨heq, _⟩
        · have epq : p = q := hfn.2.2 i hlm.predecessor_mem p hpC q hqC hipt hmq
          exact epq ▸ hr
        · exact (KP.mem_irrefl_d hKP i (heq ▸ hlm.predecessor_mem)).elim
  exact ⟨t', hstem', ⟨hr.1, l', hl'ω, l, hlω, hll', hfn', (hentries l r).mpr (Or.inr ⟨rfl, rfl⟩)⟩,
    hsub, hnsub⟩

/-- 两个序数长度函数图的严格真包含等价于定义域严格递增 `l₁ ∈ l₂`。 -/
theoremₛ strict_stem_len_lt_l (hKP : M.Models KP) {ω C l₁ l₂ t₁ t₂ : M.Domain}
    (hw : M.IsOmega ω) (hl₁ : M.mem l₁ ω) (hl₂ : M.mem l₂ ω)
    (hf₁ : Fn0_d l₁ C t₁) (hf₂ : Fn0_d l₂ C t₂)
    (hsub : M.MemberSubset t₁ t₂) (hnsub : ¬ M.MemberSubset t₂ t₁) :
    M.mem l₁ l₂ := by
  rcases (hw.isOrdinal hKP).compare_eq_l hKP.1 hl₁ hl₂ with rfl | hlt | hgt
  · exfalso
    apply hnsub
    intro v hv₂
    obtain ⟨i, hi, q₂, hq₂C, hviq₂⟩ := hf₂.1 v hv₂
    obtain ⟨q₁, hq₁C, hiq₁⟩ := hf₁.2.1 i hi
    have hiq₁_2 : Rd_entry_d i q₁ t₂ := hiq₁.elim fun w ⟨hw, hwt₁⟩ => ⟨w, hw, hsub w hwt₁⟩
    have eqq : q₁ = q₂ := hf₂.2.2 i hi q₁ hq₁C q₂ hq₂C hiq₁_2 ⟨v, hviq₂, hv₂⟩
    subst eqq
    obtain ⟨w, hw, hwt₁⟩ := hiq₁
    exact kpair_unique_l M hKP.1 hw hviq₂ ▸ hwt₁
  · exact hlt
  · obtain ⟨q₁, _, hl₂q₁⟩ := hf₁.2.1 l₂ hgt
    have hl₂q₁_2 : Rd_entry_d l₂ q₁ t₂ := hl₂q₁.elim fun w ⟨hw, hwt₁⟩ => ⟨w, hw, hsub w hwt₁⟩
    exact (KP.mem_irrefl_d hKP l₂ (hf₂.bound_l hl₂q₁_2).1).elim

/-- 非标准 ω 严格增长茎并引理：沿 ω 严格真延长的茎序列取并直接落在决定链纤维 Ch_point_d 中。 -/
theoremₛ strict_chain_union_l (hZF : M.Models ZF) {C Q z ω S_ch σ H : M.Domain}
    (hw : M.IsOmega ω)
    (hSch : ∀ t, M.mem t S_ch → Ch_stem_d C Q z ω t)
    (hH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) H ω S_ch)
    (hinc : ∀ i j t₁ t₂, M.SuccessorOf j i →
      M.PairMember (kp_pair_l (ZF.modelsKP hZF)) i t₁ H →
      M.PairMember (kp_pair_l (ZF.modelsKP hZF)) j t₂ H →
      M.MemberSubset t₁ t₂ ∧ ¬ M.MemberSubset t₂ t₁)
    (hdec : ∀ k, M.mem k ω → ∀ t_k, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) k t_k H →
      ∃ m, M.mem m ω ∧ ∃ q, M.mem q C ∧ ∃ r, M.mem r C ∧
        Last0_d ω C t_k q ∧ Below0_d C Q z q r ∧ Nice_mem0_d σ k m r) :
    ∃ c, Ch_point_d C Q z ω σ c ∧
      (∀ k, M.mem k ω → ∀ t_k, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) k t_k H →
        M.MemberSubset t_k c) ∧
      (∀ k, M.mem k ω → ∀ t_k m q r,
        M.PairMember (kp_pair_l (ZF.modelsKP hZF)) k t_k H →
        M.mem m ω → M.mem q C → M.mem r C →
        Last0_d ω C t_k q → Below0_d C Q z q r → Nice_mem0_d σ k m r →
        Nice_eval_d C Q z ω σ c k m) := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have inc_all := ZF.cc_increasing_of_successor_l I hZF hw hH
    fun i j t₁ t₂ hij ht₁ ht₂ => (hinc i j t₁ t₂ hij ht₁ ht₂).1
  have hlen_cof : ∀ k, M.mem k ω → ∀ t_k l_k,
      M.PairMember I k t_k H → M.mem l_k ω → Fn0_d l_k C t_k → M.mem k l_k := by
    apply hw.induction (fun k => ∀ t_k l_k, M.PairMember I k t_k H → M.mem l_k ω → Fn0_d l_k C t_k → M.mem k l_k)
    · letₛ D := ⟪k ∈ ω | ∀ t_k l_k, ⟨k, t_k⟩[_] ∈ H → l_k ∈ ω → Fn0_d(l_k, C, t_k) → k ∈ l_k⟫ using I
      exact ⟨D, hD⟩
    · intro e he t_e l_e hte hleω hfn_e
      obtain ⟨l₀, _, m₀, _, hlm₀, hfn₀, _⟩ := hSch t_e (hH.output_mem_of_pairMember hte)
      have el : l_e = l₀ := hfn_e.domain_eq_l hZF.1 hfn₀
      subst el
      exact Structure.IsOrdinal.empty_mem_of_nonempty hKP ((hw.isOrdinal hKP).mem hleω)
        ⟨m₀, hlm₀.predecessor_mem⟩ he
    · intro k hkω ih k' hsucc t' l' ht' hl'ω hfn'
      obtain ⟨t_k, ht_kS, htk⟩ := hH.2.2 k hkω
      obtain ⟨l_k, hlkω, _, _, _, hfn_k, _⟩ := hSch t_k ht_kS
      have hklk : M.mem k l_k := ih t_k l_k htk hlkω hfn_k
      have ⟨hsub, hnsub⟩ := hinc k k' t_k t' hsucc htk ht'
      have hlk_lt : M.mem l_k l' := strict_stem_len_lt_l hKP hw hlkω hl'ω hfn_k hfn' hsub hnsub
      have hk'_sub_lk : M.MemberSubset k' l_k := fun u hu =>
        ((hsucc u).mp hu).elim (((hw.isOrdinal hKP).mem hlkω).transitive k hklk u)
          fun hsm => (hZF.1.eq_of_same_members u k hsm) ▸ hklk
      have hk'ω : M.mem k' ω := by
        obtain ⟨s, hs, hsω⟩ := hw.1.2 k hkω
        exact Structure.SuccessorOf.eq hZF.1 hs hsucc ▸ hsω
      rcases (hw.isOrdinal hKP).compare_eq_l hZF.1 hk'ω hlkω with rfl | hk'lk | hlkk'
      · exact hlk_lt
      · exact ((hw.isOrdinal hKP).mem hl'ω).transitive l_k hlk_lt k' hk'lk
      · exact (KP.mem_irrefl_d hKP l_k (hk'_sub_lk l_k hlkk')).elim
  letₛ R_H := ⟪ranₛ(H)⟫ using I
  letₛ c := ⟪⋃R_H⟫
  have hsub_c {k t_k} (htk : M.PairMember I k t_k H) : M.MemberSubset t_k c :=
    fun v hv => (hc v).mpr ⟨t_k, (hR_H t_k).mpr ⟨k, htk⟩, hv⟩
  have hpair i p : Rd_entry_d i p c ↔ ∃ k t_k, M.PairMember I k t_k H ∧ Rd_entry_d i p t_k :=
    ⟨fun ⟨v, hvip, hvc⟩ => by
      obtain ⟨t_k, htkR, hvt⟩ := (hc v).mp hvc
      obtain ⟨k, htk⟩ := (hR_H t_k).mp htkR
      exact ⟨k, t_k, htk, v, hvip, hvt⟩,
     fun ⟨k, t_k, htk, v, hvip, hvt⟩ => ⟨v, hvip, hsub_c htk v hvt⟩⟩
  have hfn_c : Fn0_d ω C c := by
    refine ⟨fun v hvc => ?_, fun n hnω => ?_, fun n _ p₁ _ p₂ _ hp₁ hp₂ => ?_⟩
    · obtain ⟨t_k, htkR, hvt⟩ := (hc v).mp hvc
      obtain ⟨k, htk⟩ := (hR_H t_k).mp htkR
      obtain ⟨l_k, hlkω, _, _, _, hfn_k, _⟩ := hSch t_k (hH.output_mem_of_pairMember htk)
      obtain ⟨i, hil, p, hpC, hvip⟩ := hfn_k.1 v hvt
      exact ⟨i, hw.transitive hKP l_k hlkω i hil, p, hpC, hvip⟩
    · obtain ⟨t_n, htnS, htn⟩ := hH.2.2 n hnω
      obtain ⟨l_n, hlnω, _, _, _, hfn_n, _⟩ := hSch t_n htnS
      obtain ⟨p, hpC, hnp⟩ := hfn_n.2.1 n (hlen_cof n hnω t_n l_n htn hlnω hfn_n)
      exact ⟨p, hpC, (hpair n p).mpr ⟨n, t_n, htn, hnp⟩⟩
    · obtain ⟨k₁, t₁, ht₁, hp₁t⟩ := (hpair n p₁).mp hp₁
      obtain ⟨k₂, t₂, ht₂, hp₂t⟩ := (hpair n p₂).mp hp₂
      have hk₁ω : M.mem k₁ ω := hH.input_mem_of_pairMember ht₁
      have hk₂ω : M.mem k₂ ω := hH.input_mem_of_pairMember ht₂
      rcases (hw.isOrdinal hKP).compare_eq_l hZF.1 hk₁ω hk₂ω with rfl | h₁₂ | h₂₁
      · have et : t₁ = t₂ := hH.1.2 k₁ t₁ t₂ ht₁ ht₂
        subst et
        obtain ⟨_, _, _, _, _, hfn₁, _⟩ := hSch t₁ (hH.output_mem_of_pairMember ht₁)
        exact hfn₁.2.2 n (hfn₁.bound_l hp₁t).1 p₁ (hfn₁.bound_l hp₁t).2 p₂ (hfn₁.bound_l hp₂t).2 hp₁t hp₂t
      · obtain ⟨_, _, _, _, _, hfn₂, _⟩ := hSch t₂ (hH.output_mem_of_pairMember ht₂)
        have hp₁t₂ : Rd_entry_d n p₁ t₂ := hp₁t.elim fun v ⟨hv, hvt₁⟩ => ⟨v, hv, inc_all k₁ k₂ t₁ t₂ h₁₂ ht₁ ht₂ v hvt₁⟩
        exact hfn₂.2.2 n (hfn₂.bound_l hp₂t).1 p₁ (hfn₂.bound_l hp₁t₂).2 p₂ (hfn₂.bound_l hp₂t).2 hp₁t₂ hp₂t
      · obtain ⟨_, _, _, _, _, hfn₁, _⟩ := hSch t₁ (hH.output_mem_of_pairMember ht₁)
        have hp₂t₁ : Rd_entry_d n p₂ t₁ := hp₂t.elim fun v ⟨hv, hvt₂⟩ => ⟨v, hv, inc_all k₂ k₁ t₂ t₁ h₂₁ ht₂ ht₁ v hvt₂⟩
        exact hfn₁.2.2 n (hfn₁.bound_l hp₁t).1 p₁ (hfn₁.bound_l hp₁t).2 p₂ (hfn₁.bound_l hp₂t₁).2 hp₁t hp₂t₁
  have heval : ∀ k, M.mem k ω → ∀ t_k m q r, M.PairMember I k t_k H →
      M.mem m ω → M.mem q C → M.mem r C →
      Last0_d ω C t_k q → Below0_d C Q z q r → Nice_mem0_d σ k m r →
      Nice_eval_d C Q z ω σ c k m := by
    intro k _ t_k m q r htk _ hqC hrC hlast hqr hmem
    obtain ⟨_, _, _, idx, hidxω, _, _, hidxq⟩ := hlast
    exact ⟨idx, hidxω, q, hqC, r, hrC, (hpair idx q).mpr ⟨k, t_k, htk, hidxq⟩, hqr, hmem⟩
  refine ⟨c, ⟨hfn_c, ?_, ?_, ?_⟩, fun k _ t_k htk => hsub_c htk, heval⟩
  · intro i _ p hpC hipc
    obtain ⟨k, t_k, htk, hipt⟩ := (hpair i p).mp hipc
    obtain ⟨_, _, _, _, _, hfn_k, hnz_k, _⟩ := hSch t_k (hH.output_mem_of_pairMember htk)
    exact hnz_k i (hfn_k.bound_l hipt).1 p hpC hipt
  · intro i hiω j hjω hji p hpC q hqC hipc hjqc
    obtain ⟨t_j, htjS, htj⟩ := hH.2.2 j hjω
    obtain ⟨l_j, hljω, _, _, _, hfn_j, _, hst_j⟩ := hSch t_j htjS
    have hjl_j : M.mem j l_j := hlen_cof j hjω t_j l_j htj hljω hfn_j
    have hil_j : M.mem i l_j := ((hw.isOrdinal hKP).mem hljω).transitive j hjl_j i hji.predecessor_mem
    obtain ⟨p', hp'C, hip't⟩ := hfn_j.2.1 i hil_j
    obtain ⟨q', hq'C, hjq't⟩ := hfn_j.2.1 j hjl_j
    have ep : p' = p := hfn_c.2.2 i hiω p' hp'C p hpC ((hpair i p').mpr ⟨j, t_j, htj, hip't⟩) hipc
    have eq : q' = q := hfn_c.2.2 j hjω q' hq'C q hqC ((hpair j q').mpr ⟨j, t_j, htj, hjq't⟩) hjqc
    subst ep eq
    exact hst_j i hil_j j hjl_j hji p' hp'C q' hq'C hip't hjq't
  · intro n hnω
    obtain ⟨t_n, _, htn⟩ := hH.2.2 n hnω
    obtain ⟨m, hmω, q, hqC, r, hrC, hlast, hqr, hmem⟩ := hdec n hnω t_n htn
    obtain ⟨idx, hidxω, p₀, hp₀C, r₀, hr₀C, hidxp, hpr₀, hmem₀⟩ :=
      heval n hnω t_n m q r htn hmω hqC hrC hlast hqr hmem
    exact ⟨idx, hidxω, m, hmω, p₀, hp₀C, r₀, hr₀C, hidxp, hpr₀, hmem₀⟩

/-- 好实数名在决定链点上的逐位求值唯一。 -/
theoremₛ nice_eval_unique_l (hZF : M.Models ZF) {C Q z ω σ c n m₁ m₂ : M.Domain}
    (O : Cond_order_d M C Q z) (hw : M.IsOmega ω)
    (hσ : Nice_real0_d C Q z ω σ) (hc : Ch_point_d C Q z ω σ c)
    (hn : M.mem n ω) (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
    (he₁ : Nice_eval_d C Q z ω σ c n m₁) (he₂ : Nice_eval_d C Q z ω σ c n m₂) :
    m₁ = m₂ := by
  let hKP := ZF.modelsKP hZF
  obtain ⟨k₁, hk₁ω, p₁, hp₁C, r₁, hr₁C, hk₁p₁, hp₁r₁, hmem₁⟩ := he₁
  obtain ⟨k₂, hk₂ω, p₂, hp₂C, r₂, hr₂C, hk₂p₂, hp₂r₂, hmem₂⟩ := he₂
  have hle := ch_chain_le_l hZF O hw hc.1 hc.2.1 hc.2.2.1
  rcases (hw.isOrdinal hKP).compare_eq_l hZF.1 hk₁ω hk₂ω with heq | h₁₂ | h₂₁
  · have h₂₁' : Below0_d C Q z p₂ p₁ := hle k₁ k₂ hk₁ω hk₂ω (Or.inl heq) p₁ p₂ hk₁p₁ hk₂p₂
    exact hσ.2.1 n hn m₁ hm₁ m₂ hm₂ r₁ hr₁C r₂ hr₂C hmem₁ hmem₂
      ⟨p₂, hp₂C, below0_trans_l O h₂₁' hp₁r₁, hp₂r₂⟩
  · have h₂₁' : Below0_d C Q z p₂ p₁ := hle k₁ k₂ hk₁ω hk₂ω (Or.inr h₁₂) p₁ p₂ hk₁p₁ hk₂p₂
    exact hσ.2.1 n hn m₁ hm₁ m₂ hm₂ r₁ hr₁C r₂ hr₂C hmem₁ hmem₂
      ⟨p₂, hp₂C, below0_trans_l O h₂₁' hp₁r₁, hp₂r₂⟩
  · have h₁₂' : Below0_d C Q z p₁ p₂ := hle k₂ k₁ hk₂ω hk₁ω (Or.inr h₂₁) p₂ p₁ hk₂p₂ hk₁p₁
    exact hσ.2.1 n hn m₁ hm₁ m₂ hm₂ r₁ hr₁C r₂ hr₂C hmem₁ hmem₂
      ⟨p₁, hp₁C, hp₁r₁, below0_trans_l O h₁₂' hp₂r₂⟩

/-! ### 3. 不交并决定链总拓扑空间 `(X_ch, τ_ch)`、总连续求值 `f_ev` 与纤维柱集非空性 -/

/-- 不交并决定链空间的纤维柱集开集谓词。 -/
set_predicate Open_ch_d / open_ch_m (S_ch X_ch U) in M :=
  ⟪U ⊆ X_ch ∧ ∀ x ∈ U, ∃ σ, ∃ t ∈ S_ch, ∃ c,
    kpair_sat_l(x, σ, c) ∧ t ⊆ c ∧
    ∀ x' ∈ X_ch, ∀ c', kpair_sat_l(x', σ, c') → t ⊆ c' → x' ∈ U⟫

/-- 构造总空间 `(X_ch, τ_ch)` 并纯 `ZF` 证明 `Top_d X_ch τ_ch`。 -/
theoremₛ ch_topology_l (hZF : M.Models ZF) {C Q z ω P_nice S_ch X_ch : M.Domain}
    (hw : M.IsOmega ω)
    (hSch : ∀ t, M.mem t S_ch ↔ Ch_stem_d C Q z ω t)
    (hX : ∀ x, M.mem x X_ch ↔ ∃ σ, M.mem σ P_nice ∧ ∃ c, KPair_d M x σ c ∧ Ch_point_d C Q z ω σ c) :
    ∃ τ_ch, Top_d X_ch τ_ch ∧ ∀ U, M.mem U τ_ch ↔ Open_ch_d S_ch X_ch U := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  letₛ P_X := ⟪𝒫(X_ch)⟫
  letₛ τ_ch := ⟪U ∈ P_X | Open_ch_d(S_ch, X_ch, U)⟫
  have ht U : M.mem U τ_ch ↔ Open_ch_d S_ch X_ch U :=
    (hτ_ch U).trans ⟨And.right, fun h => ⟨(hP_X U).mpr h.1, h⟩⟩
  refine ⟨τ_ch, ⟨fun U hU => ((ht U).mp hU).1, ?_, ?_, ?_, ?_⟩, ht⟩
  · -- X_ch ∈ τ_ch：取长度 1 的首项前缀 c ↾ 1 ∈ S_ch
    refine (ht X_ch).mpr ⟨fun _ h => h, fun x hx => ?_⟩
    obtain ⟨σ, _, c, hxσc, hc⟩ := (hX x).mp hx
    obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
    obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
    have hc_fn := fn0_function_l hKP hc.1
    obtain ⟨t, ht_fn, htr, _⟩ := ds_prefix_l I hZF hw hc_fn hz₁ω
    have hfn_t : Fn0_d z₁ C t := fn0_of_function_l hKP ht_fn
    have hsub_tc : M.MemberSubset t c := (ds_restrict_iff_l I ht_fn hc_fn.1).mp htr
    have ht_stem : Ch_stem_d C Q z ω t := by
      refine ⟨z₁, hz₁ω, z₀, hz₀ω, hz₁, hfn_t,
        fun i hil p hpC hipt => hc.2.1 i (hw.transitive hKP z₁ hz₁ω i hil) p hpC
          (hipt.elim fun v ⟨hv, hvt⟩ => ⟨v, hv, hsub_tc v hvt⟩),
        fun i _ j hjl hji => ?_⟩
      rcases (hz₁ j).mp hjl with hj₀ | hsm
      · exact (hz₀ j hj₀).elim
      · exact (hz₀ i (hZF.1.eq_of_same_members j z₀ hsm ▸ hji.predecessor_mem)).elim
    exact ⟨σ, t, (hSch t).mpr ht_stem, c, hxσc, hsub_tc, fun _ hx' _ _ _ => hx'⟩
  · -- ∅ ∈ τ_ch
    letₛ e := ⟪∅[M]⟫
    exact ⟨e, he, (ht e).mpr ⟨fun x hx => (he x hx).elim, fun x hx => (he x hx).elim⟩⟩
  · -- 二元交 U ∩ V ∈ τ_ch（由 `ds_prefix_compare_l` 直接比较同纤维前缀）
    intro U V hU hV
    letₛ W := ⟪x ∈ U | x ∈ V⟫
    refine ⟨W, hW, (ht W).mpr ⟨fun x hx => ((ht U).mp hU).1 x ((hW x).mp hx).1, fun x hxW => ?_⟩⟩
    obtain ⟨hxU, hxV⟩ := (hW x).mp hxW
    obtain ⟨σ₁, t₁, ht₁S, c₁, hx₁, ht₁c, hU₁⟩ := ((ht U).mp hU).2 x hxU
    obtain ⟨σ₂, t₂, ht₂S, c₂, hx₂, ht₂c, hV₂⟩ := ((ht V).mp hV).2 x hxV
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hx₁ hx₂
    obtain ⟨_, _, c', hx', hc⟩ := (hX x).mp (((ht U).mp hU).1 x hxU)
    obtain ⟨_, rfl⟩ := kpair_injective_l M hx₁ hx'
    obtain ⟨l₁, hl₁ω, _, _, _, hfn₁, _⟩ := (hSch t₁).mp ht₁S
    obtain ⟨l₂, hl₂ω, _, _, _, hfn₂, _⟩ := (hSch t₂).mp ht₂S
    rcases ds_prefix_compare_l I hZF.1 (hw.isOrdinal hKP) hl₁ω hl₂ω
        (fn0_function_l hKP hfn₁) (fn0_function_l hKP hfn₂) (fn0_function_l hKP hc.1).1 ht₁c ht₂c with h₁₂ | h₂₁
    · exact ⟨σ₁, t₂, ht₂S, c₁, hx₁, ht₂c, fun x' hx' c'' hx'' ht₂c'' =>
        (hW x').mpr ⟨hU₁ x' hx' c'' hx'' (fun v hv => ht₂c'' v (h₁₂ v hv)), hV₂ x' hx' c'' hx'' ht₂c''⟩⟩
    · exact ⟨σ₁, t₁, ht₁S, c₁, hx₁, ht₁c, fun x' hx' c'' hx'' ht₁c'' =>
        (hW x').mpr ⟨hU₁ x' hx' c'' hx'' ht₁c'', hV₂ x' hx' c'' hx'' (fun v hv => ht₁c'' v (h₂₁ v hv))⟩⟩
  · -- 任意并 ⋃ A_fam ∈ τ_ch
    intro A_fam hA_sub
    letₛ U := ⟪⋃A_fam⟫
    refine ⟨U, hU, (ht U).mpr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨V, hVA, hxV⟩ := (hU x).mp hx
      exact ((ht V).mp (hA_sub V hVA)).1 x hxV
    · obtain ⟨V, hVA, hxV⟩ := (hU x).mp hx
      obtain ⟨σ, t, htS, c, hxσc, htc, hV_sub⟩ := ((ht V).mp (hA_sub V hVA)).2 x hxV
      exact ⟨σ, t, htS, c, hxσc, htc, fun x' hx' c' hx'σc' htc' =>
        (hU x').mpr ⟨V, hVA, hV_sub x' hx' c' hx'σc' htc'⟩⟩

private set_predicate Ch_eval_rel_d / ch_eval_rel_m (C Q z ω x y) in M :=
  ⟪∃ σ c, kpair_sat_l(x, σ, c) ∧ Fn0_d(ω, ω, y) ∧
    ∀ n ∈ ω, ∀ m ∈ ω, rd_entry0_sat_l(n, m, y) → Nice_eval_d(C, Q, z, ω, σ, c, n, m)⟫

/-- 构造总求值函数 `f_ev : X_ch → B` 并纯 `ZF` 证明 `Topology.Tp_cont_d`（零布尔代数，兼容非标准 ω）。 -/
theoremₛ ch_eval_cont_l (hZF : M.Models ZF)
    {C Q z ω B τB S_B P_nice S_ch X_ch τ_ch : M.Domain}
    (O : Cond_order_d M C Q z)
    (baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B)
    (fseqB : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω ω S_B)
    (topB : ∀ U, M.mem U τB ↔ Open_d S_B B U)
    (hP_nice : ∀ σ, M.mem σ P_nice → Nice_real0_d C Q z ω σ)
    (hSch : ∀ t, M.mem t S_ch ↔ Ch_stem_d C Q z ω t)
    (hX : ∀ x, M.mem x X_ch ↔ ∃ σ, M.mem σ P_nice ∧ ∃ c, KPair_d M x σ c ∧ Ch_point_d C Q z ω σ c)
    (hτ_ch : ∀ U, M.mem U τ_ch ↔ Open_ch_d S_ch X_ch U) :
    ∃ f_ev, Topology.Tp_cont_d (kp_pair_l (ZF.modelsKP hZF)) X_ch B τ_ch τB f_ev ∧
      ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) x y f_ev →
        ∀ σ c, KPair_d M x σ c → ∀ n m, M.mem n ω → M.mem m ω →
          (M.PairMember (kp_pair_l (ZF.modelsKP hZF)) n m y ↔ Nice_eval_d C Q z ω σ c n m) := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hw := baire.1
  let ρ : Env M 4 := ⟨fun k => [C, Q, z, ω].get k, fun _ => C⟩
  let φ : BinarySchema 4 := {
    code := closedₛ ch_eval_rel_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat x y : φ.denote ρ x y ↔ Ch_eval_rel_d C Q z ω x y :=
    readₛ ch_eval_rel_sat_l hZF.1 ((ρ.push x).push y) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  obtainₛ (point) f_ev, hf_ev, gf_ev := ⟪x ∈ X_ch ↦ y ∈ B | sat(x, y)⟫ using I
  case value =>
    intro x hx
    obtain ⟨σ, hσP, c, hxσc, hc⟩ := (hX x).mp hx
    have hσ := hP_nice σ hσP
    let ρ_y : Env M 6 := ⟨fun k => [C, Q, z, ω, σ, c].get k, fun _ => C⟩
    let φ_y : BinarySchema 6 := {
      code := closedₛ nice_eval_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
    have sat_y n m : φ_y.denote ρ_y n m ↔ Nice_eval_d C Q z ω σ c n m :=
      readₛ nice_eval_sat_l hZF.1 ((ρ_y.push n).push m)
        (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    obtainₛ (point) y, hy_fn, gy := ⟪n ∈ ω ↦ m ∈ ω | sat_y(n, m)⟫ using I
    case value =>
      intro n hn
      obtain ⟨k, hkω, m, hmω, p, hpC, r, hrC, hkp, hpr, hmem⟩ := hc.2.2.2 n hn
      exact ⟨m, hmω, ⟨k, hkω, p, hpC, r, hrC, hkp, hpr, hmem⟩,
        fun m' he' => nice_eval_unique_l hZF O hw hσ hc hn (by
          obtain ⟨_, _, _, hmem'⟩ := he'
          obtain ⟨w, hwσ, _, _, u, _, hunm', _⟩ := hmem'.2.2
          obtain ⟨_, _, _, n', _, m'', hm''ω, _, _, hunm'', _⟩ := hσ.1 w hwσ
          exact (kpair_injective_l M hunm' hunm'').2 ▸ hm''ω) hmω he' ⟨k, hkω, p, hpC, r, hrC, hkp, hpr, hmem⟩⟩
    refine ⟨y, (baire.2 y).mpr hy_fn, ⟨σ, c, hxσc, fn0_of_function_l hKP hy_fn,
      fun n _ m _ hnmy => ((gy n m).mp hnmy).2⟩, ?_⟩
    rintro y' ⟨σ', c', hxσc', hfn_y', hev'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hxσc hxσc'
    have hy'_fn := fn0_function_l hKP hfn_y'
    apply hy'_fn.1.1.eq_of_pairMember_iff hZF.1 hy_fn.1.1
    intro n m
    constructor
    · intro hnmy'
      have hn : M.mem n ω := hy'_fn.input_mem_of_pairMember hnmy'
      have hm : M.mem m ω := hy'_fn.output_mem_of_pairMember hnmy'
      exact (gy n m).mpr ⟨hn, hev' n hn m hm hnmy'⟩
    · intro hnmy
      have hn : M.mem n ω := hy_fn.input_mem_of_pairMember hnmy
      have hm : M.mem m ω := hy_fn.output_mem_of_pairMember hnmy
      obtain ⟨m', hm', hnmy'⟩ := hy'_fn.2.2 n hn
      have em : m' = m := nice_eval_unique_l hZF O hw hσ hc hn hm' hm
        (hev' n hn m' hm' hnmy') ((gy n m).mp hnmy).2
      exact em ▸ hnmy'
  have heval_iff {x y σ c n m} (hxy : M.PairMember I x y f_ev) (hxσc : KPair_d M x σ c)
      (hn : M.mem n ω) (hm : M.mem m ω) :
      M.PairMember I n m y ↔ Nice_eval_d C Q z ω σ c n m := by
    obtain ⟨hxX, σ', c', hxσc', hfn_y, hev⟩ := (gf_ev x y).mp hxy
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hxσc hxσc'
    obtain ⟨σ'', hσP, c'', hxσc'', hc⟩ := (hX x).mp hxX
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hxσc hxσc''
    refine ⟨hev n hn m hm, fun he => ?_⟩
    obtain ⟨m', hm', hnmy⟩ := hfn_y.2.1 n hn
    have em : m' = m := nice_eval_unique_l hZF O hw (hP_nice σ hσP) hc hn hm' hm
      (hev n hn m' hm' hnmy) he
    exact em ▸ hnmy
  refine ⟨f_ev, ⟨hf_ev, fun V hVτ => ?_⟩, fun x y hxy σ c hxσc n m hn hm => heval_iff hxy hxσc hn hm⟩
  have hVopen : Open_d S_B B V := (topB V).mp hVτ
  letₛ U := ⟪x ∈ X_ch | ∃ y ∈ V, ⟨x, y⟩[_] ∈ f_ev⟫ using I
  have hU_iff x : M.mem x U ↔ ∃ y, M.mem y V ∧ M.PairMember I x y f_ev :=
    (hU x).trans ⟨And.right, fun ⟨y, hyV, hxy⟩ => ⟨hf_ev.input_mem_of_pairMember hxy, y, hyV, hxy⟩⟩
  refine ⟨U, (hτ_ch U).mpr ⟨fun x hx => ((hU x).mp hx).1, fun x hxU => ?_⟩, hU_iff⟩
  obtain ⟨hxX, y, hyV, hxy⟩ := (hU x).mp hxU
  obtain ⟨σ, hσP, c, hxσc, hc⟩ := (hX x).mp hxX
  obtain ⟨u, huSB, huy, huV⟩ := hVopen.2 y hyV
  obtain ⟨l, hlω, hu_fn⟩ := (fseqB u).mp huSB
  -- 内部 ω-数学归纳取统一正上界 K = succ(m_K) ∈ ω 覆盖非标准有限前缀 u : l → ω 的全部决定步
  have hK_all : ∀ n, M.mem n ω → M.MemberSubset n l →
      ∃ K, M.mem K ω ∧ (∃ mK, M.mem mK ω ∧ M.SuccessorOf K mK) ∧
        ∀ i, M.mem i n → ∀ m, M.mem m ω → Rd_entry_d i m u →
          ∃ k, M.mem k K ∧ ∃ p, M.mem p C ∧ ∃ r, M.mem r C ∧
            Rd_entry_d k p c ∧ Below0_d C Q z p r ∧ Nice_mem0_d σ i m r := by
    apply hw.induction (fun n => M.MemberSubset n l →
      ∃ K, M.mem K ω ∧ (∃ mK, M.mem mK ω ∧ M.SuccessorOf K mK) ∧
        ∀ i, M.mem i n → ∀ m, M.mem m ω → Rd_entry_d i m u →
          ∃ k, M.mem k K ∧ ∃ p, M.mem p C ∧ ∃ r, M.mem r C ∧
            Rd_entry_d k p c ∧ Below0_d C Q z p r ∧ Nice_mem0_d σ i m r)
    · letₛ A_bd := ⟪n ∈ ω | n ⊆ l → ∃ K ∈ ω, (∃ mK ∈ ω, KP.succ0_sat_l(K, mK)) ∧
        ∀ i ∈ n, ∀ m ∈ ω, rd_entry0_sat_l(i, m, u) →
          ∃ k ∈ K, ∃ p ∈ C, ∃ r ∈ C,
            rd_entry0_sat_l(k, p, c) ∧ Below0_d(C, Q, z, p, r) ∧ Nice_mem0_d(σ, i, m, r)⟫
      exact ⟨A_bd, hA_bd⟩
    · intro e he _
      obtain ⟨z₀, _, hz₀ω⟩ := hw.1.1
      obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
      exact ⟨z₁, hz₁ω, ⟨z₀, hz₀ω, hz₁⟩, fun i hie => (he i hie).elim⟩
    · intro n hnω ih n' hsucc hsub'
      have hsub_n : M.MemberSubset n l := fun i hi => hsub' i ((hsucc i).mpr (Or.inl hi))
      obtain ⟨K₀, hK₀ω, hmK₀, hcov₀⟩ := ih hsub_n
      have hnl : M.mem n l := hsub' n hsucc.predecessor_mem
      obtain ⟨m_n, hm_nω, hnm_u⟩ := hu_fn.2.2 n hnl
      have hnm_y : M.PairMember I n m_n y := hnm_u.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, huy v hvu⟩
      obtain ⟨k_n, hk_nω, p_n, hp_nC, r_n, hr_nC, hkp_n, hpr_n, hmem_n⟩ :=
        (heval_iff hxy hxσc hnω hm_nω).mp hnm_y
      obtain ⟨K₁, hK₁s, hK₁ω⟩ := hw.1.2 k_n hk_nω
      rcases (hw.isOrdinal hKP).compare_eq_l hZF.1 hK₀ω hK₁ω with rfl | h₀₁ | h₁₀
      · refine ⟨K₀, hK₀ω, hmK₀, fun i hin' m hmω him_u => ?_⟩
        rcases (hsucc i).mp hin' with hin | hsm
        · exact hcov₀ i hin m hmω him_u
        · have ein : i = n := hZF.1.eq_of_same_members i n hsm
          subst ein
          have em : m = m_n := hu_fn.1.2 i m m_n him_u hnm_u
          subst em
          exact ⟨k_n, hK₁s.predecessor_mem, p_n, hp_nC, r_n, hr_nC, hkp_n, hpr_n, hmem_n⟩
      · refine ⟨K₁, hK₁ω, ⟨k_n, hk_nω, hK₁s⟩, fun i hin' m hmω him_u => ?_⟩
        rcases (hsucc i).mp hin' with hin | hsm
        · obtain ⟨k, hkK₀, rest⟩ := hcov₀ i hin m hmω him_u
          exact ⟨k, ((hw.isOrdinal hKP).mem hK₁ω).transitive K₀ h₀₁ k hkK₀, rest⟩
        · have ein : i = n := hZF.1.eq_of_same_members i n hsm
          subst ein
          have em : m = m_n := hu_fn.1.2 i m m_n him_u hnm_u
          subst em
          exact ⟨k_n, hK₁s.predecessor_mem, p_n, hp_nC, r_n, hr_nC, hkp_n, hpr_n, hmem_n⟩
      · refine ⟨K₀, hK₀ω, hmK₀, fun i hin' m hmω him_u => ?_⟩
        rcases (hsucc i).mp hin' with hin | hsm
        · exact hcov₀ i hin m hmω him_u
        · have ein : i = n := hZF.1.eq_of_same_members i n hsm
          subst ein
          have em : m = m_n := hu_fn.1.2 i m m_n him_u hnm_u
          subst em
          exact ⟨k_n, ((hw.isOrdinal hKP).mem hK₀ω).transitive K₁ h₁₀ k_n hK₁s.predecessor_mem,
            p_n, hp_nC, r_n, hr_nC, hkp_n, hpr_n, hmem_n⟩
  obtain ⟨K, hKω, ⟨mK, hmKω, hKmK⟩, hKcov⟩ := hK_all l hlω (fun _ h => h)
  have hc_fn := fn0_function_l hKP hc.1
  obtain ⟨t, ht_fn, htr, _⟩ := ds_prefix_l I hZF hw hc_fn hKω
  have hfn_t : Fn0_d K C t := fn0_of_function_l hKP ht_fn
  have hsub_tc : M.MemberSubset t c := (ds_restrict_iff_l I ht_fn hc_fn.1).mp htr
  have ht_stem : Ch_stem_d C Q z ω t :=
    ⟨K, hKω, mK, hmKω, hKmK, hfn_t,
      fun i hiK p hpC hipt => hc.2.1 i (hw.transitive hKP K hKω i hiK) p hpC
        (hipt.elim fun v ⟨hv, hvt⟩ => ⟨v, hv, hsub_tc v hvt⟩),
      fun i hiK j hjK hji p hpC q hqC hipt hjqt =>
        hc.2.2.1 i (hw.transitive hKP K hKω i hiK) j (hw.transitive hKP K hKω j hjK) hji p hpC q hqC
          (hipt.elim fun v ⟨hv, hvt⟩ => ⟨v, hv, hsub_tc v hvt⟩)
          (hjqt.elim fun v ⟨hv, hvt⟩ => ⟨v, hv, hsub_tc v hvt⟩)⟩
  refine ⟨σ, t, (hSch t).mpr ht_stem, c, hxσc, hsub_tc, fun x' hx'X c' hx'σc' htc' => ?_⟩
  obtain ⟨y', hy'B, hx'y'⟩ := hf_ev.2.2 x' hx'X
  refine (hU_iff x').mpr ⟨y', huV y' hy'B fun v hvu => ?_, hx'y'⟩
  obtain ⟨i, m, hvim⟩ := hu_fn.1.1 v hvu
  have hmem_u : M.PairMember I i m u := ⟨v, hvim, hvu⟩
  have hil : M.mem i l := hu_fn.input_mem_of_pairMember hmem_u
  have hmω : M.mem m ω := hu_fn.output_mem_of_pairMember hmem_u
  obtain ⟨k, hkK, p, hpC, r, hrC, hkpc, hpr, hmem_σ⟩ := hKcov i hil m hmω hmem_u
  have hkpt : M.PairMember I k p t := (htr.2 k p).mpr ⟨hkK, hkpc⟩
  have hkpc' : Rd_entry_d k p c' := hkpt.elim fun w ⟨hw, hwt⟩ => ⟨w, hw, htc' w hwt⟩
  obtain ⟨w', hw', hwy'⟩ := (heval_iff hx'y' hx'σc' (hw.transitive hKP l hlω i hil) hmω).mpr
    ⟨k, hw.transitive hKP K hKω k hkK, p, hpC, r, hrC, hkpc', hpr, hmem_σ⟩
  exact kpair_unique_l M hZF.1 hw' hvim ▸ hwy'

private set_predicate Ch_dc_step_d / ch_dc_step_m (w₁ w₂) in M :=
  ⟪∃ s₁ k₁ s₂ k₂, kpair_sat_l(w₁, s₁, k₁) ∧ kpair_sat_l(w₂, s₂, k₂) ∧
    KP.succ0_sat_l(k₂, k₁) ∧ s₁ ⊆ s₂ ∧ ¬ (s₂ ⊆ s₁)⟫

/-- 任意好实数名 `σ ∈ P_nice` 与任意非空有限茎 `t₀ ∈ S_ch` 的基本纤维柱集在 `X_ch` 中非空。 -/
theoremₛ ch_cyl_nonempty_l (hZFC : M.Models ZFC)
    {C Q z ω P_nice S_ch X_ch σ t₀ : M.Domain}
    (hw : M.IsOmega ω)
    (hP_nice : ∀ σ', M.mem σ' P_nice ↔ Nice_real0_d C Q z ω σ')
    (hSch : ∀ t, M.mem t S_ch ↔ Ch_stem_d C Q z ω t)
    (hX : ∀ x, M.mem x X_ch ↔ ∃ σ', M.mem σ' P_nice ∧ ∃ c, KPair_d M x σ' c ∧ Ch_point_d C Q z ω σ' c)
    (hσP : M.mem σ P_nice) (ht₀S : M.mem t₀ S_ch) :
    ∃ x c, M.mem x X_ch ∧ KPair_d M x σ c ∧ M.MemberSubset t₀ c := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hσ := (hP_nice σ).mp hσP
  have ht₀ := (hSch t₀).mp ht₀S
  obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
  obtain ⟨q₀, hq₀C, hq₀z, hlast₀⟩ := ch_stem_last_l ht₀
  obtain ⟨r₀, _, m₀, hm₀ω, hr₀q₀, hmem₀⟩ := hσ.2.2 z₀ hz₀ω q₀ hq₀C hq₀z
  obtain ⟨t_init, ht_init, hlast_init, hsub_init, _⟩ := ch_stem_append_l hZF hw ht₀ hlast₀ hr₀q₀
  obtain ⟨P_st, hP_st⟩ := KP.kprod_exists_l hKP S_ch ω
  letₛ W_st := ⟪w ∈ P_st | ∃ s ∈ S_ch, ∃ k ∈ ω, kpair_sat_l(w, s, k) ∧
    ∃ q ∈ C, ∃ r ∈ C, ∃ m ∈ ω, Last0_d(ω, C, s, q) ∧ Below0_d(C, Q, z, q, r) ∧ Nice_mem0_d(σ, k, m, r)⟫
  obtain ⟨w_init, hw_pair⟩ := I.total t_init z₀
  have hw_initW : M.mem w_init W_st := (hW_st w_init).mpr
    ⟨(hP_st w_init).mpr ⟨t_init, (hSch t_init).mpr ht_init, z₀, hz₀ω, hw_pair⟩,
     t_init, (hSch t_init).mpr ht_init, z₀, hz₀ω, hw_pair,
     r₀, hr₀q₀.1, r₀, hr₀q₀.1, m₀, hm₀ω, hlast_init, below0_refl_l hr₀q₀.1 hr₀q₀.2.2.1, hmem₀⟩
  let ρ₀ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  let φ_dc : BinarySchema 0 := { code := closedₛ ch_dc_step_m (.bound 1) .newest }
  have hφ_dc w₁ w₂ : φ_dc.denote ρ₀ w₁ w₂ ↔ Ch_dc_step_d w₁ w₂ :=
    readₛ ch_dc_step_sat_l hZF.1 ((ρ₀.push w₁).push w₂) (.bound 1) .newest
  obtain ⟨R_dc, _, hr_dc⟩ := ZF.exists_setRelationOn_of_denote hZF I φ_dc ρ₀ W_st
  obtain ⟨g, hg_fn, hgz, hgs⟩ := ZFC.dependent_choice_l I hZFC hw hw_initW (fun w₁ hw₁ => by
    obtain ⟨_, s₁, hs₁S, k₁, hk₁ω, hw₁_pair, _⟩ := (hW_st w₁).mp hw₁
    have hs₁ := (hSch s₁).mp hs₁S
    obtain ⟨k₂, hk₂s, hk₂ω⟩ := hw.1.2 k₁ hk₁ω
    obtain ⟨q₁, hq₁C, hq₁z, hlast₁⟩ := ch_stem_last_l hs₁
    obtain ⟨r₂, _, m₂, hm₂ω, hr₂q₁, hmem₂⟩ := hσ.2.2 k₂ hk₂ω q₁ hq₁C hq₁z
    obtain ⟨s₂, hs₂, hlast₂, hsub₁₂, hnsub₁₂⟩ := ch_stem_append_l hZF hw hs₁ hlast₁ hr₂q₁
    obtain ⟨w₂, hw₂_pair⟩ := I.total s₂ k₂
    have hw₂W : M.mem w₂ W_st := (hW_st w₂).mpr
      ⟨(hP_st w₂).mpr ⟨s₂, (hSch s₂).mpr hs₂, k₂, hk₂ω, hw₂_pair⟩,
       s₂, (hSch s₂).mpr hs₂, k₂, hk₂ω, hw₂_pair,
       r₂, hr₂q₁.1, r₂, hr₂q₁.1, m₂, hm₂ω, hlast₂, below0_refl_l hr₂q₁.1 hr₂q₁.2.2.1, hmem₂⟩
    exact ⟨w₂, hw₂W, (hr_dc w₁ w₂).mpr
      ⟨hw₁, hw₂W, (hφ_dc w₁ w₂).mpr ⟨s₁, k₁, s₂, k₂, hw₁_pair, hw₂_pair, hk₂s, hsub₁₂, hnsub₁₂⟩⟩⟩)
  have hcoord : ∀ k, M.mem k ω → ∀ w, M.PairMember I k w g → ∃ s, M.mem s S_ch ∧ KPair_d M w s k := by
    apply hw.induction (fun k => ∀ w, M.PairMember I k w g → ∃ s, M.mem s S_ch ∧ KPair_d M w s k)
    · letₛ D := ⟪k ∈ ω | ∀ w, ⟨k, w⟩[_] ∈ g → ∃ s ∈ S_ch, kpair_sat_l(w, s, k)⟫ using I
      exact ⟨D, hD⟩
    · intro e he w hkw
      have ew : w = w_init := hg_fn.1.2 e w w_init hkw (hgz e he)
      have ez : z₀ = e := hZF.1.eq_of_same_members z₀ e fun u => iff_of_false (hz₀ u) (he u)
      subst ew ez
      exact ⟨t_init, (hSch t_init).mpr ht_init, hw_pair⟩
    · intro k hkω ih k' hsucc w' hk'w'
      obtain ⟨w, _, hkw⟩ := hg_fn.2.2 k hkω
      obtain ⟨s, _, hw_sk⟩ := ih w hkw
      obtain ⟨_, hw'W, hstep⟩ := (hr_dc w w').mp (hgs k k' w w' hsucc hkw hk'w')
      obtain ⟨s₁, k₁, s₂, k₂, hw₁, hw₂, hk₂₁, _⟩ := (hφ_dc w w').mp hstep
      obtain ⟨_, rfl⟩ := kpair_injective_l M hw_sk hw₁
      have ek' : k₂ = k' := Structure.SuccessorOf.eq hZF.1 hk₂₁ hsucc
      subst ek'
      obtain ⟨_, s₂', hs₂'S, _, _, hw₂', _⟩ := (hW_st w').mp hw'W
      obtain ⟨rfl, _⟩ := kpair_injective_l M hw₂ hw₂'
      exact ⟨s₂, hs₂'S, hw₂⟩
  obtainₛ (point) H, hH_fn, gH := ⟪k ∈ ω ↦ s ∈ S_ch | ∃ w, ⟨k, w⟩[_] ∈ g ∧ kpair_sat_l(w, s, k)⟫ using I
  case value =>
    intro k hkω
    obtain ⟨w, _, hkw⟩ := hg_fn.2.2 k hkω
    obtain ⟨s, hsS, hwsk⟩ := hcoord k hkω w hkw
    refine ⟨s, hsS, ⟨w, hkw, hwsk⟩, ?_⟩
    rintro s' ⟨w', hkw', hws'k⟩
    have ew : w' = w := hg_fn.1.2 k w' w hkw' hkw
    subst ew
    exact (kpair_injective_l M hws'k hwsk).1
  obtain ⟨c, hc_pt, hsub_all, _⟩ := strict_chain_union_l hZF hw (fun t ht => (hSch t).mp ht) hH_fn
    (fun i j s₁ s₂ hij hs₁ hs₂ => by
      obtain ⟨_, w₁, hiw₁, hw₁⟩ := (gH i s₁).mp hs₁
      obtain ⟨_, w₂, hjw₂, hw₂⟩ := (gH j s₂).mp hs₂
      obtain ⟨s₁', k₁, s₂', k₂, hw₁', hw₂', _, hsub, hnsub⟩ :=
        (hφ_dc w₁ w₂).mp ((hr_dc w₁ w₂).mp (hgs i j w₁ w₂ hij hiw₁ hjw₂)).2.2
      obtain ⟨rfl, _⟩ := kpair_injective_l M hw₁ hw₁'
      obtain ⟨rfl, _⟩ := kpair_injective_l M hw₂ hw₂'
      exact ⟨hsub, hnsub⟩)
    (fun k hkω s_k hsk => by
      obtain ⟨_, w, hkw, hwsk⟩ := (gH k s_k).mp hsk
      obtain ⟨_, s', _, k', _, hw', q, hqC, r, hrC, m, hmω, hlast, hqr, hmem⟩ :=
        (hW_st w).mp (hg_fn.output_mem_of_pairMember hkw)
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hwsk hw'
      exact ⟨m, hmω, q, hqC, r, hrC, hlast, hqr, hmem⟩)
  have hinit_H : M.PairMember I z₀ t_init H := (gH z₀ t_init).mpr ⟨hz₀ω, w_init, hgz z₀ hz₀, hw_pair⟩
  obtain ⟨x, hxσc⟩ := I.total σ c
  exact ⟨x, c, (hX x).mpr ⟨σ, hσP, c, hxσc, hc_pt⟩, hxσc,
    fun v hvt₀ => hsub_all z₀ hz₀ω t_init hinit_H v (hsub_init v hvt₀)⟩

/-! ### 4. 根二分稠密性、局部加强延长稠密性与可数模型泛型覆盖 -/

/-- 根二分稠密谓词：任意 σ ∈ P_nice 与 p ∈ C \ {z} 下方存在落入 W_pos 或 W_neg 的初茎末项 q ≤₀ p。 -/
set_predicate Ub_root_dense_d / ub_root_dense_m (C Q z ω P_nice S_ch Γ W_pos W_neg) in M :=
  ⟪∀ σ ∈ P_nice, ∀ p ∈ C, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) →
    ∃ t ∈ S_ch, ∃ γ ∈ Γ, ∃ q ∈ C,
      kpair0_sat_l(γ, σ, t) ∧ Last0_d(ω, C, t, q) ∧ Below0_d(C, Q, z, q, p) ∧
      (γ ∈ W_pos ∨ γ ∈ W_neg)⟫

/-- 根集合在茎延长下的单调持久性。 -/
set_predicate Ub_root_mono_d / ub_root_mono_m (P_nice S_ch Γ W_pos W_neg) in M :=
  ⟪∀ σ ∈ P_nice, ∀ t ∈ S_ch, ∀ t' ∈ S_ch, ∀ γ ∈ Γ, ∀ γ' ∈ Γ,
    kpair0_sat_l(γ, σ, t) → kpair0_sat_l(γ', σ, t') → t ⊆ t' →
      (γ ∈ W_pos → γ' ∈ W_pos) ∧ (γ ∈ W_neg → γ' ∈ W_neg)⟫

/-- 局部加强延长稠密谓词（对抗审稿核心！）：对任意茎 t（末项 q₀）、轮号 k ∈ ω 及 q₀ 下方任意条件 p ≤₀ q₀，
存在严格真延长茎 t' ⊃ t 使末项 q' ≤₀ p（从而在 q₀ 下方真正稠密！）、⟨⟨σ, t'⟩, k⟩ ∈ V_avoid 且决定 σ(k)。 -/
set_predicate Ub_step_dense_d / ub_step_dense_m (C Q z ω P_nice S_ch Γ V_avoid) in M :=
  ⟪∀ σ ∈ P_nice, ∀ t ∈ S_ch, ∀ q₀ ∈ C, Last0_d(ω, C, t, q₀) →
    ∀ k ∈ ω, ∀ p ∈ C, Below0_d(C, Q, z, p, q₀) →
      ∃ t' ∈ S_ch, ∃ γ' ∈ Γ, ∃ q' ∈ C, ∃ r ∈ C, ∃ s_k ∈ ω,
        t ⊆ t' ∧ ¬ (t' ⊆ t) ∧
        kpair0_sat_l(γ', σ, t') ∧ rd_entry0_sat_l(γ', k, V_avoid) ∧
        Last0_d(ω, C, t', q') ∧ Below0_d(C, Q, z, q', p) ∧
        Below0_d(C, Q, z, q', r) ∧ Nice_mem0_d(σ, k, s_k, r)⟫

/-- 单次调用 `Ub_top_d` 提取 `(W_pos, W_neg, V_avoid, U_pos, U_neg)`，证明三大一阶稠密性质与正向地面投影可靠性。 -/
theoremₛ ub_extract_tables_l (hZFC : M.Models ZFC)
    {C R_C z_C ω B τB S_B A P_nice S_ch Γ Y F : M.Domain}
    (O : Cond_order_d M C R_C z_C)
    (fseqB : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω S_B)
    (topB : ∀ U, M.mem U τB ↔ Open_d S_B B U)
    (hub : Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A)
    (hP_nice : ∀ σ, M.mem σ P_nice ↔ Nice_real0_d C R_C z_C ω σ)
    (hSch : ∀ t, M.mem t S_ch ↔ Ch_stem_d C R_C z_C ω t)
    (pairΓ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Γ P_nice S_ch)
    (pairY : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω Γ)
    (spaceF : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω Y F) :
    ∃ W_pos W_neg V_avoid U_pos U_neg,
      Tree_d F U_pos ∧ Tree_d F U_neg ∧
      (∀ u, M.mem u U_pos ↔ M.mem u F ∧ Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_pos V_avoid u) ∧
      (∀ u, M.mem u U_neg ↔ M.mem u F ∧ Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_neg V_avoid u) ∧
      Ub_root_dense_d C R_C z_C ω P_nice S_ch Γ W_pos W_neg ∧
      Ub_root_mono_d P_nice S_ch Γ W_pos W_neg ∧
      Ub_step_dense_d C R_C z_C ω P_nice S_ch Γ V_avoid ∧
      (∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω Y F U_pos x → M.mem x A) ∧
      (∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω Y F U_neg x →
        M.mem x B ∧ ¬ M.mem x A) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hw := hub.baire.1
  obtainₛ C_all, hC_all := ⟪ω ⟶ C⟫ using I
  obtain ⟨P_rawX, hP_rawX⟩ := KP.kprod_exists_l hKP P_nice C_all
  letₛ X_ch := ⟪x ∈ P_rawX | ∃ σ ∈ P_nice, ∃ c, kpair_sat_l(x, σ, c) ∧ Ch_point_d(C, R_C, z_C, ω, σ, c)⟫
  have hX x : M.mem x X_ch ↔ ∃ σ, M.mem σ P_nice ∧ ∃ c, KPair_d M x σ c ∧ Ch_point_d C R_C z_C ω σ c :=
    (hX_ch x).trans ⟨And.right, fun ⟨σ, hσP, c, hxσc, hc⟩ =>
      ⟨(hP_rawX x).mpr ⟨σ, hσP, c, (hC_all c).mpr (fn0_function_l hKP hc.1), hxσc⟩, σ, hσP, c, hxσc, hc⟩⟩
  obtain ⟨τ_ch, top_ch, hτ_ch⟩ := ch_topology_l hZF hw hSch hX
  obtain ⟨f_ev, cont_ev, hev_iff⟩ :=
    ch_eval_cont_l hZF O hub.baire fseqB topB (fun σ h => (hP_nice σ).mp h) hSch hX hτ_ch
  letₛ E_A := ⟪x ∈ X_ch | ∃ y ∈ A, ⟨x, y⟩[_] ∈ f_ev⟫ using I
  obtain ⟨_, O_open, hO_openτ, S_err, hsym_diff, _, D_nwd, F_nwd, hF_nwd, hnwd_all, hcov_err⟩ :=
    hub.pullback X_ch τ_ch f_ev E_A top_ch cont_ev hE_A
  -- 预分离地面集合 W_pos, W_neg ⊆ Γ 与 V_avoid ⊆ Γ × ω
  letₛ W_pos := ⟪γ ∈ Γ | ∃ σ ∈ P_nice, ∃ t ∈ S_ch, kpair0_sat_l(γ, σ, t) ∧
    ∀ x ∈ X_ch, ∀ c, kpair_sat_l(x, σ, c) → t ⊆ c → x ∈ O_open⟫
  letₛ W_neg := ⟪γ ∈ Γ | ∃ σ ∈ P_nice, ∃ t ∈ S_ch, kpair0_sat_l(γ, σ, t) ∧
    ∀ x ∈ X_ch, ∀ c, kpair_sat_l(x, σ, c) → t ⊆ c → x ∉ O_open⟫
  obtain ⟨P_Γω, hP_Γω⟩ := KP.kprod_exists_l hKP Γ ω
  letₛ V_avoid := ⟪w ∈ P_Γω | ∃ γ ∈ Γ, ∃ k ∈ ω, ∃ σ ∈ P_nice, ∃ t ∈ S_ch,
    kpair0_sat_l(w, γ, k) ∧ kpair0_sat_l(γ, σ, t) ∧
    ∀ N ∈ D_nwd, rd_entry0_sat_l(k, N, F_nwd) →
      ∀ x ∈ X_ch, ∀ c, kpair_sat_l(x, σ, c) → t ⊆ c → x ∉ N⟫
  letₛ U_pos := ⟪u ∈ F | Ub_node0_d(C, R_C, z_C, ω, P_nice, S_ch, Γ, Y, W_pos, V_avoid, u)⟫
  letₛ U_neg := ⟪u ∈ F | Ub_node0_d(C, R_C, z_C, ω, P_nice, S_ch, Γ, Y, W_neg, V_avoid, u)⟫
  have tree_pos : Tree_d F U_pos := ub_node0_tree_l hKP spaceF hU_pos
  have tree_neg : Tree_d F U_neg := ub_node0_tree_l hKP spaceF hU_neg
  -- (1) 证明 Ub_root_dense_d
  have hroot_dense : Ub_root_dense_d C R_C z_C ω P_nice S_ch Γ W_pos W_neg := by
    intro σ hσP p hpC hpz
    by_cases hhit : ∃ t, M.mem t S_ch ∧ ∃ γ, M.mem γ Γ ∧ ∃ q, M.mem q C ∧
        KPair_d M γ σ t ∧ Last0_d ω C t q ∧ Below0_d C R_C z_C q p ∧ M.mem γ W_pos
    · obtain ⟨t, htS, γ, hγΓ, q, hqC, hγ, hlast, hqp, hγW⟩ := hhit
      exact ⟨t, htS, γ, hγΓ, q, hqC, hγ, hlast, hqp, Or.inl hγW⟩
    · obtain ⟨t₀, ht₀, hlast₀, ht₀_sub⟩ := ch_stem_singleton_l hZF hw hpC hpz
      have ht₀S : M.mem t₀ S_ch := (hSch t₀).mpr ht₀
      obtain ⟨γ₀, hγ₀⟩ := I.total σ t₀
      have hγ₀Γ : M.mem γ₀ Γ := (pairΓ γ₀).mpr ⟨σ, hσP, t₀, ht₀S, hγ₀⟩
      have hγ₀_neg : M.mem γ₀ W_neg := by
        refine (hW_neg γ₀).mpr ⟨hγ₀Γ, σ, hσP, t₀, ht₀S, hγ₀, fun x hxX c hxσc ht₀c hxO => ?_⟩
        obtain ⟨σ', _, c', hxσc', hc⟩ := (hX x).mp hxX
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hxσc hxσc'
        obtain ⟨σ₁, t₁, ht₁S, c₁, hx₁, ht₁c, hO_sub⟩ := ((hτ_ch O_open).mp hO_openτ).2 x hxO
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hxσc hx₁
        have ht₁ := (hSch t₁).mp ht₁S
        obtain ⟨q₁, hq₁C, _, hlast₁⟩ := ch_stem_last_l ht₁
        obtain ⟨_, l₁, _, m₁, hm₁ω, _, _, hm₁q₁⟩ := hlast₁
        obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
        have hz₀p : Rd_entry_d z₀ p c := (ht₀_sub c hc.1).mp ht₀c z₀ hz₀
        have hm₁q₁_c : Rd_entry_d m₁ q₁ c := hm₁q₁.elim fun v ⟨hv, hvt₁⟩ => ⟨v, hv, ht₁c v hvt₁⟩
        have hz₀_le_m₁ : z₀ = m₁ ∨ M.mem z₀ m₁ := by
          by_cases hne : ∃ u, M.mem u m₁
          · exact Or.inr (Structure.IsOrdinal.empty_mem_of_nonempty hKP ((hw.isOrdinal hKP).mem hm₁ω) hne hz₀)
          · exact Or.inl (hZF.1.eq_of_same_members z₀ m₁ fun u => iff_of_false (hz₀ u) fun hu => hne ⟨u, hu⟩)
        have hq₁p : Below0_d C R_C z_C q₁ p :=
          ch_chain_le_l hZF O hw hc.1 hc.2.1 hc.2.2.1 z₀ m₁ hz₀ω hm₁ω hz₀_le_m₁ p q₁ hz₀p hm₁q₁_c
        obtain ⟨γ₁, hγ₁⟩ := I.total σ t₁
        have hγ₁Γ : M.mem γ₁ Γ := (pairΓ γ₁).mpr ⟨σ, hσP, t₁, ht₁S, hγ₁⟩
        exact hhit ⟨t₁, ht₁S, γ₁, hγ₁Γ, q₁, hq₁C, hγ₁, hlast₁, hq₁p,
          (hW_pos γ₁).mpr ⟨hγ₁Γ, σ, hσP, t₁, ht₁S, hγ₁, hO_sub⟩⟩
      exact ⟨t₀, ht₀S, γ₀, hγ₀Γ, p, hpC, hγ₀, hlast₀, below0_refl_l hpC hpz, Or.inr hγ₀_neg⟩
  -- (2) 证明 Ub_root_mono_d
  have hroot_mono : Ub_root_mono_d P_nice S_ch Γ W_pos W_neg := by
    intro σ hσP t _ t' ht'S γ _ γ' hγ'Γ hγ hγ' htt'
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩
    · obtain ⟨_, σ₀, _, t₀, _, hγ₀, hsubO⟩ := (hW_pos γ).mp hpos
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ hγ₀
      exact (hW_pos γ').mpr ⟨hγ'Γ, σ, hσP, t', ht'S, hγ',
        fun x hxX c hxσc ht'c => hsubO x hxX c hxσc fun v hvt => ht'c v (htt' v hvt)⟩
    · obtain ⟨_, σ₀, _, t₀, _, hγ₀, hdisjO⟩ := (hW_neg γ).mp hneg
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ hγ₀
      exact (hW_neg γ').mpr ⟨hγ'Γ, σ, hσP, t', ht'S, hγ',
        fun x hxX c hxσc ht'c => hdisjO x hxX c hxσc fun v hvt => ht'c v (htt' v hvt)⟩
  -- (3) 证明 Ub_step_dense_d
  have hstep_dense : Ub_step_dense_d C R_C z_C ω P_nice S_ch Γ V_avoid := by
    intro σ hσP t htS q₀ _ hlast₀ k hkω p _ hpq₀
    have hσ := (hP_nice σ).mp hσP
    have ht := (hSch t).mp htS
    -- 先把 p ≤₀ q₀ 追加到 t 末尾得 t_p ⊃ t，锁定后续一切延长末项均 ≤₀ p！
    obtain ⟨t_p, htp, hlast_p, hsub_tp, hnsub_tp⟩ := ch_stem_append_l hZF hw ht hlast₀ hpq₀
    have htpS : M.mem t_p S_ch := (hSch t_p).mpr htp
    letₛ B_tp := ⟪x ∈ X_ch | ∃ c, kpair_sat_l(x, σ, c) ∧ t_p ⊆ c⟫
    have hB_tp_open : M.mem B_tp τ_ch := (hτ_ch B_tp).mpr
      ⟨fun x hx => ((hB_tp x).mp hx).1, fun x hx => by
        obtain ⟨_, c, hxσc, htpc⟩ := (hB_tp x).mp hx
        exact ⟨σ, t_p, htpS, c, hxσc, htpc, fun x' hx' c' hx'σc' htpc' =>
          (hB_tp x').mpr ⟨hx', c', hx'σc', htpc'⟩⟩⟩
    obtain ⟨x_ne, c_ne, hx_neX, hx_ne_pair, htpc_ne⟩ :=
      ch_cyl_nonempty_l hZFC hw hP_nice hSch hX hσP htpS
    obtain ⟨N_k, hNkD, hkNk⟩ := hF_nwd.2.1 k hkω
    obtain ⟨V_ok, hV_okτ, ⟨y₀, hy₀V, _⟩, hV_sub_B, hV_disj_N⟩ :=
      (hnwd_all N_k hNkD).2 B_tp hB_tp_open ⟨x_ne, (hB_tp x_ne).mpr ⟨hx_neX, c_ne, hx_ne_pair, htpc_ne⟩, trivial⟩
    obtain ⟨hy₀X, c₀, hy₀_pair, htpc₀⟩ := (hB_tp y₀).mp (hV_sub_B y₀ hy₀V)
    obtain ⟨_, _, c₀', hy₀_pair', hc₀⟩ := (hX y₀).mp hy₀X
    obtain ⟨_, rfl⟩ := kpair_injective_l M hy₀_pair hy₀_pair'
    obtain ⟨σ₁, t₁, ht₁S, c₁, hy₀_pair₁, ht₁c₀, hB₁_sub_V⟩ := ((hτ_ch V_ok).mp hV_okτ).2 y₀ hy₀V
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hy₀_pair hy₀_pair₁
    obtain ⟨l_p, hlpω, _, _, _, hfn_p, _⟩ := htp
    obtain ⟨l₁, hl₁ω, _, _, _, hfn₁, _⟩ := (hSch t₁).mp ht₁S
    have cmp_p1 := ds_prefix_compare_l I hZF.1 (hw.isOrdinal hKP) hlpω hl₁ω
      (fn0_function_l hKP hfn_p) (fn0_function_l hKP hfn₁) (fn0_function_l hKP hc₀.1).1 htpc₀ ht₁c₀
    obtain ⟨t₂, ht₂S, htp_sub_t₂, hdisj₂⟩ :
        ∃ t₂, M.mem t₂ S_ch ∧ M.MemberSubset t_p t₂ ∧
          ∀ x, M.mem x X_ch → ∀ c, KPair_d M x σ c → M.MemberSubset t₂ c → ¬ M.mem x N_k := by
      rcases cmp_p1 with hp₁ | h₁p
      · exact ⟨t₁, ht₁S, hp₁, fun x hxX c hxσc ht₁c => hV_disj_N x (hB₁_sub_V x hxX c hxσc ht₁c)⟩
      · exact ⟨t_p, htpS, fun _ h => h, fun x hxX c hxσc htpc =>
          hV_disj_N x (hB₁_sub_V x hxX c hxσc fun v hv => htpc v (h₁p v hv))⟩
    have ht₂ := (hSch t₂).mp ht₂S
    obtain ⟨q₂, hq₂C, hq₂z, hlast₂⟩ := ch_stem_last_l ht₂
    have hq₂_le_p : Below0_d C R_C z_C q₂ p := by
      obtain ⟨_, l_p', _, m_p, _, _, hfn_p', hm_pp⟩ := hlast_p
      exact ch_stem_last_le_l hZF O hw ht₂ hlast₂ m_p p
        (hm_pp.elim fun v ⟨hv, hvtp⟩ => ⟨v, hv, htp_sub_t₂ v hvtp⟩)
    obtain ⟨q', hq'C, s_k, hskω, hq'q₂, hmem_k⟩ := hσ.2.2 k hkω q₂ hq₂C hq₂z
    obtain ⟨t', ht', hlast', ht₂_sub_t', _⟩ := ch_stem_append_l hZF hw ht₂ hlast₂ hq'q₂
    have ht'S : M.mem t' S_ch := (hSch t').mpr ht'
    obtain ⟨γ', hγ'⟩ := I.total σ t'
    have hγ'Γ : M.mem γ' Γ := (pairΓ γ').mpr ⟨σ, hσP, t', ht'S, hγ'⟩
    obtain ⟨w_av, hw_av⟩ := I.total γ' k
    have hw_avV : M.mem w_av V_avoid := (hV_avoid w_av).mpr
      ⟨(hP_Γω w_av).mpr ⟨γ', hγ'Γ, k, hkω, hw_av⟩,
       γ', hγ'Γ, k, hkω, σ, hσP, t', ht'S, hw_av, hγ',
       fun N hND hkN x hxX c hxσc ht'c =>
         (hF_nwd.2.2 k hkω N hND N_k hNkD hkN hkNk) ▸
           hdisj₂ x hxX c hxσc fun v hv => ht'c v (ht₂_sub_t' v hv)⟩
    have ht_sub_t' : M.MemberSubset t t' := fun v hv => ht₂_sub_t' v (htp_sub_t₂ v (hsub_tp v hv))
    have hnt'_sub_t : ¬ M.MemberSubset t' t := fun hback =>
      hnsub_tp fun v hv => hback v (ht₂_sub_t' v (htp_sub_t₂ v hv))
    exact ⟨t', ht'S, γ', hγ'Γ, q', hq'C, q', hq'C, s_k, hskω,
      ht_sub_t', hnt'_sub_t, hγ', ⟨w_av, hw_av, hw_avV⟩,
      hlast', below0_trans_l O hq'q₂ hq₂_le_p, below0_refl_l hq'q₂.1 hq'q₂.2.2.1, hmem_k⟩
  -- (4) 正负双树地面投影的正向可靠性（统一证明）
  have proj_sound (pos : Bool) {x : M.Domain}
      (hproj : Tp_projection_d I ω ω Y F (if pos then U_pos else U_neg) x) :
      M.mem x B ∧ (if pos then M.mem x A else ¬ M.mem x A) := by
    obtain ⟨q_br, fq_br, hbr, hleft⟩ := hproj
    have hxB : M.mem x B := (hub.baire.2 x).mpr hleft.1
    have hcut := (tree_branch_l I hZF hw spaceF fq_br).mp hbr
    obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
    obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
    obtain ⟨u₁, hu₁U, hu₁r⟩ := hcut z₁ hz₁ω
    obtain ⟨y₀, hy₀Y, hz₀y₀⟩ := fq_br.2.2 z₀ hz₀ω
    obtain ⟨s₀, hs₀ω, γ₀, hγ₀Γ, hy₀_pair⟩ := (pairY y₀).mp hy₀Y
    obtain ⟨σ₀, hσ₀P, t₀, ht₀S, hγ₀_pair⟩ := (pairΓ γ₀).mp hγ₀Γ
    have hu₁_node : Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y (if pos then W_pos else W_neg) V_avoid u₁ := by
      cases pos
      · exact ((hU_neg u₁).mp hu₁U).2
      · exact ((hU_pos u₁).mp hu₁U).2
    obtain ⟨l₁_u, _, hfn_u₁, hbody₁⟩ := hu₁_node
    have hz₀_u₁ : Rd_entry_d z₀ y₀ u₁ := (hu₁r.2 z₀ y₀).mpr ⟨hz₁.predecessor_mem, hz₀y₀⟩
    have hγ₀_root : M.mem γ₀ (if pos then W_pos else W_neg) :=
      (hbody₁ z₀ (hfn_u₁.bound_l hz₀_u₁).1 y₀ hy₀Y hz₀_u₁ s₀ hs₀ω γ₀ hγ₀Γ σ₀ hσ₀P t₀ ht₀S
        hy₀_pair hγ₀_pair).1 hz₀
    -- 提取每层 k ∈ ω 的茎 H(k) = t_k ∈ S_ch，并验证恒定 σ_k = σ₀
    obtainₛ (point) H, hH_fn, gH := ⟪k ∈ ω ↦ t_k ∈ S_ch |
      ∃ y_k ∈ Y, ∃ s_k ∈ ω, ∃ γ_k ∈ Γ, ∃ σ_k ∈ P_nice,
        ⟨k, y_k⟩[_] ∈ q_br ∧ kpair0_sat_l(y_k, s_k, γ_k) ∧ kpair0_sat_l(γ_k, σ_k, t_k)⟫ using I
    case value =>
      intro k hkω
      obtain ⟨y_k, hy_kY, hky_k⟩ := fq_br.2.2 k hkω
      obtain ⟨s_k, hs_kω, γ_k, hγ_kΓ, hy_pair⟩ := (pairY y_k).mp hy_kY
      obtain ⟨σ_k, hσ_kP, t_k, ht_kS, hγ_pair⟩ := (pairΓ γ_k).mp hγ_kΓ
      refine ⟨t_k, ht_kS, ⟨y_k, hy_kY, s_k, hs_kω, γ_k, hγ_kΓ, σ_k, hσ_kP, hky_k, hy_pair, hγ_pair⟩, ?_⟩
      rintro t_k' ⟨y_k', _, _, _, γ_k', _, _, _, hky_k', hy_pair', hγ_pair'⟩
      have ey : y_k' = y_k := fq_br.1.2 k y_k' y_k hky_k' hky_k
      subst ey
      obtain ⟨_, rfl⟩ := kpair_injective_l M hy_pair hy_pair'
      exact (kpair_injective_l M hγ_pair' hγ_pair).2
    have hlayer {k t_k} (hkω : M.mem k ω) (hkt : M.PairMember I k t_k H) :
        ∃ y_k s_k γ_k q_k r_k, M.mem y_k Y ∧ M.mem s_k ω ∧ M.mem γ_k Γ ∧ M.mem q_k C ∧ M.mem r_k C ∧
          M.PairMember I k y_k q_br ∧ KPair_d M y_k s_k γ_k ∧ KPair_d M γ_k σ₀ t_k ∧
          M.PairMember I k s_k x ∧ Rd_entry_d γ_k k V_avoid ∧
          Last0_d ω C t_k q_k ∧ Below0_d C R_C z_C q_k r_k ∧ Nice_mem0_d σ₀ k s_k r_k := by
      obtain ⟨_, y_k, hy_kY, s_k, hs_kω, γ_k, hγ_kΓ, σ_k, hσ_kP, hky_k, hy_pair, hγ_pair⟩ := (gH k t_k).mp hkt
      obtain ⟨k_nx, hknx_s, hknxω⟩ := hw.1.2 k hkω
      obtain ⟨u_k, hu_kU, hu_kr⟩ := hcut k_nx hknxω
      have hu_k_node : Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y (if pos then W_pos else W_neg) V_avoid u_k := by
        cases pos
        · exact ((hU_neg u_k).mp hu_kU).2
        · exact ((hU_pos u_k).mp hu_kU).2
      obtain ⟨l_uk, _, hfn_uk, hbody_k⟩ := hu_k_node
      have hk_uk : Rd_entry_d k y_k u_k := (hu_kr.2 k y_k).mpr ⟨hknx_s.predecessor_mem, hky_k⟩
      obtain ⟨_, havoid, ⟨q_k, hq_kC, r_k, hr_kC, hlast_k, hqr_k, hmem_k⟩, hprev_k⟩ :=
        hbody_k k (hfn_uk.bound_l hk_uk).1 y_k hy_kY hk_uk s_k hs_kω γ_k hγ_kΓ σ_k hσ_kP
          t_k (hH_fn.output_mem_of_pairMember hkt) hy_pair hγ_pair
      have eσ : σ_k = σ₀ := by
        by_cases hne : ∃ a, M.mem a k
        · have hz₀k : M.mem z₀ k :=
            Structure.IsOrdinal.empty_mem_of_nonempty hKP ((hw.isOrdinal hKP).mem hkω) hne hz₀
          have hz₀_knx : M.mem z₀ k_nx :=
            ((hw.isOrdinal hKP).mem hknxω).transitive k hknx_s.predecessor_mem z₀ hz₀k
          have hz₀_uk : Rd_entry_d z₀ y₀ u_k := (hu_kr.2 z₀ y₀).mpr ⟨hz₀_knx, hz₀y₀⟩
          exact (hprev_k z₀ hz₀k y₀ hy₀Y hz₀_uk s₀ hs₀ω γ₀ hγ₀Γ σ₀ hσ₀P t₀ ht₀S hy₀_pair hγ₀_pair).1.symm
        · have ekz : k = z₀ := hZF.1.eq_of_same_members k z₀ fun a => iff_of_false (fun ha => hne ⟨a, ha⟩) (hz₀ a)
          subst ekz
          have ey : y_k = y₀ := fq_br.1.2 k y_k y₀ hky_k hz₀y₀
          subst ey
          obtain ⟨_, rfl⟩ := kpair_injective_l M hy_pair hy₀_pair
          exact (kpair_injective_l M hγ_pair hγ₀_pair).1
      subst eσ
      have hks_x : M.PairMember I k s_k x := (hleft.2 k s_k).mpr ⟨y_k, γ_k, hky_k, hy_pair⟩
      exact ⟨y_k, s_k, γ_k, q_k, r_k, hy_kY, hs_kω, hγ_kΓ, hq_kC, hr_kC,
        hky_k, hy_pair, hγ_pair, hks_x, havoid, hlast_k, hqr_k, hmem_k⟩
    obtain ⟨c, hc_pt, hsub_all, heval_all⟩ :=
      strict_chain_union_l hZF hw (fun t ht => (hSch t).mp ht) hH_fn
        (fun i j t_i t_j hij hti htj => by
          have hjω : M.mem j ω := hH_fn.input_mem_of_pairMember htj
          obtain ⟨_, y_i, hy_iY, s_i, hs_iω, γ_i, hγ_iΓ, σ_i, hσ_iP, hiy_i, hy_i_p, hγ_i_p⟩ := (gH i t_i).mp hti
          obtain ⟨_, y_j, hy_jY, s_j, hs_jω, γ_j, hγ_jΓ, σ_j, hσ_jP, hjy_j, hy_j_p, hγ_j_p⟩ := (gH j t_j).mp htj
          obtain ⟨j_nx, hjnx_s, hjnxω⟩ := hw.1.2 j hjω
          obtain ⟨u_j, hu_jU, hu_jr⟩ := hcut j_nx hjnxω
          have hu_j_node : Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y (if pos then W_pos else W_neg) V_avoid u_j := by
            cases pos
            · exact ((hU_neg u_j).mp hu_jU).2
            · exact ((hU_pos u_j).mp hu_jU).2
          obtain ⟨l_uj, _, hfn_uj, hbody_j⟩ := hu_j_node
          have hj_uj : Rd_entry_d j y_j u_j := (hu_jr.2 j y_j).mpr ⟨hjnx_s.predecessor_mem, hjy_j⟩
          have hi_jnx : M.mem i j_nx :=
            ((hw.isOrdinal hKP).mem hjnxω).transitive j hjnx_s.predecessor_mem i hij.predecessor_mem
          have hi_uj : Rd_entry_d i y_i u_j := (hu_jr.2 i y_i).mpr ⟨hi_jnx, hiy_i⟩
          exact ((((hbody_j j (hfn_uj.bound_l hj_uj).1 y_j hy_jY hj_uj s_j hs_jω γ_j hγ_jΓ σ_j hσ_jP
            t_j (hH_fn.output_mem_of_pairMember htj) hy_j_p hγ_j_p).2.2.2)
            i hij.predecessor_mem y_i hy_iY hi_uj s_i hs_iω γ_i hγ_iΓ σ_i hσ_iP
            t_i (hH_fn.output_mem_of_pairMember hti) hy_i_p hγ_i_p)).2)
        (fun k hkω t_k hkt => by
          obtain ⟨_, s_k, _, q_k, r_k, _, hs_kω, _, hq_kC, hr_kC, _, _, _, _, _, hlast_k, hqr_k, hmem_k⟩ :=
            hlayer hkω hkt
          exact ⟨s_k, hs_kω, q_k, hq_kC, r_k, hr_kC, hlast_k, hqr_k, hmem_k⟩)
    obtain ⟨x_pt, hx_pt_pair⟩ := I.total σ₀ c
    have hx_ptX : M.mem x_pt X_ch := (hX x_pt).mpr ⟨σ₀, hσ₀P, c, hx_pt_pair, hc_pt⟩
    obtain ⟨y_ev, _, hxy_ev⟩ := cont_ev.1.2.2 x_pt hx_ptX
    have hy_ev_fn := (hub.baire.2 y_ev).mp (cont_ev.1.output_mem_of_pairMember hxy_ev)
    have ey_ev : y_ev = x := by
      apply hy_ev_fn.1.1.eq_of_pairMember_iff hZF.1 hleft.1.1.1
      intro k m
      constructor
      · intro hkmy
        have hkω : M.mem k ω := hy_ev_fn.input_mem_of_pairMember hkmy
        have hmω : M.mem m ω := hy_ev_fn.output_mem_of_pairMember hkmy
        obtain ⟨t_k, _, hkt⟩ := hH_fn.2.2 k hkω
        obtain ⟨_, s_k, _, q_k, r_k, _, hs_kω, _, hq_kC, hr_kC, _, _, _, hks_x, _, hlast_k, hqr_k, hmem_k⟩ :=
          hlayer hkω hkt
        have em : m = s_k := nice_eval_unique_l hZF O hw ((hP_nice σ₀).mp hσ₀P) hc_pt hkω hmω hs_kω
          ((hev_iff x_pt y_ev hxy_ev σ₀ c hx_pt_pair k m hkω hmω).mp hkmy)
          (heval_all k hkω t_k s_k q_k r_k hkt hs_kω hq_kC hr_kC hlast_k hqr_k hmem_k)
        exact em ▸ hks_x
      · intro hkmx
        have hkω : M.mem k ω := hleft.1.input_mem_of_pairMember hkmx
        have hmω : M.mem m ω := hleft.1.output_mem_of_pairMember hkmx
        obtain ⟨t_k, _, hkt⟩ := hH_fn.2.2 k hkω
        obtain ⟨_, s_k, _, q_k, r_k, _, hs_kω, _, hq_kC, hr_kC, _, _, _, hks_x, _, hlast_k, hqr_k, hmem_k⟩ :=
          hlayer hkω hkt
        have em : s_k = m := hleft.1.1.2 k s_k m hks_x hkmx
        subst em
        exact (hev_iff x_pt y_ev hxy_ev σ₀ c hx_pt_pair k s_k hkω hs_kω).mpr
          (heval_all k hkω t_k s_k q_k r_k hkt hs_kω hq_kC hr_kC hlast_k hqr_k hmem_k)
    subst ey_ev
    have hx_not_err : ¬ M.mem x_pt S_err := by
      intro hxS
      obtain ⟨k, hkω, N_k, hNkD, hkNk, hxNk⟩ := hcov_err x_pt hxS
      obtain ⟨t_k, _, hkt⟩ := hH_fn.2.2 k hkω
      obtain ⟨_, _, γ_k, _, _, _, _, _, _, _, _, _, hγ_k_p, _, havoid, _⟩ := hlayer hkω hkt
      obtain ⟨w_av, hw_av, hw_avV⟩ := havoid
      obtain ⟨_, γ', _, k', _, σ', _, t', _, hw_av', hγ'', hdisjN⟩ := (hV_avoid w_av).mp hw_avV
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw_av hw_av'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ_k_p hγ''
      exact hdisjN N_k hNkD hkNk x_pt hx_ptX c hx_pt_pair (hsub_all k hkω t_k hkt) hxNk
    have hz₀t₀_H : M.PairMember I z₀ t₀ H :=
      (gH z₀ t₀).mpr ⟨hz₀ω, y₀, hy₀Y, s₀, hs₀ω, γ₀, hγ₀Γ, σ₀, hσ₀P, hz₀y₀, hy₀_pair, hγ₀_pair⟩
    have ht₀_sub_c : M.MemberSubset t₀ c := hsub_all z₀ hz₀ω t₀ hz₀t₀_H
    cases pos
    · refine ⟨hxB, fun hxA => hx_not_err (hsym_diff x_pt (Or.inl ⟨(hE_A x_pt).mpr ⟨hx_ptX, y_ev, hxA, hxy_ev⟩, ?_⟩))⟩
      obtain ⟨_, σ', _, t', _, hγ₀', hnotO⟩ := (hW_neg γ₀).mp hγ₀_root
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ₀_pair hγ₀'
      exact hnotO x_pt hx_ptX c hx_pt_pair ht₀_sub_c
    · refine ⟨hxB, ?_⟩
      obtain ⟨_, σ', _, t', _, hγ₀', hinO⟩ := (hW_pos γ₀).mp hγ₀_root
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ₀_pair hγ₀'
      have hxO : M.mem x_pt O_open := hinO x_pt hx_ptX c hx_pt_pair ht₀_sub_c
      have hxEA : M.mem x_pt E_A := Classical.byContradiction fun hnEA =>
        hx_not_err (hsym_diff x_pt (Or.inr ⟨hxO, hnEA⟩))
      obtain ⟨_, y', hy'A, hxy'⟩ := (hE_A x_pt).mp hxEA
      exact (cont_ev.1.1.2 x_pt y' y_ev hxy' hxy_ev) ▸ hy'A
  exact ⟨W_pos, W_neg, V_avoid, U_pos, U_neg, tree_pos, tree_neg, hU_pos, hU_neg,
    hroot_dense, hroot_mono, hstep_dense,
    fun x h => (proj_sound true h).2, fun x h => proj_sound false h⟩

private set_predicate Ub_pair_step_d / ub_pair_step_m (σ w₁ w₂) in M :=
  ⟪∃ y₁ k₁ y₂ k₂ s₁ t₁ γ₁ s₂ t₂ γ₂,
    kpair_sat_l(w₁, y₁, k₁) ∧ kpair_sat_l(w₂, y₂, k₂) ∧
    KP.succ0_sat_l(k₂, k₁) ∧
    kpair_sat_l(γ₁, σ, t₁) ∧ kpair_sat_l(y₁, s₁, γ₁) ∧
    kpair_sat_l(γ₂, σ, t₂) ∧ kpair_sat_l(y₂, s₂, γ₂) ∧
    t₁ ⊆ t₂ ∧ ¬ (t₂ ⊆ t₁)⟫

private set_predicate Ub_pair_lt_d / ub_pair_lt_m (σ w₁ w₂) in M :=
  ⟪∃ y₁ k₁ y₂ k₂ s₁ t₁ γ₁ s₂ t₂ γ₂,
    kpair_sat_l(w₁, y₁, k₁) ∧ kpair_sat_l(w₂, y₂, k₂) ∧
    kpair_sat_l(γ₁, σ, t₁) ∧ kpair_sat_l(y₁, s₁, γ₁) ∧
    kpair_sat_l(γ₂, σ, t₂) ∧ kpair_sat_l(y₂, s₂, γ₂) ∧
    t₁ ⊆ t₂ ∧ ¬ (t₂ ⊆ t₁)⟫

/-- 地面实数覆盖引理：对任意 x ∈ B，用常值好实数名 `σ_x` 与 `ZFC.dependent_choice_l` 直接构造
`U_pos` 或 `U_neg` 的真实分支，配合正向可靠性一次闭合双向 `proj_pos` 与 `proj_neg`！ -/
theoremₛ ub_ground_cover_l (hZFC : M.Models ZFC)
    {C R_C z_C ω B P_nice S_ch Γ Y F W_pos W_neg V_avoid U_pos U_neg p₀ x : M.Domain}
    (hw : M.IsOmega ω) (baire : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (hp₀C : M.mem p₀ C) (hp₀z : p₀ ≠ z_C)
    (hP_nice : ∀ σ, M.mem σ P_nice ↔ Nice_real0_d C R_C z_C ω σ)
    (hSch : ∀ t, M.mem t S_ch ↔ Ch_stem_d C R_C z_C ω t)
    (pairΓ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Γ P_nice S_ch)
    (pairY : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω Γ)
    (spaceF : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω Y F)
    (hU_pos : ∀ u, M.mem u U_pos ↔ M.mem u F ∧ Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_pos V_avoid u)
    (hU_neg : ∀ u, M.mem u U_neg ↔ M.mem u F ∧ Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_neg V_avoid u)
    (hroot_dense : Ub_root_dense_d C R_C z_C ω P_nice S_ch Γ W_pos W_neg)
    (hroot_mono : Ub_root_mono_d P_nice S_ch Γ W_pos W_neg)
    (hstep_dense : Ub_step_dense_d C R_C z_C ω P_nice S_ch Γ V_avoid)
    (hxB : M.mem x B) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω Y F U_pos x ∨
    Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω Y F U_neg x := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have fx := (baire.2 x).mp hxB
  obtain ⟨P_ω, hP_ω⟩ := KP.kprod_exists_l hKP ω ω
  obtain ⟨P_raw, hP_raw⟩ := KP.kprod_exists_l hKP P_ω C
  letₛ σ_x := ⟪w ∈ P_raw | ∃ u ∈ P_ω, ∃ n ∈ ω, ∃ m ∈ ω, ∃ q ∈ C,
    q ≠ z_C ∧ kpair0_sat_l(u, n, m) ∧ kpair0_sat_l(w, u, q) ∧ rd_entry0_sat_l(n, m, x)⟫
  have hmem_σx {n m q} (hn : M.mem n ω) (hm : M.mem m ω) (hqC : M.mem q C) :
      Nice_mem0_d σ_x n m q ↔ q ≠ z_C ∧ M.PairMember I n m x := by
    rw [nice_mem0_iff_l]
    constructor
    · rintro ⟨u, hunm, w, hwuq, hwσ⟩
      obtain ⟨_, u', _, n', _, m', _, q', _, hq'z, hu', hw', hnm'⟩ := (hσ_x w).mp hwσ
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hwuq hw'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hunm hu'
      exact ⟨hq'z, hnm'⟩
    · rintro ⟨hqz, hnmx⟩
      obtain ⟨u, hunm⟩ := I.total n m
      have huP : M.mem u P_ω := (hP_ω u).mpr ⟨n, hn, m, hm, hunm⟩
      obtain ⟨w, hwuq⟩ := I.total u q
      exact ⟨u, hunm, w, hwuq, (hσ_x w).mpr
        ⟨(hP_raw w).mpr ⟨u, huP, q, hqC, hwuq⟩, u, huP, n, hn, m, hm, q, hqC, hqz, hunm, hwuq, hnmx⟩⟩
  have hσ_nice : Nice_real0_d C R_C z_C ω σ_x := by
    refine ⟨fun w hw => ?_, fun n hn m₁ hm₁ m₂ hm₂ q₁ hq₁ q₂ hq₂ h₁ h₂ _ => ?_, fun n hn p hpC hpz => ?_⟩
    · obtain ⟨_, u, _, n, hn, m, hm, q, hqC, hqz, hunm, hwuq, _⟩ := (hσ_x w).mp hw
      obtain ⟨a, haw, hua⟩ := (kpair_union_l M hwuq u).mpr (Or.inl rfl)
      exact ⟨a, haw, u, hua, n, hn, m, hm, q, hqC, hqz, hunm, hwuq⟩
    · exact fx.1.2 n m₁ m₂ ((hmem_σx hn hm₁ hq₁).mp h₁).2 ((hmem_σx hn hm₂ hq₂).mp h₂).2
    · obtain ⟨m, hm, hnmx⟩ := fx.2.2 n hn
      exact ⟨p, hpC, m, hm, below0_refl_l hpC hpz, (hmem_σx hn hm hpC).mpr ⟨hpz, hnmx⟩⟩
  have hσP : M.mem σ_x P_nice := (hP_nice σ_x).mpr hσ_nice
  obtain ⟨t_pre, ht_preS, γ_pre, hγ_preΓ, q_pre, hq_preC, hγ_pre, hlast_pre, _, hside_pre⟩ :=
    hroot_dense σ_x hσP p₀ hp₀C hp₀z
  have hq_prez : q_pre ≠ z_C := by
    obtain ⟨q', _, hq'z, hlast'⟩ := ch_stem_last_l ((hSch t_pre).mp ht_preS)
    exact last0_unique_l hKP hw hlast_pre hlast' ▸ hq'z
  obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
  obtain ⟨t₀, ht₀S, γ₀, hγ₀Γ, q₀, hq₀C, r₀, hr₀C, s₀, hs₀ω,
    ht_pre_sub, _, hγ₀, havoid₀, hlast₀, _, hq₀r₀, hmem₀⟩ :=
    hstep_dense σ_x hσP t_pre ht_preS q_pre hq_preC hlast_pre z₀ hz₀ω q_pre hq_preC (below0_refl_l hq_preC hq_prez)
  have hmono₀ := hroot_mono σ_x hσP t_pre ht_preS t₀ ht₀S γ_pre hγ_preΓ γ₀ hγ₀Γ hγ_pre hγ₀ ht_pre_sub
  have hside₀ : M.mem γ₀ W_pos ∨ M.mem γ₀ W_neg := hside_pre.imp hmono₀.1 hmono₀.2
  obtain ⟨P_Yω, hP_Yω⟩ := KP.kprod_exists_l hKP Y ω
  letₛ W_st := ⟪w ∈ P_Yω | ∃ y ∈ Y, ∃ k ∈ ω, ∃ s ∈ ω, ∃ t ∈ S_ch, ∃ γ ∈ Γ, ∃ q ∈ C, ∃ r ∈ C,
    kpair_sat_l(w, y, k) ∧ kpair0_sat_l(y, s, γ) ∧ kpair0_sat_l(γ, σ_x, t) ∧
    rd_entry0_sat_l(γ, k, V_avoid) ∧ Last0_d(ω, C, t, q) ∧
    Below0_d(C, R_C, z_C, q, r) ∧ Nice_mem0_d(σ_x, k, s, r)⟫
  obtain ⟨y₀, hy₀⟩ := I.total s₀ γ₀
  have hy₀Y : M.mem y₀ Y := (pairY y₀).mpr ⟨s₀, hs₀ω, γ₀, hγ₀Γ, hy₀⟩
  obtain ⟨w₀, hw₀⟩ := I.total y₀ z₀
  have hw₀W : M.mem w₀ W_st := (hW_st w₀).mpr
    ⟨(hP_Yω w₀).mpr ⟨y₀, hy₀Y, z₀, hz₀ω, hw₀⟩,
     y₀, hy₀Y, z₀, hz₀ω, s₀, hs₀ω, t₀, ht₀S, γ₀, hγ₀Γ, q₀, hq₀C, r₀, hr₀C,
     hw₀, hy₀, hγ₀, havoid₀, hlast₀, hq₀r₀, hmem₀⟩
  let ρ₁ : Env M 1 := ⟨fun _ => σ_x, fun _ => σ_x⟩
  let φ_st : BinarySchema 1 := { code := closedₛ ub_pair_step_m (.bound 2) (.bound 1) .newest }
  have hφ_st w₁ w₂ : φ_st.denote ρ₁ w₁ w₂ ↔ Ub_pair_step_d σ_x w₁ w₂ :=
    readₛ ub_pair_step_sat_l hZF.1 ((ρ₁.push w₁).push w₂) (.bound 2) (.bound 1) .newest
  obtain ⟨R_dc, _, hr_dc⟩ := ZF.exists_setRelationOn_of_denote hZF I φ_st ρ₁ W_st
  obtain ⟨g, hg_fn, hgz, hgs⟩ := ZFC.dependent_choice_l I hZFC hw hw₀W (fun w₁ hw₁ => by
    obtain ⟨_, y₁, _, k₁, hk₁ω, s₁, _, t₁, ht₁S, γ₁, _, q₁, hq₁C, _, _,
      hw₁_p, hy₁_p, hγ₁_p, _, hlast₁, hq₁r₁, _⟩ := (hW_st w₁).mp hw₁
    obtain ⟨k₂, hk₂s, hk₂ω⟩ := hw.1.2 k₁ hk₁ω
    obtain ⟨t₂, ht₂S, γ₂, hγ₂Γ, q₂, hq₂C, r₂, hr₂C, s₂, hs₂ω,
      hsub₁₂, hnsub₁₂, hγ₂_p, havoid₂, hlast₂, _, hq₂r₂, hmem₂⟩ :=
      hstep_dense σ_x hσP t₁ ht₁S q₁ hq₁C hlast₁ k₂ hk₂ω q₁ hq₁C (below0_refl_l hq₁C hq₁r₁.2.2.1)
    obtain ⟨y₂, hy₂_p⟩ := I.total s₂ γ₂
    have hy₂Y : M.mem y₂ Y := (pairY y₂).mpr ⟨s₂, hs₂ω, γ₂, hγ₂Γ, hy₂_p⟩
    obtain ⟨w₂, hw₂_p⟩ := I.total y₂ k₂
    have hw₂W : M.mem w₂ W_st := (hW_st w₂).mpr
      ⟨(hP_Yω w₂).mpr ⟨y₂, hy₂Y, k₂, hk₂ω, hw₂_p⟩,
       y₂, hy₂Y, k₂, hk₂ω, s₂, hs₂ω, t₂, ht₂S, γ₂, hγ₂Γ, q₂, hq₂C, r₂, hr₂C,
       hw₂_p, hy₂_p, hγ₂_p, havoid₂, hlast₂, hq₂r₂, hmem₂⟩
    exact ⟨w₂, hw₂W, (hr_dc w₁ w₂).mpr ⟨hw₁, hw₂W, (hφ_st w₁ w₂).mpr
      ⟨y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂, hw₁_p, hw₂_p, hk₂s,
       hγ₁_p, hy₁_p, hγ₂_p, hy₂_p, hsub₁₂, hnsub₁₂⟩⟩⟩)
  have hcoord : ∀ k, M.mem k ω → ∀ w, M.PairMember I k w g → ∃ y, M.mem y Y ∧ KPair_d M w y k := by
    apply hw.induction (fun k => ∀ w, M.PairMember I k w g → ∃ y, M.mem y Y ∧ KPair_d M w y k)
    · letₛ D := ⟪k ∈ ω | ∀ w, ⟨k, w⟩[_] ∈ g → ∃ y ∈ Y, kpair_sat_l(w, y, k)⟫ using I
      exact ⟨D, hD⟩
    · intro e he w hkw
      have ew : w = w₀ := hg_fn.1.2 e w w₀ hkw (hgz e he)
      have ez : z₀ = e := hZF.1.eq_of_same_members z₀ e fun u => iff_of_false (hz₀ u) (he u)
      subst ew ez
      exact ⟨y₀, hy₀Y, hw₀⟩
    · intro k hkω ih k' hsucc w' hk'w'
      obtain ⟨w, _, hkw⟩ := hg_fn.2.2 k hkω
      obtain ⟨y, _, hw_yk⟩ := ih w hkw
      obtain ⟨_, hw'W, hstep⟩ := (hr_dc w w').mp (hgs k k' w w' hsucc hkw hk'w')
      obtain ⟨y₁, k₁, y₂, k₂, _, _, _, _, _, _, hw₁, hw₂, hk₂₁, _⟩ := (hφ_st w w').mp hstep
      obtain ⟨_, rfl⟩ := kpair_injective_l M hw_yk hw₁
      have ek' : k₂ = k' := Structure.SuccessorOf.eq hZF.1 hk₂₁ hsucc
      subst ek'
      obtain ⟨_, y₂', hy₂'Y, _, _, _, _, _, _, _, _, _, _, _, _, hw₂', _⟩ := (hW_st w').mp hw'W
      obtain ⟨rfl, _⟩ := kpair_injective_l M hw₂ hw₂'
      exact ⟨y₂, hy₂'Y, hw₂⟩
  -- 用 `ZF.rel_chain_l` 把相邻严格茎包含传播到一切 j < k
  let φ_lt : BinarySchema 1 := { code := closedₛ ub_pair_lt_m (.bound 2) (.bound 1) .newest }
  have hφ_lt w₁ w₂ : φ_lt.denote ρ₁ w₁ w₂ ↔ Ub_pair_lt_d σ_x w₁ w₂ :=
    readₛ ub_pair_lt_sat_l hZF.1 ((ρ₁.push w₁).push w₂) (.bound 2) (.bound 1) .newest
  have hlt_all := ZF.rel_chain_l I hZF φ_lt ρ₁ hw hg_fn
    (fun w₁ w₂ w₃ _ _ _ h₁₂ h₂₃ => by
      obtain ⟨y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂, hw₁, hw₂, hγ₁, hy₁, hγ₂, hy₂, hsub₁₂, hnsub₁₂⟩ :=
        (hφ_lt w₁ w₂).mp h₁₂
      obtain ⟨y₂', k₂', y₃, k₃, s₂', t₂', γ₂', s₃, t₃, γ₃, hw₂', hw₃, hγ₂', hy₂', hγ₃, hy₃, hsub₂₃, hnsub₂₃⟩ :=
        (hφ_lt w₂ w₃).mp h₂₃
      obtain ⟨rfl, _⟩ := kpair_injective_l M hw₂ hw₂'
      obtain ⟨_, rfl⟩ := kpair_injective_l M hy₂ hy₂'
      obtain ⟨_, rfl⟩ := kpair_injective_l M hγ₂ hγ₂'
      exact (hφ_lt w₁ w₃).mpr ⟨y₁, k₁, y₃, k₃, s₁, t₁, γ₁, s₃, t₃, γ₃, hw₁, hw₃, hγ₁, hy₁, hγ₃, hy₃,
        fun v hv => hsub₂₃ v (hsub₁₂ v hv), fun hback => hnsub₁₂ fun v hv => hsub₂₃ v (hback v hv)⟩)
    (fun i j w₁ w₂ hij hiw₁ hjw₂ => by
      obtain ⟨y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂, hw₁, hw₂, _, hγ₁, hy₁, hγ₂, hy₂, hsub, hnsub⟩ :=
        (hφ_st w₁ w₂).mp ((hr_dc w₁ w₂).mp (hgs i j w₁ w₂ hij hiw₁ hjw₂)).2.2
      exact (hφ_lt w₁ w₂).mpr ⟨y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂, hw₁, hw₂, hγ₁, hy₁, hγ₂, hy₂, hsub, hnsub⟩)
  obtainₛ (point) q_br, fq_br, gq_br := ⟪k ∈ ω ↦ y ∈ Y | ∃ w, ⟨k, w⟩[_] ∈ g ∧ kpair_sat_l(w, y, k)⟫ using I
  case value =>
    intro k hkω
    obtain ⟨w, _, hkw⟩ := hg_fn.2.2 k hkω
    obtain ⟨y, hyY, hwyk⟩ := hcoord k hkω w hkw
    refine ⟨y, hyY, ⟨w, hkw, hwyk⟩, ?_⟩
    rintro y' ⟨w', hkw', hwy'k⟩
    have ew : w' = w := hg_fn.1.2 k w' w hkw' hkw
    subst ew
    exact (kpair_injective_l M hwy'k hwyk).1
  have hleft : M.IsLeftFunctionProjection I x q_br ω ω := by
    refine ⟨fx, fun k s => ⟨fun hks => ?_, fun ⟨y, γ, hky, hy_p⟩ => ?_⟩⟩
    · have hkω : M.mem k ω := fx.input_mem_of_pairMember hks
      obtain ⟨y, _, hky⟩ := fq_br.2.2 k hkω
      obtain ⟨_, w, hkw, hwyk⟩ := (gq_br k y).mp hky
      obtain ⟨_, y', _, k', _, s', hs'ω, t', _, γ', _, q', _, r', hr'C,
        hw', hy', _, _, _, _, hmem'⟩ := (hW_st w).mp (hg_fn.output_mem_of_pairMember hkw)
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hwyk hw'
      have es : s' = s := fx.1.2 k s' s ((hmem_σx hkω hs'ω hr'C).mp hmem').2 hks
      subst es
      exact ⟨y, γ', hky, hy'⟩
    · obtain ⟨hkω, w, hkw, hwyk⟩ := (gq_br k y).mp hky
      obtain ⟨_, y', _, k', _, s', hs'ω, _, _, γ', _, _, _, r', hr'C,
        hw', hy', _, _, _, _, hmem'⟩ := (hW_st w).mp (hg_fn.output_mem_of_pairMember hkw)
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hwyk hw'
      obtain ⟨rfl, _⟩ := kpair_injective_l M hy_p hy'
      exact ((hmem_σx hkω hs'ω hr'C).mp hmem').2
  have hnode_all {W_root : M.Domain} (hroot₀ : M.mem γ₀ W_root) :
      ∀ u, M.mem u F → M.MemberSubset u q_br →
        Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_root V_avoid u := by
    intro u huF hsub_uq
    obtain ⟨l, hlω, hu_fn⟩ := (spaceF u).mp huF
    refine ⟨l, hlω, fn0_of_function_l hKP hu_fn,
      fun k hkl y_k _ hk_u s_k _ γ_k _ σ_k _ t_k _ hy_k_p hγ_k_p => ?_⟩
    have hk_q : M.PairMember I k y_k q_br := hk_u.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, hsub_uq v hvu⟩
    obtain ⟨hkω, w_k, hkw_k, hwk_p⟩ := (gq_br k y_k).mp hk_q
    obtain ⟨_, y_k', _, k', _, s_k', _, t_k', _, γ_k', _, q_k, hq_kC, r_k, hr_kC,
      hwk_p', hy_k_p', hγ_k_p', havoid_k, hlast_k, hqr_k, hmem_k⟩ :=
      (hW_st w_k).mp (hg_fn.output_mem_of_pairMember hkw_k)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hwk_p hwk_p'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hy_k_p hy_k_p'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ_k_p hγ_k_p'
    refine ⟨fun he_k => ?_, havoid_k, ⟨q_k, hq_kC, r_k, hr_kC, hlast_k, hqr_k, hmem_k⟩,
      fun j hjk y_j _ hj_u s_j _ γ_j _ σ_j _ t_j _ hy_j_p hγ_j_p => ?_⟩
    · have ew : w_k = w₀ := hg_fn.1.2 k w_k w₀ hkw_k (hgz k he_k)
      subst ew
      obtain ⟨rfl, _⟩ := kpair_injective_l M hwk_p hw₀
      obtain ⟨_, rfl⟩ := kpair_injective_l M hy_k_p hy₀
      exact hroot₀
    · have hj_q : M.PairMember I j y_j q_br := hj_u.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, hsub_uq v hvu⟩
      obtain ⟨_, w_j, hjw_j, hwj_p⟩ := (gq_br j y_j).mp hj_q
      obtain ⟨y₁, _, y₂, _, _, t₁, γ₁, _, t₂, γ₂, hw₁, hw₂, hγ₁, hy₁, hγ₂, hy₂, hsub_jt, hnsub_jt⟩ :=
        (hφ_lt w_j w_k).mp (hlt_all j k w_j w_k hjk hjw_j hkw_k)
      obtain ⟨rfl, _⟩ := kpair_injective_l M hwj_p hw₁
      obtain ⟨rfl, _⟩ := kpair_injective_l M hwk_p hw₂
      obtain ⟨_, rfl⟩ := kpair_injective_l M hy_j_p hy₁
      obtain ⟨_, rfl⟩ := kpair_injective_l M hy_k_p hy₂
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hγ_j_p hγ₁
      obtain ⟨_, rfl⟩ := kpair_injective_l M hγ_k_p hγ₂
      exact ⟨rfl, hsub_jt, hnsub_jt⟩
  rcases hside₀ with hpos₀ | hneg₀
  · exact Or.inl ⟨q_br, fq_br, fun u huF hsub => (hU_pos u).mpr ⟨huF, hnode_all hpos₀ u huF hsub⟩, hleft⟩
  · exact Or.inr ⟨q_br, fq_br, fun u huF hsub => (hU_neg u).mpr ⟨huF, hnode_all hneg₀ u huF hsub⟩, hleft⟩

/-- 泛型扩张实数的地面好实数名提取（纯 `ZF`，100% 复用 `ValueIsomorphism.lean`，零 `Collapse/*` 依赖）。 -/
theoremₛ nice_real_of_extension_l {N : Structure.{u}} (hN : N.Models ZF)
    {C' R' z' p' ω' : N.Domain}
    (L : Cond_order_d N C' R' z') (hw : N.IsOmega ω')
    {U : N.Domain → Prop} (hU : Generic_d N C' R' z' U) (hpU : U p')
    {j : N.Domain → (extension_l N hN C' R' z' U).Domain}
    (kc : ∀ a t, Check_d N p' a t → Qval_d N C' R' z' U t (j a))
    {x : (extension_l N hN C' R' z' U).Domain}
    (fx : (extension_l N hN C' R' z' U).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (preserves_zf_l L hN hU))) x (j ω') (j ω')) :
    ∃ σ : N.Domain, Nice_real0_d C' R' z' ω' σ ∧
      ∀ n m r, N.mem n ω' → N.mem m ω' → U r → Nice_mem0_d σ n m r →
        (extension_l N hN C' R' z' U).PairMember
          (kp_pair_l (ZF.modelsKP (preserves_zf_l L hN hU))) (j n) (j m) x := by
  let hKPN := ZF.modelsKP hN
  let JN := kp_pair_l hKPN
  let E := extension_l N hN C' R' z' U
  have hEZF : E.Models ZF := preserves_zf_l L hN hU
  let IE := kp_pair_l (ZF.modelsKP hEZF)
  have hp'C := (hU.proper p' hpU).1
  have ground a : Gval_d N C' R' z' U a (j a) := (gval_check_map_l L hN hU hpU j kc a (j a)).mpr rfl
  obtain ⟨τ, _, hτx⟩ := value_name_l x
  obtain ⟨p₀, t_ω, w_ω, hp₀U, ct, cw, typed⟩ :=
    fn_name_of_value_l hN L hU hpU j ground hτx (fn0_of_function_l (ZF.modelsKP hEZF) fx)
  have hp₀C := (hU.proper p₀ hp₀U).1
  obtain ⟨p₁, hp₁U, hp₁_p', hp₁_p₀⟩ := hU.directed p' p₀ hpU hp₀U
  have hp₁ := hU.proper p₁ hp₁U
  have hp₁_bp' : Below_d N C' R' z' p₁ p' := ⟨hp₁.1, hp₁.2, hp₁_p'⟩
  have hp₁_bp₀ : Below_d N C' R' z' p₁ p₀ := ⟨hp₁.1, hp₁.2, hp₁_p₀⟩
  obtain ⟨z₀, _, hz₀ω⟩ := hw.1.1
  obtain ⟨P_ω, hP_ω⟩ := KP.kprod_exists_l hKPN ω' ω'
  obtain ⟨P_raw, hP_raw⟩ := KP.kprod_exists_l hKPN P_ω C'
  letₛ σ := ⟪w ∈ P_raw | ∃ u ∈ P_ω, ∃ n ∈ ω', ∃ m ∈ ω', ∃ q ∈ C',
    q ≠ z' ∧ kpair0_sat_l(u, n, m) ∧ kpair0_sat_l(w, u, q) ∧
    ((below_sat_l(C', R', z', q, p₁) ∧ nentry_sat_l(C', R', z', p', τ, n, m, q)) ∨
     ((¬ ∃ v, below_sat_l(C', R', z', v, q) ∧ below_sat_l(C', R', z', v, p₁)) ∧ m = z₀))⟫
  have hmem_σ {n m q} (hn : N.mem n ω') (hm : N.mem m ω') (hqC : N.mem q C') :
      Nice_mem0_d σ n m q ↔ q ≠ z' ∧
        ((Below_d N C' R' z' q p₁ ∧ Nentry_d C' R' z' p' τ n m q) ∨
         ((¬ ∃ v, Below_d N C' R' z' v q ∧ Below_d N C' R' z' v p₁) ∧ m = z₀)) := by
    rw [nice_mem0_iff_l]
    constructor
    · rintro ⟨u, hunm, w, hwuq, hwσ⟩
      obtain ⟨_, u', _, n', _, m', _, q', _, hq'z, hu', hw', hbody⟩ := (hσ w).mp hwσ
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hwuq hw'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hunm hu'
      exact ⟨hq'z, hbody⟩
    · rintro ⟨hqz, hbody⟩
      obtain ⟨u, hunm⟩ := JN.total n m
      have huP : N.mem u P_ω := (hP_ω u).mpr ⟨n, hn, m, hm, hunm⟩
      obtain ⟨w, hwuq⟩ := JN.total u q
      exact ⟨u, hunm, w, hwuq, (hσ w).mpr
        ⟨(hP_raw w).mpr ⟨u, huP, q, hqC, hwuq⟩, u, huP, n, hn, m, hm, q, hqC, hqz, hunm, hwuq, hbody⟩⟩
  refine ⟨σ, ⟨fun w hw => ?_, fun n hn m₁ hm₁ m₂ hm₂ q₁ hq₁C q₂ hq₂C h₁ h₂ hcompat => ?_,
    fun n hn p hpC hpz => ?_⟩, fun n m r hn hm hrU hmem => ?_⟩
  · obtain ⟨_, u, _, n, hn, m, hm, q, hqC, hqz, hunm, hwuq, _⟩ := (hσ w).mp hw
    obtain ⟨a, haw, hua⟩ := (kpair_union_l N hwuq u).mpr (Or.inl rfl)
    exact ⟨a, haw, u, hua, n, hn, m, hm, q, hqC, hqz, hunm, hwuq⟩
  · obtain ⟨v, _, hvq₁_0, hvq₂_0⟩ := hcompat
    obtain ⟨hq₁z, hb₁⟩ := (hmem_σ hn hm₁ hq₁C).mp h₁
    obtain ⟨hq₂z, hb₂⟩ := (hmem_σ hn hm₂ hq₂C).mp h₂
    have hvq₁ : Below_d N C' R' z' v q₁ := (below0_iff_below_l L hq₁C hq₁z).mp hvq₁_0
    have hvq₂ : Below_d N C' R' z' v q₂ := (below0_iff_below_l L hq₂C hq₂z).mp hvq₂_0
    rcases hb₁ with ⟨hq₁_p₁, s₁, t₁, cs₁, ct₁, hrel₁⟩ | ⟨hperp₁, rfl⟩ <;>
      rcases hb₂ with ⟨hq₂_p₁, s₂, t₂, cs₂, ct₂, hrel₂⟩ | ⟨hperp₂, rfl⟩
    · have es : s₂ = s₁ := check_unique_l N hN.1 (check_ind_l N hN) p' n s₂ s₁ cs₂ cs₁
      subst es
      have ns₁ := check_name_l N (check_range_l N hN) hp'C cs₁
      have nt₁ := check_name_l N (check_range_l N hN) hp'C ct₁
      have nt₂ := check_name_l N (check_range_l N hN) hp'C ct₂
      have hrel₁_v := (rel_force_regular_l L hN typed.2.2.1 ns₁ nt₁).1 q₁ v hq₁C hvq₁ hrel₁
      have hrel₂_v := (rel_force_regular_l L hN typed.2.2.1 ns₁ nt₂).1 q₂ v hq₂C hvq₂ hrel₂
      have hv_p₁ := below_trans_l L hp₁.1 hvq₁ hq₁_p₁
      have heq_t := fn_name_eq_l L hN typed hp₀C (below_trans_l L hp₀C hv_p₁ hp₁_bp₀)
        ns₁ nt₁ nt₂ hrel₁_v hrel₂_v
      exact check_force_reflect_l L hN hp'C ct₁ ct₂ (below_trans_l L hp'C hv_p₁ hp₁_bp') heq_t
    · exact (hperp₂ ⟨v, hvq₂, below_trans_l L hp₁.1 hvq₁ hq₁_p₁⟩).elim
    · exact (hperp₁ ⟨v, hvq₁, below_trans_l L hp₁.1 hvq₂ hq₂_p₁⟩).elim
    · rfl
  · classical
    by_cases hcompat : ∃ v, Below_d N C' R' z' v p ∧ Below_d N C' R' z' v p₁
    · obtain ⟨v, hvp, hvp₁⟩ := hcompat
      obtain ⟨c_n, hc_n, hcn_nm, _⟩ := zf_check_l N hN hp'C n
      have hentry : Entry_d N c_n p' t_ω :=
        (check_entry_l N hN.1 (check_ind_l N hN) (KP.exists_pair hKPN) ct c_n p').mpr ⟨rfl, n, hn, hc_n⟩
      have hvp' := below_trans_l L hp'C hvp₁ hp₁_bp'
      have hvp₀ := below_trans_l L hp₀C hvp₁ hp₁_bp₀
      have hmem_fn : Mem_force_d N C' R' z' v c_n t_ω :=
        mem_force_entry_l L hN hvp'.1 hcn_nm hp'C hentry hvp'.2.2
      obtain ⟨r, m, hrv, hm, c_m, hc_m, hrel⟩ :=
        fn_name_index_l L hN typed hp₀C hp'C cw hvp₀ hcn_nm hmem_fn
      have hrp : Below_d N C' R' z' r p := below_trans_l L hpC hrv hvp
      have hrp₁ : Below_d N C' R' z' r p₁ := below_trans_l L hp₁.1 hrv hvp₁
      exact ⟨r, hrv.1, m, hm, (below0_iff_below_l L hpC hpz).mpr hrp,
        (hmem_σ hn hm hrv.1).mpr ⟨hrv.2.1, Or.inl ⟨hrp₁, c_n, c_m, hc_n, hc_m, hrel⟩⟩⟩
    · exact ⟨p, hpC, z₀, hz₀ω, below0_refl_l hpC hpz,
        (hmem_σ hn hz₀ω hpC).mpr ⟨hpz, Or.inr ⟨hcompat, rfl⟩⟩⟩
  · have hrC := (hU.proper r hrU).1
    obtain ⟨_, hb⟩ := (hmem_σ hn hm hrC).mp hmem
    rcases hb with ⟨_, hnentry⟩ | ⟨hperp, _⟩
    · exact (nentry_truth_l hN L hU hpU hτx j kc n m).mp ⟨r, hrU, hnentry⟩
    · obtain ⟨v, hvU, hvr, hvp₁⟩ := hU.directed r p₁ hrU hp₁U
      have hv := hU.proper v hvU
      exact (hperp ⟨v, ⟨hv.1, hv.2, hvr⟩, ⟨hv.1, hv.2, hvp₁⟩⟩).elim

section ExtensionCover
variable (hZF : M.Models ZF)

/-- 可数反射 23 槽上下文：
0..7 = c₀..c₇, 8 = C, 9 = R_C, 10 = z_C, 11 = p, 12 = ω, 13 = P_nice, 14 = S_ch,
15 = Γ, 16 = Y, 17 = F, 18 = W_pos, 19 = W_neg, 20 = V_avoid, 21 = U_pos, 22 = U_neg。 -/
set_predicate Ub_cover_ctx_d / ub_cover_ctx_m (v:assign[23]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)) satisfies ub_cover_ctx_read_l :=
  ⟪Formula.satisfies_isOmega_iff(v[12]) ∧
    (∀ σ, σ ∈ v[13] ↔ Nice_real0_d(v[8], v[9], v[10], v[12], σ)) ∧
    (∀ t, t ∈ v[14] ↔ Ch_stem_d(v[8], v[9], v[10], v[12], t)) ∧
    Formula.satisfies_isCartesianProduct_iff(v[15], v[13], v[14]) ∧
    Formula.satisfies_isCartesianProduct_iff(v[16], v[12], v[15]) ∧
    Fseq_space_d(v[12], v[16], v[17]) ∧
    (∀ u, u ∈ v[21] ↔ u ∈ v[17] ∧ Ub_node0_d(v[8], v[9], v[10], v[12], v[13], v[14], v[15], v[16], v[18], v[20], u)) ∧
    (∀ u, u ∈ v[22] ↔ u ∈ v[17] ∧ Ub_node0_d(v[8], v[9], v[10], v[12], v[13], v[14], v[15], v[16], v[19], v[20], u)) ∧
    Ub_root_dense_d(v[8], v[9], v[10], v[12], v[13], v[14], v[15], v[18], v[19]) ∧
    Ub_root_mono_d(v[13], v[14], v[15], v[18], v[19]) ∧
    Ub_step_dense_d(v[8], v[9], v[10], v[12], v[13], v[14], v[15], v[20]) ∧
    check_sat_l(v[11], v[12], v[0]) ∧ check_sat_l(v[11], v[12], v[1]) ∧
    check_sat_l(v[11], v[16], v[2]) ∧ check_sat_l(v[11], v[17], v[3]) ∧
    check_sat_l(v[11], v[21], v[4]) ∧ check_sat_l(v[11], v[16], v[5]) ∧
    check_sat_l(v[11], v[17], v[6]) ∧ check_sat_l(v[11], v[22], v[7])⟫

end ExtensionCover

/-- 力迫覆盖闭合引理：经 `forces_of_countable_generics_l (Γ := ZFC)` 反射至可数模型 `N ⊨ ZFC`，
在泛型扩张 `E = N[U] ⊨ ZFC` 中结合地面预打包关系 `(A_σ, B_σ, B⁺_σ)`、`Generic_d.value_set_l`
与 `ZFC.dependent_choice_l` 证出 `Ub_force_cover_d`。 -/
theoremₛ ub_extension_cover_l (hZFC : M.Models ZFC)
    {C R_C z_C ω P_nice S_ch Γ Y F W_pos W_neg V_avoid U_pos U_neg : M.Domain}
    (O : Cond_order_d M C R_C z_C) (hw : M.IsOmega ω)
    (hP_nice : ∀ σ, M.mem σ P_nice ↔ Nice_real0_d C R_C z_C ω σ)
    (hSch : ∀ t, M.mem t S_ch ↔ Ch_stem_d C R_C z_C ω t)
    (pairΓ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Γ P_nice S_ch)
    (pairY : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω Γ)
    (spaceF : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω Y F)
    (hU_pos : ∀ u, M.mem u U_pos ↔ M.mem u F ∧ Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_pos V_avoid u)
    (hU_neg : ∀ u, M.mem u U_neg ↔ M.mem u F ∧ Ub_node0_d C R_C z_C ω P_nice S_ch Γ Y W_neg V_avoid u)
    (hroot_dense : Ub_root_dense_d C R_C z_C ω P_nice S_ch Γ W_pos W_neg)
    (hroot_mono : Ub_root_mono_d P_nice S_ch Γ W_pos W_neg)
    (hstep_dense : Ub_step_dense_d C R_C z_C ω P_nice S_ch Γ V_avoid) :
    Ub_force_cover_d C R_C z_C ω Y F U_pos U_neg := by
  let hZF := ZFC.models_zf_l hZFC
  intro p hpC hpz η_in hck
  let v : Fin 23 → M.Domain :=
    [η_in.bound 0, η_in.bound 1, η_in.bound 2, η_in.bound 3,
     η_in.bound 4, η_in.bound 5, η_in.bound 6, η_in.bound 7,
     C, R_C, z_C, p, ω, P_nice, S_ch, Γ, Y, F, W_pos, W_neg, V_avoid, U_pos, U_neg].get
  let ρ : Env M 23 := ⟨v, fun _ => C⟩
  let e_tm : Fin 8 → Term 23 := fun i => .bound ⟨i.val, by omega⟩
  have hn_nm : ∀ i : Fin 8, Name_d M C ((e_tm i).eval ρ) :=
    Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 0))
      (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 1))
        (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 2))
          (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 3))
            (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 4))
              (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 5))
                (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 6))
                  (Fin.cases (check_name_l M (check_range_l M hZF) hpC (hck 7))
                    fun i => Fin.elim0 i)))))))
  have hraw : Formula.satisfies ρ ub_cover_ctx_m :=
    (ub_cover_ctx_read_l hZF ρ).mpr
      ⟨hw, hP_nice, hSch, pairΓ, pairY, spaceF, hU_pos, hU_neg,
       hroot_dense, hroot_mono, hstep_dense,
       hck 0, hck 1, hck 2, hck 3, hck 4, hck 5, hck 6, hck 7⟩
  have hforced := forces_of_countable_generics_l (Γ := ZFC)
    td_cover0_m td_cover0_closed_l ub_cover_ctx_m ub_cover_ctx_m_freeClosed
    e_tm (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N hN hNZFC _ η L _ hp'C hp'z hctx U hU hp'U ξ hξ => ?_)
    hZF hZFC ρ O hn_nm hpC hpz hraw
  · exact (forces_env_l hZF.1 td_cover0_m td_cover0_closed_l _ η_in
      (fun i => by fin_cases i <;> rfl) p).mp hforced
  · -- 在可数模型 N ⊨ ZFC 及其泛型扩张 E = N[U] ⊨ ZFC 中构造覆盖分支
    let hKPN := ZF.modelsKP hN
    let JN := kp_pair_l hKPN
    let C' := η.bound 8; let R' := η.bound 9; let z' := η.bound 10; let p' := η.bound 11
    let ω' := η.bound 12; let P_nice' := η.bound 13; let S_ch' := η.bound 14
    let Γ' := η.bound 15; let Y' := η.bound 16; let F' := η.bound 17
    let W_pos' := η.bound 18; let W_neg' := η.bound 19; let V_avoid' := η.bound 20
    let U_pos' := η.bound 21; let U_neg' := η.bound 22
    obtain ⟨hw', hP_nice', hSch', pairΓ', pairY', spaceF', hU_pos', hU_neg',
      hroot_d', hroot_m', hstep_d',
      ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7⟩ := (ub_cover_ctx_read_l hN η).mp hctx
    let E := extension_l N hN C' R' z' U
    have hEZFC : E.Models ZFC := preserves_zfc_l L hNZFC hU
    have hEZF : E.Models ZF := ZFC.models_zf_l hEZFC
    let hKPE := ZF.modelsKP hEZF
    let IE := kp_pair_l hKPE
    obtain ⟨j, kc, kf, ki⟩ := check_map_l L hN hU hp'U
    have ground a : Gval_d N C' R' z' U a (j a) := (gval_check_map_l L hN hU hp'U j kc a (j a)).mpr rfl
    have e0 : ξ.bound 0 = j ω' := qval_unique_l (hξ 0) (kc ω' (η.bound 0) ck0)
    have e1 : ξ.bound 1 = j ω' := qval_unique_l (hξ 1) (kc ω' (η.bound 1) ck1)
    have e2 : ξ.bound 2 = j Y' := qval_unique_l (hξ 2) (kc Y' (η.bound 2) ck2)
    have e3 : ξ.bound 3 = j F' := qval_unique_l (hξ 3) (kc F' (η.bound 3) ck3)
    have e4 : ξ.bound 4 = j U_pos' := qval_unique_l (hξ 4) (kc U_pos' (η.bound 4) ck4)
    have e5 : ξ.bound 5 = j Y' := qval_unique_l (hξ 5) (kc Y' (η.bound 5) ck5)
    have e6 : ξ.bound 6 = j F' := qval_unique_l (hξ 6) (kc F' (η.bound 6) ck6)
    have e7 : ξ.bound 7 = j U_neg' := qval_unique_l (hξ 7) (kc U_neg' (η.bound 7) ck7)
    refine (td_cover_sat_l IE hEZF.1 ξ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr ?_
    simp only [Definitional.Term.eval, e0, e1, e2, e3, e4, e5, e6, e7]
    intro x fx
    have hwE : E.IsOmega (j ω') := image_omega_kp_l j ki kf hN hKPE hw'
    have spaceFE : Fseq_space_d IE (j ω') (j Y') (j F') := image_fseq_l hN hEZF j ki kf hw' hwE spaceF'
    -- 1. 提取地面好实数名 σ ∈ P_nice'
    obtain ⟨σ, hσ_nice, hσ_agree⟩ := nice_real_of_extension_l hN L hw' hU hp'U kc fx
    have hσP' : N.mem σ P_nice' := (hP_nice' σ).mpr hσ_nice
    -- 2. 用 U.meets 在 N 中命中正/负根初茎与第 0 步决定茎
    letₛ D_root := ⟪q ∈ C' | ∃ t_pre ∈ S_ch', ∃ γ_pre ∈ Γ',
      kpair0_sat_l(γ_pre, σ, t_pre) ∧ Last0_d(ω', C', t_pre, q) ∧ (γ_pre ∈ W_pos' ∨ γ_pre ∈ W_neg')⟫
    have hD_root_dense : Dense_d N C' R' z' (fun q => N.mem q D_root) p' := by
      intro p₀ hp₀
      obtain ⟨t_pre, ht_preS, γ_pre, hγ_preΓ, q, hqC, hγ_pre, hlast, hqp₀, hside⟩ :=
        hroot_d' σ hσP' p₀ hp₀.1 hp₀.2.1
      exact ⟨q, (below0_iff_below_l L hp₀.1 hp₀.2.1).mp hqp₀,
        (hD_root q).mpr ⟨hqC, t_pre, ht_preS, γ_pre, hγ_preΓ, hγ_pre, hlast, hside⟩⟩
    obtain ⟨q_pre, hq_preU, hq_preD⟩ := hU.meets p' hp'U D_root hD_root_dense
    obtain ⟨hq_preC, t_pre, ht_preS, γ_pre, hγ_preΓ, hγ_pre, hlast_pre, hside_pre⟩ := (hD_root q_pre).mp hq_preD
    obtain ⟨z₀, hz₀, hz₀ω⟩ := hw'.1.1
    letₛ D_zero := ⟪q₀ ∈ C' | ∃ t₀ ∈ S_ch', ∃ γ₀ ∈ Γ', ∃ r₀ ∈ C', ∃ s₀ ∈ ω',
      t_pre ⊆ t₀ ∧ kpair0_sat_l(γ₀, σ, t₀) ∧ rd_entry0_sat_l(γ₀, z₀, V_avoid') ∧
      Last0_d(ω', C', t₀, q₀) ∧ Below0_d(C', R', z', q₀, r₀) ∧ Nice_mem0_d(σ, z₀, s₀, r₀)⟫
    have hD_zero_dense : Dense_d N C' R' z' (fun q₀ => N.mem q₀ D_zero) q_pre := by
      intro p₀ hp₀
      have hp₀_b0 : Below0_d C' R' z' p₀ q_pre :=
        (below0_iff_below_l L hq_preC (hU.proper q_pre hq_preU).2).mpr hp₀
      obtain ⟨t₀, ht₀S, γ₀, hγ₀Γ, q₀, hq₀C, r₀, hr₀C, s₀, hs₀ω,
        hsub, _, hγ₀, havoid₀, hlast₀, hq₀p₀, hq₀r₀, hmem₀⟩ :=
        hstep_d' σ hσP' t_pre ht_preS q_pre hq_preC hlast_pre z₀ hz₀ω p₀ hp₀.1 hp₀_b0
      exact ⟨q₀, (below0_iff_below_l L hp₀.1 hp₀.2.1).mp hq₀p₀,
        (hD_zero q₀).mpr ⟨hq₀C, t₀, ht₀S, γ₀, hγ₀Γ, r₀, hr₀C, s₀, hs₀ω,
          hsub, hγ₀, havoid₀, hlast₀, hq₀r₀, hmem₀⟩⟩
    obtain ⟨q₀, hq₀U, hq₀D⟩ := hU.meets q_pre hq_preU D_zero hD_zero_dense
    obtain ⟨hq₀C, t₀, ht₀S, γ₀, hγ₀Γ, r₀, hr₀C, s₀, hs₀ω,
      ht_pre_sub, hγ₀, havoid₀, hlast₀, hq₀r₀, hmem₀⟩ := (hD_zero q₀).mp hq₀D
    have hmono₀ := hroot_m' σ hσP' t_pre ht_preS t₀ ht₀S γ_pre hγ_preΓ γ₀ hγ₀Γ hγ_pre hγ₀ ht_pre_sub
    have hside₀ : N.mem γ₀ W_pos' ∨ N.mem γ₀ W_neg' := hside_pre.imp hmono₀.1 hmono₀.2
    -- 3. 在 N 中预打包合法状态表 A_σ、单步转移表 B_σ 与严格茎序表 B⁺_σ，推入 E = N[U]
    obtain ⟨P_Yω, hP_Yω⟩ := KP.kprod_exists_l hKPN Y' ω'
    obtain ⟨P_A, hP_A⟩ := KP.kprod_exists_l hKPN P_Yω C'
    letₛ A_σ := ⟪a ∈ P_A | ∃ w ∈ P_Yω, ∃ q ∈ C', ∃ y ∈ Y', ∃ k ∈ ω', ∃ s ∈ ω', ∃ t ∈ S_ch', ∃ γ ∈ Γ', ∃ r ∈ C',
      kpair0_sat_l(a, w, q) ∧ kpair0_sat_l(w, y, k) ∧ kpair0_sat_l(y, s, γ) ∧ kpair0_sat_l(γ, σ, t) ∧
      rd_entry0_sat_l(γ, k, V_avoid') ∧ Last0_d(ω', C', t, q) ∧
      Below0_d(C', R', z', q, r) ∧ Nice_mem0_d(σ, k, s, r)⟫
    obtain ⟨P_BB, hP_BB⟩ := KP.kprod_exists_l hKPN P_Yω P_Yω
    letₛ B_σ := ⟪b ∈ P_BB | ∃ w₁ ∈ P_Yω, ∃ w₂ ∈ P_Yω, kpair0_sat_l(b, w₁, w₂) ∧ Ub_pair_step_d(σ, w₁, w₂)⟫
    letₛ B_lt := ⟪b ∈ P_BB | ∃ w₁ ∈ P_Yω, ∃ w₂ ∈ P_Yω, kpair0_sat_l(b, w₁, w₂) ∧ Ub_pair_lt_d(σ, w₁, w₂)⟫
    obtain ⟨G_set, hG_mem, _⟩ := hU.value_set_l hN L j ground
    letₛ X_dc := ⟪w' ∈ (j P_Yω) | ∃ q' ∈ G_set, rd_entry0_sat_l(w', q', (j A_σ))⟫
    have entryN {a b F_rel : N.Domain} : Entry_d N a b F_rel ↔ Entry_d E (j a) (j b) (j F_rel) :=
      image_entry_iff_l j ki kf (KP.exists_pair hKPN) hEZF.1 a b F_rel
    obtain ⟨y₀, hy₀⟩ := JN.total s₀ γ₀
    have hy₀Y : N.mem y₀ Y' := (pairY' y₀).mpr ⟨s₀, hs₀ω, γ₀, hγ₀Γ, hy₀⟩
    obtain ⟨w₀, hw₀⟩ := JN.total y₀ z₀
    have hw₀P : N.mem w₀ P_Yω := (hP_Yω w₀).mpr ⟨y₀, hy₀Y, z₀, hz₀ω, hw₀⟩
    obtain ⟨a₀, ha₀⟩ := JN.total w₀ q₀
    have ha₀A : N.mem a₀ A_σ := (hA_σ a₀).mpr
      ⟨(hP_A a₀).mpr ⟨w₀, hw₀P, q₀, hq₀C, ha₀⟩,
       w₀, hw₀P, q₀, hq₀C, y₀, hy₀Y, z₀, hz₀ω, s₀, hs₀ω, t₀, ht₀S, γ₀, hγ₀Γ, r₀, hr₀C,
       ha₀, hw₀, hy₀, hγ₀, havoid₀, hlast₀, hq₀r₀, hmem₀⟩
    have hw₀_dc : E.mem (j w₀) X_dc := (hX_dc (j w₀)).mpr
      ⟨(image_member_l j ki kf).mpr hw₀P, j q₀, (hG_mem (j q₀)).mpr ⟨q₀, hq₀U, rfl⟩,
       entryN.mp ⟨a₀, ha₀, ha₀A⟩⟩
    let ρE : Env E 1 := ⟨fun _ => j B_σ, fun _ => j B_σ⟩
    let φE : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
    have hφE u₁ u₂ : φE.denote ρE u₁ u₂ ↔ Rd_entry_d u₁ u₂ (j B_σ) :=
      readₛ rd_entry0_sat_l hEZF.1 ((ρE.push u₁).push u₂) (.bound 1) .newest (.bound 2)
    obtain ⟨R_dc, _, hr_dc⟩ := ZF.exists_setRelationOn_of_denote hEZF IE φE ρE X_dc
    obtain ⟨g_dc, hg_fn, hgz, hgs⟩ := ZFC.dependent_choice_l IE hEZFC hwE hw₀_dc (fun w₁' hw₁' => by
      obtain ⟨hw₁'P, q₁', hq₁'G, ha₁'⟩ := (hX_dc w₁').mp hw₁'
      obtain ⟨w₁, hw₁P, rfl⟩ := (kf P_Yω w₁').mp hw₁'P
      obtain ⟨q₁, hq₁U, rfl⟩ := (hG_mem q₁').mp hq₁'G
      obtain ⟨a₁, ha₁_p, ha₁A⟩ := entryN.mpr ha₁'
      obtain ⟨_, w₁₀, _, q₁₀, hq₁C, y₁, _, k₁, hk₁ω, s₁, _, t₁, ht₁S, γ₁, _, _, _,
        ha₁_p', hw₁_p, hy₁_p, hγ₁_p, _, hlast₁, _, _⟩ := (hA_σ a₁).mp ha₁A
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N ha₁_p ha₁_p'
      obtain ⟨k₂, hk₂s, hk₂ω⟩ := hw'.1.2 k₁ hk₁ω
      letₛ D_step := ⟪q₂ ∈ C' | ∃ t₂ ∈ S_ch', ∃ γ₂ ∈ Γ', ∃ r₂ ∈ C', ∃ s₂ ∈ ω',
        t₁ ⊆ t₂ ∧ ¬ (t₂ ⊆ t₁) ∧ kpair0_sat_l(γ₂, σ, t₂) ∧ rd_entry0_sat_l(γ₂, k₂, V_avoid') ∧
        Last0_d(ω', C', t₂, q₂) ∧ Below0_d(C', R', z', q₂, r₂) ∧ Nice_mem0_d(σ, k₂, s₂, r₂)⟫
      have hD_step_dense : Dense_d N C' R' z' (fun q₂ => N.mem q₂ D_step) q₁ := by
        intro p₀ hp₀
        have hp₀_b0 : Below0_d C' R' z' p₀ q₁ :=
          (below0_iff_below_l L hq₁C (hU.proper q₁ hq₁U).2).mpr hp₀
        obtain ⟨t₂, ht₂S, γ₂, hγ₂Γ, q₂, hq₂C, r₂, hr₂C, s₂, hs₂ω,
          hsub, hnsub, hγ₂, havoid₂, hlast₂, hq₂p₀, hq₂r₂, hmem₂⟩ :=
          hstep_d' σ hσP' t₁ ht₁S q₁ hq₁C hlast₁ k₂ hk₂ω p₀ hp₀.1 hp₀_b0
        exact ⟨q₂, (below0_iff_below_l L hp₀.1 hp₀.2.1).mp hq₂p₀,
          (hD_step q₂).mpr ⟨hq₂C, t₂, ht₂S, γ₂, hγ₂Γ, r₂, hr₂C, s₂, hs₂ω,
            hsub, hnsub, hγ₂, havoid₂, hlast₂, hq₂r₂, hmem₂⟩⟩
      obtain ⟨q₂, hq₂U, hq₂D⟩ := hU.meets q₁ hq₁U D_step hD_step_dense
      obtain ⟨hq₂C, t₂, ht₂S, γ₂, hγ₂Γ, r₂, hr₂C, s₂, hs₂ω,
        hsub₁₂, hnsub₁₂, hγ₂_p, havoid₂, hlast₂, hq₂r₂, hmem₂⟩ := (hD_step q₂).mp hq₂D
      obtain ⟨y₂, hy₂_p⟩ := JN.total s₂ γ₂
      have hy₂Y : N.mem y₂ Y' := (pairY' y₂).mpr ⟨s₂, hs₂ω, γ₂, hγ₂Γ, hy₂_p⟩
      obtain ⟨w₂, hw₂_p⟩ := JN.total y₂ k₂
      have hw₂P : N.mem w₂ P_Yω := (hP_Yω w₂).mpr ⟨y₂, hy₂Y, k₂, hk₂ω, hw₂_p⟩
      obtain ⟨a₂, ha₂_p⟩ := JN.total w₂ q₂
      have ha₂A : N.mem a₂ A_σ := (hA_σ a₂).mpr
        ⟨(hP_A a₂).mpr ⟨w₂, hw₂P, q₂, hq₂C, ha₂_p⟩,
         w₂, hw₂P, q₂, hq₂C, y₂, hy₂Y, k₂, hk₂ω, s₂, hs₂ω, t₂, ht₂S, γ₂, hγ₂Γ, r₂, hr₂C,
         ha₂_p, hw₂_p, hy₂_p, hγ₂_p, havoid₂, hlast₂, hq₂r₂, hmem₂⟩
      obtain ⟨b₁₂, hb₁₂_p⟩ := JN.total w₁ w₂
      have hb₁₂B : N.mem b₁₂ B_σ := (hB_σ b₁₂).mpr
        ⟨(hP_BB b₁₂).mpr ⟨w₁, hw₁P, w₂, hw₂P, hb₁₂_p⟩,
         w₁, hw₁P, w₂, hw₂P, hb₁₂_p,
         y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂, hw₁_p, hw₂_p, hk₂s,
         hγ₁_p, hy₁_p, hγ₂_p, hy₂_p, hsub₁₂, hnsub₁₂⟩
      have hw₂_dc : E.mem (j w₂) X_dc := (hX_dc (j w₂)).mpr
        ⟨(image_member_l j ki kf).mpr hw₂P, j q₂, (hG_mem (j q₂)).mpr ⟨q₂, hq₂U, rfl⟩,
         entryN.mp ⟨a₂, ha₂_p, ha₂A⟩⟩
      exact ⟨j w₂, hw₂_dc, (hr_dc (j w₁) (j w₂)).mpr
        ⟨hw₁', hw₂_dc, (hφE (j w₁) (j w₂)).mpr (entryN.mp ⟨b₁₂, hb₁₂_p, hb₁₂B⟩)⟩⟩)
    -- 4. 在 E 中核验坐标同步、链传递性与树分支投影
    have hcoordE : ∀ k', E.mem k' (j ω') → ∀ w', E.PairMember IE k' w' g_dc →
        ∃ y', E.mem y' (j Y') ∧ KPair_d E w' y' k' := by
      apply hwE.induction (fun k' => ∀ w', E.PairMember IE k' w' g_dc →
        ∃ y', E.mem y' (j Y') ∧ KPair_d E w' y' k')
      · letₛ D := ⟪k' ∈ (j ω') | ∀ w', ⟨k', w'⟩[_] ∈ g_dc → ∃ y' ∈ (j Y'), kpair_sat_l(w', y', k')⟫ using IE
        exact ⟨D, hD⟩
      · intro e' he' w' hk'w'
        have ew : w' = j w₀ := hg_fn.1.2 e' w' (j w₀) hk'w' (hgz e' he')
        have ez : j z₀ = e' := hEZF.1.eq_of_same_members (j z₀) e' fun u =>
          iff_of_false (fun hu => ((kf z₀ u).mp hu).elim fun c ⟨hc, _⟩ => hz₀ c hc) (he' u)
        subst ew ez
        exact ⟨j y₀, (image_member_l j ki kf).mpr hy₀Y, image_kpair_l j kf hw₀⟩
      · intro k' hk'ω ih k'' hsucc w'' hk''w''
        obtain ⟨w', _, hk'w'⟩ := hg_fn.2.2 k' hk'ω
        obtain ⟨y', _, hw'_p⟩ := ih w' hk'w'
        have hstepE := (hφE w' w'').mp ((hr_dc w' w'').mp (hgs k' k'' w' w'' hsucc hk'w' hk''w'')).2.2
        obtain ⟨w₁, hw₁P, rfl⟩ := (kf P_Yω w').mp ((hX_dc w').mp (hg_fn.output_mem_of_pairMember hk'w')).1
        obtain ⟨w₂, hw₂P, rfl⟩ := (kf P_Yω w'').mp ((hX_dc w'').mp (hg_fn.output_mem_of_pairMember hk''w'')).1
        obtain ⟨b, hb_p, hbB⟩ := entryN.mpr hstepE
        obtain ⟨_, w₁₀, _, w₂₀, _, hb_p', y₁, k₁, y₂, k₂, _, _, _, _, _, _,
          hw₁_p, hw₂_p, hk₂₁, _⟩ := (hB_σ b).mp hbB
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hb_p hb_p'
        obtain ⟨_, hk₁'⟩ := kpair_injective_l E hw'_p (image_kpair_l j kf hw₁_p)
        subst hk₁'
        have ek'' : j k₂ = k'' := Structure.SuccessorOf.eq hEZF.1
          (image_successor_l (hEN := hEZF.1) j ki kf hN.1 hk₂₁) hsucc
        subst ek''
        obtain ⟨y₂', hy₂'Y, k₂', _, hw₂_p'⟩ := (hP_Yω w₂).mp hw₂P
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hw₂_p hw₂_p'
        exact ⟨j y₂, (image_member_l j ki kf).mpr hy₂'Y, image_kpair_l j kf hw₂_p⟩
    let ρ_lt : Env E 1 := ⟨fun _ => j B_lt, fun _ => j B_lt⟩
    let φ_ltE : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
    have hφ_ltE u₁ u₂ : φ_ltE.denote ρ_lt u₁ u₂ ↔ Rd_entry_d u₁ u₂ (j B_lt) :=
      readₛ rd_entry0_sat_l hEZF.1 ((ρ_lt.push u₁).push u₂) (.bound 1) .newest (.bound 2)
    have hlt_allE := ZF.rel_chain_l IE hEZF φ_ltE ρ_lt hwE hg_fn
      (fun u₁ u₂ u₃ hu₁ hu₂ hu₃ h₁₂ h₂₃ => by
        obtain ⟨w₁, hw₁P, rfl⟩ := (kf P_Yω u₁).mp ((hX_dc u₁).mp hu₁).1
        obtain ⟨w₂, _, rfl⟩ := (kf P_Yω u₂).mp ((hX_dc u₂).mp hu₂).1
        obtain ⟨w₃, hw₃P, rfl⟩ := (kf P_Yω u₃).mp ((hX_dc u₃).mp hu₃).1
        obtain ⟨b₁₂, hb₁₂_p, hb₁₂B⟩ := entryN.mpr ((hφ_ltE (j w₁) (j w₂)).mp h₁₂)
        obtain ⟨b₂₃, hb₂₃_p, hb₂₃B⟩ := entryN.mpr ((hφ_ltE (j w₂) (j w₃)).mp h₂₃)
        obtain ⟨_, _, _, _, _, hb₁₂_p', y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂,
          hw₁_p, hw₂_p, hγ₁, hy₁, hγ₂, hy₂, hsub₁₂, hnsub₁₂⟩ := (hB_lt b₁₂).mp hb₁₂B
        obtain ⟨_, _, _, _, _, hb₂₃_p', y₂', k₂', y₃, k₃, s₂', t₂', γ₂', s₃, t₃, γ₃,
          hw₂_p', hw₃_p, hγ₂', hy₂', hγ₃, hy₃, hsub₂₃, hnsub₂₃⟩ := (hB_lt b₂₃).mp hb₂₃B
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hb₁₂_p hb₁₂_p'
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hb₂₃_p hb₂₃_p'
        obtain ⟨rfl, _⟩ := kpair_injective_l N hw₂_p hw₂_p'
        obtain ⟨_, rfl⟩ := kpair_injective_l N hy₂ hy₂'
        obtain ⟨_, rfl⟩ := kpair_injective_l N hγ₂ hγ₂'
        obtain ⟨b₁₃, hb₁₃_p⟩ := JN.total w₁ w₃
        have hb₁₃B : N.mem b₁₃ B_lt := (hB_lt b₁₃).mpr
          ⟨(hP_BB b₁₃).mpr ⟨w₁, hw₁P, w₃, hw₃P, hb₁₃_p⟩,
           w₁, hw₁P, w₃, hw₃P, hb₁₃_p,
           y₁, k₁, y₃, k₃, s₁, t₁, γ₁, s₃, t₃, γ₃, hw₁_p, hw₃_p, hγ₁, hy₁, hγ₃, hy₃,
           fun v hv => hsub₂₃ v (hsub₁₂ v hv), fun hback => hnsub₁₂ fun v hv => hsub₂₃ v (hback v hv)⟩
        exact (hφ_ltE (j w₁) (j w₃)).mpr (entryN.mp ⟨b₁₃, hb₁₃_p, hb₁₃B⟩))
      (fun i' j' u₁ u₂ hij hi' hj' => by
        have hstepE := (hφE u₁ u₂).mp ((hr_dc u₁ u₂).mp (hgs i' j' u₁ u₂ hij hi' hj')).2.2
        obtain ⟨w₁, hw₁P, rfl⟩ := (kf P_Yω u₁).mp ((hX_dc u₁).mp (hg_fn.output_mem_of_pairMember hi')).1
        obtain ⟨w₂, hw₂P, rfl⟩ := (kf P_Yω u₂).mp ((hX_dc u₂).mp (hg_fn.output_mem_of_pairMember hj')).1
        obtain ⟨b, hb_p, hbB⟩ := entryN.mpr hstepE
        obtain ⟨_, _, _, _, _, hb_p', y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂,
          hw₁_p, hw₂_p, _, hγ₁, hy₁, hγ₂, hy₂, hsub, hnsub⟩ := (hB_σ b).mp hbB
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hb_p hb_p'
        have hb_lt : N.mem b B_lt := (hB_lt b).mpr
          ⟨(hP_BB b).mpr ⟨w₁, hw₁P, w₂, hw₂P, hb_p⟩,
           w₁, hw₁P, w₂, hw₂P, hb_p,
           y₁, k₁, y₂, k₂, s₁, t₁, γ₁, s₂, t₂, γ₂, hw₁_p, hw₂_p, hγ₁, hy₁, hγ₂, hy₂, hsub, hnsub⟩
        exact (hφ_ltE (j w₁) (j w₂)).mpr (entryN.mp ⟨b, hb_p, hb_lt⟩))
    obtainₛ (point) q_br, fq_br, gq_br := ⟪k' ∈ (j ω') ↦ y' ∈ (j Y') |
      ∃ w', ⟨k', w'⟩[_] ∈ g_dc ∧ kpair_sat_l(w', y', k')⟫ using IE
    case value =>
      intro k' hk'ω
      obtain ⟨w', _, hk'w'⟩ := hg_fn.2.2 k' hk'ω
      obtain ⟨y', hy'Y, hw'yk⟩ := hcoordE k' hk'ω w' hk'w'
      refine ⟨y', hy'Y, ⟨w', hk'w', hw'yk⟩, ?_⟩
      rintro y'' ⟨w'', hk'w'', hw''yk⟩
      have ew : w'' = w' := hg_fn.1.2 k' w'' w' hk'w'' hk'w'
      subst ew
      exact (kpair_injective_l E hw''yk hw'yk).1
    have hleftE : E.IsLeftFunctionProjection IE x q_br (j ω') (j ω') := by
      refine ⟨fx, fun k' s' => ⟨fun hk's' => ?_, fun ⟨y', γ', hk'y', hy'_p⟩ => ?_⟩⟩
      · have hk'ω : E.mem k' (j ω') := fx.input_mem_of_pairMember hk's'
        obtain ⟨y', _, hk'y'⟩ := fq_br.2.2 k' hk'ω
        obtain ⟨_, w', hk'w', hw'yk⟩ := (gq_br k' y').mp hk'y'
        obtain ⟨hw'P, q', hq'G, ha'⟩ := (hX_dc w').mp (hg_fn.output_mem_of_pairMember hk'w')
        obtain ⟨w, _, rfl⟩ := (kf P_Yω w').mp hw'P
        obtain ⟨q, hqU, rfl⟩ := (hG_mem q').mp hq'G
        obtain ⟨a, ha_p, haA⟩ := entryN.mpr ha'
        obtain ⟨_, _, _, _, _, y, _, k, hkω, s, hsω, _, _, γ, _, r, _,
          ha_p', hw_p, hy_p, _, _, _, hqr, hmem⟩ := (hA_σ a).mp haA
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N ha_p ha_p'
        obtain ⟨rfl, rfl⟩ := kpair_injective_l E hw'yk (image_kpair_l j kf hw_p)
        have hrU : U r := hU.upward q r hqU hqr.2.1 ((below0_iff_below_l L hqr.2.1 hqr.2.2.2.1).mp hqr).2.2
        have hjks : E.PairMember IE (j k) (j s) x := hσ_agree k s r hkω hsω hrU hmem
        have es : j s = s' := fx.1.2 (j k) (j s) s' hjks hk's'
        subst es
        exact ⟨j y, j γ, hk'y', image_kpair_l j kf hy_p⟩
      · obtain ⟨hk'ω, w', hk'w', hw'yk⟩ := (gq_br k' y').mp hk'y'
        obtain ⟨hw'P, q', hq'G, ha'⟩ := (hX_dc w').mp (hg_fn.output_mem_of_pairMember hk'w')
        obtain ⟨w, _, rfl⟩ := (kf P_Yω w').mp hw'P
        obtain ⟨q, hqU, rfl⟩ := (hG_mem q').mp hq'G
        obtain ⟨a, ha_p, haA⟩ := entryN.mpr ha'
        obtain ⟨_, _, _, _, _, y, _, k, hkω, s, hsω, _, _, γ, _, r, _,
          ha_p', hw_p, hy_p, _, _, _, hqr, hmem⟩ := (hA_σ a).mp haA
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N ha_p ha_p'
        obtain ⟨rfl, rfl⟩ := kpair_injective_l E hw'yk (image_kpair_l j kf hw_p)
        obtain ⟨rfl, _⟩ := kpair_injective_l E hy'_p (image_kpair_l j kf hy_p)
        have hrU : U r := hU.upward q r hqU hqr.2.1 ((below0_iff_below_l L hqr.2.1 hqr.2.2.2.1).mp hqr).2.2
        exact hσ_agree k s r hkω hsω hrU hmem
    have hpull_branch {W_root' U_root' : N.Domain}
        (hU_root' : ∀ u, N.mem u U_root' ↔ N.mem u F' ∧
          Ub_node0_d C' R' z' ω' P_nice' S_ch' Γ' Y' W_root' V_avoid' u)
        (hroot₀ : N.mem γ₀ W_root') :
        Branch_d (j F') (j U_root') q_br := by
      intro u' hu'F hsub_u'q
      obtain ⟨u, huF, rfl⟩ := (kf F' u').mp hu'F
      obtain ⟨l, hlω, hu_fn⟩ := (spaceF' u).mp huF
      refine (image_member_l j ki kf).mpr ((hU_root' u).mpr ⟨huF, l, hlω, fn0_of_function_l hKPN hu_fn, ?_⟩)
      intro k hkl y_k _ hk_u s_k _ γ_k _ σ_k _ t_k _ hy_k_p hγ_k_p
      have hk_q : E.PairMember IE (j k) (j y_k) q_br := by
        obtain ⟨v, hv_p, hvu⟩ := hk_u
        exact ⟨j v, image_kpair_l j kf hv_p, hsub_u'q (j v) ((image_member_l j ki kf).mpr hvu)⟩
      obtain ⟨_, w_k', hkw_k', hwk'_p⟩ := (gq_br (j k) (j y_k)).mp hk_q
      obtain ⟨hwk'P, q_k', hqk'G, hak'⟩ := (hX_dc w_k').mp (hg_fn.output_mem_of_pairMember hkw_k')
      obtain ⟨w_k, _, rfl⟩ := (kf P_Yω w_k').mp hwk'P
      obtain ⟨q_k, _, rfl⟩ := (hG_mem q_k').mp hqk'G
      obtain ⟨a_k, hak_p, hakA⟩ := entryN.mpr hak'
      obtain ⟨_, _, _, _, hq_kC, y_k₀, _, k₀, _, s_k₀, _, t_k₀, _, γ_k₀, _, r_k, hr_kC,
        hak_p', hwk_p, hy_k_p', hγ_k_p', havoid_k, hlast_k, hqr_k, hmem_k⟩ := (hA_σ a_k).mp hakA
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hak_p hak_p'
      obtain ⟨hy_eq, hk_eq⟩ := kpair_injective_l E hwk'_p (image_kpair_l j kf hwk_p)
      cases ki hy_eq; cases ki hk_eq
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hy_k_p hy_k_p'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hγ_k_p hγ_k_p'
      refine ⟨fun he_k => ?_, havoid_k, ⟨q_k, hq_kC, r_k, hr_kC, hlast_k, hqr_k, hmem_k⟩,
        fun j₀ hj₀k y_j _ hj_u s_j _ γ_j _ σ_j _ t_j _ hy_j_p hγ_j_p => ?_⟩
      · have he_jk : ∀ v, ¬ E.mem v (j k) := fun v hv =>
          ((kf k v).mp hv).elim fun c ⟨hc, _⟩ => he_k c hc
        have ew : j w_k = j w₀ := hg_fn.1.2 (j k) (j w_k) (j w₀) hkw_k' (hgz (j k) he_jk)
        cases ki ew
        obtain ⟨rfl, _⟩ := kpair_injective_l N hwk_p hw₀
        obtain ⟨_, rfl⟩ := kpair_injective_l N hy_k_p hy₀
        exact hroot₀
      · have hj_q : E.PairMember IE (j j₀) (j y_j) q_br := by
          obtain ⟨v, hv_p, hvu⟩ := hj_u
          exact ⟨j v, image_kpair_l j kf hv_p, hsub_u'q (j v) ((image_member_l j ki kf).mpr hvu)⟩
        obtain ⟨_, w_j', hjw_j', hwj'_p⟩ := (gq_br (j j₀) (j y_j)).mp hj_q
        obtain ⟨hwj'P, _, _, _⟩ := (hX_dc w_j').mp (hg_fn.output_mem_of_pairMember hjw_j')
        obtain ⟨w_j, _, rfl⟩ := (kf P_Yω w_j').mp hwj'P
        have hlt_jk := (hφ_ltE (j w_j) (j w_k)).mp
          (hlt_allE (j j₀) (j k) (j w_j) (j w_k) ((image_member_l j ki kf).mpr hj₀k) hjw_j' hkw_k')
        obtain ⟨b_jk, hb_p, hbB⟩ := entryN.mpr hlt_jk
        obtain ⟨_, _, _, _, _, hb_p', y₁, k₁, y₂, k₂, _, t₁, γ₁, _, t₂, γ₂,
          hw₁_p, hw₂_p, hγ₁, hy₁, hγ₂, hy₂, hsub_jt, hnsub_jt⟩ := (hB_lt b_jk).mp hbB
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hb_p hb_p'
        obtain ⟨hy₁_eq, _⟩ := kpair_injective_l E hwj'_p (image_kpair_l j kf hw₁_p)
        cases ki hy₁_eq
        obtain ⟨rfl, _⟩ := kpair_injective_l N hwk_p hw₂_p
        obtain ⟨_, rfl⟩ := kpair_injective_l N hy_j_p hy₁
        obtain ⟨_, rfl⟩ := kpair_injective_l N hy_k_p hy₂
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hγ_j_p hγ₁
        obtain ⟨_, rfl⟩ := kpair_injective_l N hγ_k_p hγ₂
        exact ⟨rfl, hsub_jt, hnsub_jt⟩
    rcases hside₀ with hpos₀ | hneg₀
    · exact Or.inl ⟨q_br, fq_br, hpull_branch hU_pos' hpos₀, hleftE⟩
    · exact Or.inr ⟨q_br, fq_br, hpull_branch hU_neg' hneg₀, hleftE⟩

/-! ### 5. 退化偏序防护与主定理 4.1 (`ub_top_poset_trees_l`) 完整闭合 -/

/-- 退化条件偏序（C \ {z_C} = ∅）下的常值见证互补树（纯 `ZF`，力迫覆盖真空成立）。 -/
theoremₛ ub_degenerate_poset_trees_l (hZF : M.Models ZF)
    {C R_C z_C ω B A : M.Domain}
    (O : Cond_order_d M C R_C z_C)
    (baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B)
    (subA : M.MemberSubset A B)
    (hno : ¬ ∃ p, M.mem p C ∧ p ≠ z_C) :
    ∃ Γ Y F U_pos U_neg,
      Ub_poset_trees_d hZF C R_C z_C ω B A Γ Y F U_pos U_neg := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hw := baire.1
  obtain ⟨Y, pairY⟩ := KP.kprod_exists_l hKP ω B
  obtain ⟨F, spaceF⟩ := ZF.fseq_space_exists_l I hZF hw Y
  letₛ U_pos := ⟪u ∈ F | ∀ k ∈ ω, ∀ y ∈ Y, rd_entry0_sat_l(k, y, u) →
    ∃ s ∈ ω, ∃ x ∈ A, kpair0_sat_l(y, s, x) ∧ rd_entry0_sat_l(k, s, x) ∧
      ∀ j ∈ ω, ∀ y₀ ∈ Y, rd_entry0_sat_l(j, y₀, u) → ∃ s₀ ∈ ω, kpair0_sat_l(y₀, s₀, x)⟫
  letₛ U_neg := ⟪u ∈ F | ∀ k ∈ ω, ∀ y ∈ Y, rd_entry0_sat_l(k, y, u) →
    ∃ s ∈ ω, ∃ x ∈ B, x ∉ A ∧ kpair0_sat_l(y, s, x) ∧ rd_entry0_sat_l(k, s, x) ∧
      ∀ j ∈ ω, ∀ y₀ ∈ Y, rd_entry0_sat_l(j, y₀, u) → ∃ s₀ ∈ ω, kpair0_sat_l(y₀, s₀, x)⟫
  have tree_pos : Tree_d F U_pos := ⟨fun u hu => ((hU_pos u).mp hu).1,
    fun u hu u' hu'F hsub => (hU_pos u').mpr ⟨hu'F, fun k hk y hy hku' =>
      (((hU_pos u).mp hu).2 k hk y hy (hku'.elim fun v ⟨hv, hvu'⟩ => ⟨v, hv, hsub v hvu'⟩)).imp
        fun s hs => hs.imp_right fun h => h.imp fun x hx =>
          ⟨hx.1, hx.2.1, hx.2.2.1, fun j hj y₀ hy₀ hju' =>
            hx.2.2.2 j hj y₀ hy₀ (hju'.elim fun v ⟨hv, hvu'⟩ => ⟨v, hv, hsub v hvu'⟩)⟩⟩⟩
  have tree_neg : Tree_d F U_neg := ⟨fun u hu => ((hU_neg u).mp hu).1,
    fun u hu u' hu'F hsub => (hU_neg u').mpr ⟨hu'F, fun k hk y hy hku' =>
      (((hU_neg u).mp hu).2 k hk y hy (hku'.elim fun v ⟨hv, hvu'⟩ => ⟨v, hv, hsub v hvu'⟩)).imp
        fun s hs => hs.imp_right fun h => h.imp fun x hx =>
          ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun j hj y₀ hy₀ hju' =>
            hx.2.2.2.2 j hj y₀ hy₀ (hju'.elim fun v ⟨hv, hvu'⟩ => ⟨v, hv, hsub v hvu'⟩)⟩⟩⟩
  have build_branch {x : M.Domain} (hxB : M.mem x B) :
      ∃ q, M.IsSetFunctionFromTo I q ω Y ∧ M.IsLeftFunctionProjection I x q ω ω ∧
        ∀ k y, M.PairMember I k y q → ∃ s, M.mem s ω ∧ KPair_d M y s x ∧ M.PairMember I k s x := by
    have fx := (baire.2 x).mp hxB
    obtainₛ (point) q, fq, gq := ⟪k ∈ ω ↦ y ∈ Y | ∃ s ∈ ω, ⟨k, s⟩[_] ∈ x ∧ kpair0_sat_l(y, s, x)⟫ using I
    case value =>
      intro k hkω
      obtain ⟨s, hsω, hks⟩ := fx.2.2 k hkω
      obtain ⟨y, hy_p⟩ := I.total s x
      refine ⟨y, (pairY y).mpr ⟨s, hsω, x, hxB, hy_p⟩, ⟨s, hsω, hks, hy_p⟩, ?_⟩
      rintro y' ⟨s', _, hks', hy'_p⟩
      have es : s' = s := fx.1.2 k s' s hks' hks
      subst es
      exact kpair_unique_l M hZF.1 hy'_p hy_p
    refine ⟨q, fq, ⟨fx, fun k s => ⟨fun hks => ?_, fun ⟨y, b, hky, hy_p⟩ => ?_⟩⟩,
      fun k y hky => ((gq k y).mp hky).2.imp fun s ⟨hsω, hks, hy_p⟩ => ⟨hsω, hy_p, hks⟩⟩
    · obtain ⟨y, _, hky⟩ := fq.2.2 k (fx.input_mem_of_pairMember hks)
      obtain ⟨_, s', _, hks', hy_p⟩ := (gq k y).mp hky
      have es : s' = s := fx.1.2 k s' s hks' hks
      subst es
      exact ⟨y, x, hky, hy_p⟩
    · obtain ⟨_, s', _, hks', hy_p'⟩ := (gq k y).mp hky
      obtain ⟨rfl, _⟩ := kpair_injective_l M hy_p hy_p'
      exact hks'
  refine ⟨B, Y, F, U_pos, U_neg,
    ⟨hw, O, pairY, spaceF, tree_pos, tree_neg, fun p hp hne => (hno ⟨p, hp, hne⟩).elim⟩,
    baire, subA, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨q, fq, hbr, hleft⟩
    have hcut := (tree_branch_l I hZF hw spaceF fq).mp hbr
    obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
    obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
    obtain ⟨u₁, hu₁U, hu₁r⟩ := hcut z₁ hz₁ω
    obtain ⟨y₀, hy₀Y, hz₀y₀⟩ := fq.2.2 z₀ hz₀ω
    obtain ⟨s₀, _, x₀, hx₀A, hy₀_p, _, _⟩ :=
      ((hU_pos u₁).mp hu₁U).2 z₀ hz₀ω y₀ hy₀Y ((hu₁r.2 z₀ y₀).mpr ⟨hz₁.predecessor_mem, hz₀y₀⟩)
    have fx₀ := (baire.2 x₀).mp (subA x₀ hx₀A)
    have ex : x = x₀ := by
      apply hleft.1.1.1.eq_of_pairMember_iff hZF.1 fx₀.1.1
      intro k s
      have eq_val {k : M.Domain} (hkω : M.mem k ω) :
          ∀ s₁ s₂, M.PairMember I k s₁ x → M.PairMember I k s₂ x₀ → s₁ = s₂ := by
        intro s₁ s₂ hks₁ hks₂
        obtain ⟨k_nx, hknx_s, hknxω⟩ := hw.1.2 k hkω
        obtain ⟨u_k, hu_kU, hu_kr⟩ := hcut k_nx hknxω
        obtain ⟨y_k, hy_kY, hky_k⟩ := fq.2.2 k hkω
        have hz₀_knx : M.mem z₀ k_nx := by
          by_cases hne : ∃ a, M.mem a k
          · exact ((hw.isOrdinal hKP).mem hknxω).transitive k hknx_s.predecessor_mem z₀
              (Structure.IsOrdinal.empty_mem_of_nonempty hKP ((hw.isOrdinal hKP).mem hkω) hne hz₀)
          · have ekz : k = z₀ := hZF.1.eq_of_same_members k z₀ fun a => iff_of_false (fun ha => hne ⟨a, ha⟩) (hz₀ a)
            exact ekz ▸ hknx_s.predecessor_mem
        obtain ⟨s_k, _, x_k, _, hy_k_p, hks_xk, hall_j⟩ :=
          ((hU_pos u_k).mp hu_kU).2 k hkω y_k hy_kY ((hu_kr.2 k y_k).mpr ⟨hknx_s.predecessor_mem, hky_k⟩)
        obtain ⟨s₀', _, hy₀_p'⟩ := hall_j z₀ hz₀ω y₀ hy₀Y ((hu_kr.2 z₀ y₀).mpr ⟨hz₀_knx, hz₀y₀⟩)
        obtain ⟨_, rfl⟩ := kpair_injective_l M hy₀_p' hy₀_p
        obtain ⟨y_k', b', hky_k', hy_k_p'⟩ := (hleft.2 k s₁).mp hks₁
        have ey : y_k' = y_k := fq.1.2 k y_k' y_k hky_k' hky_k
        subst ey
        obtain ⟨rfl, _⟩ := kpair_injective_l M hy_k_p' hy_k_p
        exact fx₀.1.2 k s₁ s₂ hks_xk hks₂
      constructor
      · intro hks
        have hkω := hleft.1.input_mem_of_pairMember hks
        obtain ⟨s', _, hks'⟩ := fx₀.2.2 k hkω
        exact eq_val hkω s s' hks hks' ▸ hks'
      · intro hks
        have hkω := fx₀.input_mem_of_pairMember hks
        obtain ⟨s', _, hks'⟩ := hleft.1.2.2 k hkω
        exact eq_val hkω s' s hks' hks ▸ hks'
    exact ex ▸ hx₀A
  · intro hxA
    obtain ⟨q, fq, hleft, hq_spec⟩ := build_branch (subA x hxA)
    refine ⟨q, fq, fun u huF hsub => (hU_pos u).mpr ⟨huF, fun k _ y _ hku => ?_⟩, hleft⟩
    obtain ⟨s, hsω, hy_p, hks⟩ := hq_spec k y (hku.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, hsub v hvu⟩)
    refine ⟨s, hsω, x, hxA, hy_p, hks, fun j _ y₀ _ hju => ?_⟩
    obtain ⟨s₀, hs₀ω, hy₀_p, _⟩ := hq_spec j y₀ (hju.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, hsub v hvu⟩)
    exact ⟨s₀, hs₀ω, hy₀_p⟩
  · rintro ⟨q, fq, hbr, hleft⟩
    have hxB : M.mem x B := (baire.2 x).mpr hleft.1
    have hcut := (tree_branch_l I hZF hw spaceF fq).mp hbr
    obtain ⟨z₀, hz₀, hz₀ω⟩ := hw.1.1
    obtain ⟨z₁, hz₁, hz₁ω⟩ := hw.1.2 z₀ hz₀ω
    obtain ⟨u₁, hu₁U, hu₁r⟩ := hcut z₁ hz₁ω
    obtain ⟨y₀, hy₀Y, hz₀y₀⟩ := fq.2.2 z₀ hz₀ω
    obtain ⟨s₀, _, x₀, hx₀B, hx₀nA, hy₀_p, _, _⟩ :=
      ((hU_neg u₁).mp hu₁U).2 z₀ hz₀ω y₀ hy₀Y ((hu₁r.2 z₀ y₀).mpr ⟨hz₁.predecessor_mem, hz₀y₀⟩)
    have fx₀ := (baire.2 x₀).mp hx₀B
    have ex : x = x₀ := by
      apply hleft.1.1.1.eq_of_pairMember_iff hZF.1 fx₀.1.1
      intro k s
      have eq_val {k : M.Domain} (hkω : M.mem k ω) :
          ∀ s₁ s₂, M.PairMember I k s₁ x → M.PairMember I k s₂ x₀ → s₁ = s₂ := by
        intro s₁ s₂ hks₁ hks₂
        obtain ⟨k_nx, hknx_s, hknxω⟩ := hw.1.2 k hkω
        obtain ⟨u_k, hu_kU, hu_kr⟩ := hcut k_nx hknxω
        obtain ⟨y_k, hy_kY, hky_k⟩ := fq.2.2 k hkω
        have hz₀_knx : M.mem z₀ k_nx := by
          by_cases hne : ∃ a, M.mem a k
          · exact ((hw.isOrdinal hKP).mem hknxω).transitive k hknx_s.predecessor_mem z₀
              (Structure.IsOrdinal.empty_mem_of_nonempty hKP ((hw.isOrdinal hKP).mem hkω) hne hz₀)
          · have ekz : k = z₀ := hZF.1.eq_of_same_members k z₀ fun a => iff_of_false (fun ha => hne ⟨a, ha⟩) (hz₀ a)
            exact ekz ▸ hknx_s.predecessor_mem
        obtain ⟨s_k, _, x_k, _, _, hy_k_p, hks_xk, hall_j⟩ :=
          ((hU_neg u_k).mp hu_kU).2 k hkω y_k hy_kY ((hu_kr.2 k y_k).mpr ⟨hknx_s.predecessor_mem, hky_k⟩)
        obtain ⟨s₀', _, hy₀_p'⟩ := hall_j z₀ hz₀ω y₀ hy₀Y ((hu_kr.2 z₀ y₀).mpr ⟨hz₀_knx, hz₀y₀⟩)
        obtain ⟨_, rfl⟩ := kpair_injective_l M hy₀_p' hy₀_p
        obtain ⟨y_k', b', hky_k', hy_k_p'⟩ := (hleft.2 k s₁).mp hks₁
        have ey : y_k' = y_k := fq.1.2 k y_k' y_k hky_k' hky_k
        subst ey
        obtain ⟨rfl, _⟩ := kpair_injective_l M hy_k_p' hy_k_p
        exact fx₀.1.2 k s₁ s₂ hks_xk hks₂
      constructor
      · intro hks
        have hkω := hleft.1.input_mem_of_pairMember hks
        obtain ⟨s', _, hks'⟩ := fx₀.2.2 k hkω
        exact eq_val hkω s s' hks hks' ▸ hks'
      · intro hks
        have hkω := fx₀.input_mem_of_pairMember hks
        obtain ⟨s', _, hks'⟩ := hleft.1.2.2 k hkω
        exact eq_val hkω s' s hks' hks ▸ hks'
    exact ⟨hxB, ex ▸ hx₀nA⟩
  · rintro ⟨hxB, hxnA⟩
    obtain ⟨q, fq, hleft, hq_spec⟩ := build_branch hxB
    refine ⟨q, fq, fun u huF hsub => (hU_neg u).mpr ⟨huF, fun k _ y _ hku => ?_⟩, hleft⟩
    obtain ⟨s, hsω, hy_p, hks⟩ := hq_spec k y (hku.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, hsub v hvu⟩)
    refine ⟨s, hsω, x, hxB, hxnA, hy_p, hks, fun j _ y₀ _ hju => ?_⟩
    obtain ⟨s₀, hs₀ω, hy₀_p, _⟩ := hq_spec j y₀ (hju.elim fun v ⟨hv, hvu⟩ => ⟨v, hv, hsub v hvu⟩)
    exact ⟨s₀, hs₀ω, hy₀_p⟩

/-- 定理 4.1（FMW92 `(1) ⇒ (2)`）：拓扑泛 Baire `Ub_top_d` 在任意条件偏序 `(C, R_C, z_C)` 上产生互补树包
`Ub_poset_trees_d`（零布尔代数、零超滤子、零第二可数假设，100% 兼容非标准 ω）。 -/
theoremₛ ub_top_poset_trees_l (hZFC : M.Models ZFC)
    {C R_C z_C ω B τB S_B A : M.Domain}
    (O : Cond_order_d M C R_C z_C)
    (fseqB : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω S_B)
    (topB : ∀ U, M.mem U τB ↔ Open_d S_B B U)
    (hub : Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A) :
    ∃ Γ Y F U_pos U_neg,
      Ub_poset_trees_d (ZFC.models_zf_l hZFC) C R_C z_C ω B A Γ Y F U_pos U_neg := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hw := hub.baire.1
  by_cases hpos : ∃ p, M.mem p C ∧ p ≠ z_C
  · obtain ⟨p₀, hp₀C, hp₀z⟩ := hpos
    obtain ⟨P_ω, hP_ω⟩ := KP.kprod_exists_l hKP ω ω
    obtain ⟨P_raw, hP_raw⟩ := KP.kprod_exists_l hKP P_ω C
    letₛ W_pow := ⟪𝒫(P_raw)⟫
    letₛ P_nice := ⟪σ ∈ W_pow | Nice_real0_d(C, R_C, z_C, ω, σ)⟫
    have hP_nice_iff σ : M.mem σ P_nice ↔ Nice_real0_d C R_C z_C ω σ :=
      (hP_nice σ).trans ⟨And.right, fun h => ⟨(hW_pow σ).mpr fun w hw => by
        obtain ⟨_, _, u, _, n, hn, m, hm, q, hqC, _, hunm, hwuq⟩ := h.1 w hw
        exact (hP_raw w).mpr ⟨u, (hP_ω u).mpr ⟨n, hn, m, hm, hunm⟩, q, hqC, hwuq⟩, h⟩⟩
    obtain ⟨F_C, spaceC⟩ := ZF.fseq_space_exists_l I hZF hw C
    letₛ S_ch := ⟪t ∈ F_C | Ch_stem_d(C, R_C, z_C, ω, t)⟫
    have hSch_iff t : M.mem t S_ch ↔ Ch_stem_d C R_C z_C ω t :=
      (hS_ch t).trans ⟨And.right, fun h => by
        obtain ⟨l, hlω, _, _, _, hfn, _⟩ := h
        exact ⟨(spaceC t).mpr ⟨l, hlω, fn0_function_l hKP hfn⟩, h⟩⟩
    obtain ⟨Γ, pairΓ⟩ := KP.kprod_exists_l hKP P_nice S_ch
    obtain ⟨Y, pairY⟩ := KP.kprod_exists_l hKP ω Γ
    obtain ⟨F, spaceF⟩ := ZF.fseq_space_exists_l I hZF hw Y
    obtain ⟨W_pos, W_neg, V_avoid, U_pos, U_neg,
      tree_pos, tree_neg, hU_pos, hU_neg,
      hroot_dense, hroot_mono, hstep_dense, hsound_pos, hsound_neg⟩ :=
      ub_extract_tables_l hZFC O fseqB topB hub hP_nice_iff hSch_iff pairΓ pairY spaceF
    have hfc : Ub_force_cover_d C R_C z_C ω Y F U_pos U_neg :=
      ub_extension_cover_l hZFC O hw hP_nice_iff hSch_iff pairΓ pairY spaceF
        hU_pos hU_neg hroot_dense hroot_mono hstep_dense
    have hcov_ground (x : M.Domain) (hxB : M.mem x B) :=
      ub_ground_cover_l hZFC hw hub.baire hp₀C hp₀z hP_nice_iff hSch_iff pairΓ pairY spaceF
        hU_pos hU_neg hroot_dense hroot_mono hstep_dense hxB
    refine ⟨Γ, Y, F, U_pos, U_neg,
      ⟨hw, O, pairY, spaceF, tree_pos, tree_neg, hfc⟩,
      hub.baire, hub.sub,
      fun x => ⟨hsound_pos x, fun hxA =>
        (hcov_ground x (hub.sub x hxA)).elim id fun hneg => ((hsound_neg x hneg).2 hxA).elim⟩,
      fun x => ⟨hsound_neg x, fun ⟨hxB, hxnA⟩ =>
        (hcov_ground x hxB).elim (fun hpos => (hxnA (hsound_pos x hpos)).elim) id⟩⟩
  · exact ub_degenerate_poset_trees_l hZF O hub.baire hub.sub hpos

/-- Baire 空间开集拓扑打包谓词（供 Layer 9 `LReal.lean` / `UbEnvelope.lean` 顶层入口直接调用）。 -/
set_predicate Ds_baire_top_d / ds_baire_top_m (ω B τB) in M
    using (I : kpair_convention_l.Interpretation M) :=
  ⟪∃ S_B, Fseq_space_d(ω, ω, S_B) ∧ ∀ U, U ∈ τB ↔ Open_d(S_B, B, U)⟫

theoremₛ ub_baire_top_poset_trees_l (hZFC : M.Models ZFC)
    {C R_C z_C ω B τB A : M.Domain}
    (topB : Ds_baire_top_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B τB)
    (hub : Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A)
    (O : Cond_order_d M C R_C z_C) :
    ∃ Γ Y F U_pos U_neg,
      Ub_poset_trees_d (ZFC.models_zf_l hZFC) C R_C z_C ω B A Γ Y F U_pos U_neg :=
  topB.elim fun _ ⟨fseqB, htop⟩ => ub_top_poset_trees_l hZFC O fseqB htop hub

end YesMetaZFC.SetTheory.Descriptive
```

---

## Layer 3：对称坍缩重解释 $\dot{A}^*$、`Nkpair_d` 自同构不动性与全乘积前缀真值（[`Model/Forcing/Collapse/*`](../YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean)）

### 3.1 [`Collapse/ProductRealCollapse.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductRealCollapse.lean) — 对称谓词名 `Ap_name_d`、`ap_name_exists_l`、`Ap_name_d.value_l` 与 6 行免检查池 `Ap_name_d.rank_mem_l`

```lean
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

section ApName
variable {M : SetTheory.Structure.{u}}

/-- 槽位 [0: r, 1: c_ω, 2: c_Y, 3: c_F, 4: c_U, 5: s]，断言 s ∈ r 且 s 属于正树投影。 -/
noncomputable def ap_proj0_m : Formula 1 6 :=
  .conj (.mem (.bound 5) (.bound 0))
    (SetTheory.Descriptive.tp_projection_m
      (.bound 1) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))

@[simp] theoremₛ ap_proj0_closed_l : ap_proj0_m.FreeClosed := by
  simp only [ap_proj0_m, Definitional.Formula.FreeClosed]
  exact ⟨⟨rfl, rfl⟩, SetTheory.Descriptive.tp_projection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩

/-- 规范对称重解释谓词名 ȧ_star：{M} 隐式，语义端零 hZF / I 证明参数，用 force_at_anchor_sat_l 闭合自由环境！ -/
set_predicate Ap_name_d / ap_name_m (ω P R r Y F U_pos α) in M
    using ap_proj0_m, ap_proj0_closed_l :=
  ⟪name_sat_l(P, α) ∧ ∃ o cω cY cF cU,
    Formula.satisfies_isEmpty_iff(o) ∧ o ∈ P ∧
    check_sat_l(o, ω, cω) ∧ check_sat_l(o, Y, cY) ∧ check_sat_l(o, F, cF) ∧ check_sat_l(o, U_pos, cU) ∧
    ∀ v, v ∈ α ↔ ∃ s p, kpair_sat_l(v, s, p) ∧ p ∈ P ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p, P) ∧
      (∃ q, entry_sat_l(s, q, r)) ∧
      force_at_anchor_sat_l[ap_proj0_m] (r, rowₛ[r, cω, cY, cF, cU, s], P, R, P, p)⟫

end ApName

section ApNameTheorems
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => InnerModel.kp_pair_l (ZF.modelsKP hZF)
include hZF

/-- 6 行无检查池秩层闭合引理：因 α ⊆ (⋃⋃r) × P，只要 θ 为极限序数且 r, P ∈ V_θ，立得 α ∈ V_θ！ -/
theoremₛ Ap_name_d.rank_mem_l {ω P R r Y F U_pos α θ X : M.Domain}
    (ap : Ap_name_d ω P R r Y F U_pos α) (rank : V_d I θ X) (lim : M.IsLimitOrdinal θ)
    (hr : M.mem r X) (hP : M.mem P X) : M.mem α X := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, members⟩ := ap
  obtainₛ U₁, hU₁ := ⟪⋃r⟫; obtainₛ U₂, hU₂ := ⟪⋃U₁⟫
  obtainₛ W, hW := ⟪U₂ × P⟫ using I
  have hU₂X := ZF.v_union_mem_l I hZF rank lim (ZF.v_union_mem_l I hZF rank lim hr hU₁) hU₂
  have hWX := ZF.v_product_mem_l I hZF rank lim hU₂X hP hW
  refine v_subset_mem_l I rank hWX (fun v hv => ?_)
  obtain ⟨s, p, hpair, hpP, _, ⟨q, u, hu, hur⟩, _⟩ := (members v).mp hv
  obtain ⟨a, _, ha, _, hau⟩ := hu
  exact (hW v).mpr ⟨s, (hU₂ s).mpr ⟨a, (hU₁ a).mpr ⟨u, hur, (hau a).mpr (Or.inl rfl)⟩, (ha s).mpr rfl⟩, p, hpP, hpair⟩

end ApNameTheorems
end YesMetaZFC.Model.Forcing.Internal
```

### 3.2 [`Collapse/ProductTopTruth.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductTopTruth.lean) — `Fp_sym_name_d`、`aut_nkpair_fixed_l` 与 `Ap_name_d.aut_fixed_l`（零 `sorry`！）

```lean
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => InnerModel.kp_pair_l (ZF.modelsKP hZF)

/-- 全乘积保长自同构下字面不动的对称名字（同时涵盖 `r`、`ȧ*` 与 `σ_AB = Nkpair(P, ȧ*, r)`）。 -/
def Fp_sym_name_d {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) (P R t : M.Domain) : Prop :=
  Name_d M P t ∧ ∀ {F}, Fp_aut_d I P R F → Nmap_d M F t t

theoremₛ Rp_name_d.sym_name_l {ω A P R r} (name : Rp_name_d hZF ω A P r)
    (product : Fp_product_d hZF ω A P R) : Fp_sym_name_d I P R r :=
  ⟨name.name, fun aut => name.aut_fixed_l hZF product aut⟩

theoremₛ aut_npair_fixed_l {B R z F a b t} (aut : Aut_d M B R z F)
    (ha : Name_d M B a) (hb : Name_d M B b)
    (fa : Nmap_d M F a a) (fb : Nmap_d M F b b) (ht : Npair_d M B a b t) : Nmap_d M F t t := by
  have nt := npair_name_l M hZF ha hb ht
  haveₛ⟨t', image⟩ := nmap_exists_l M hZF F t
  have nt' := nmap_name_l M hZF (fun p q pq => (aut.domain p q pq).2) image
  have graph {s : M.Domain} (ns : Name_d M B s) : ∀ v, M.mem v s → ∃ u p, KPair_d M v u p :=
    fun v hv => by balance via [(name_unfold_l M (name_ops_l M hZF) B s).mp ns v hv]
  have hP := KP.exists_pair (ZF.modelsKP hZF)
  have eq : t' = t := entry_ext_l M hZF.1 (graph nt') (graph nt) fun u q => by
    rw [nmap_entry_l M hZF.1 (check_ind_l M hZF) hP image, npair_entry_l M hZF.1 hP ht]
    constructor
    · rintro ⟨s, p, sp, su, pq⟩
      obtain ⟨_, rfl | rfl⟩ := (npair_entry_l M hZF.1 hP ht s p).mp sp
      · exact ⟨(aut.domain p q pq).2, Or.inl (nmap_unique_l M hZF.1 (check_ind_l M hZF) F s u s su fa)⟩
      · exact ⟨(aut.domain p q pq).2, Or.inr (nmap_unique_l M hZF.1 (check_ind_l M hZF) F s u s su fb)⟩
    · rintro ⟨hq, rfl | rfl⟩ <;> obtain ⟨p, pq⟩ := aut.onto q hq
      · exact ⟨u, p, (npair_entry_l M hZF.1 hP ht u p).mpr ⟨(aut.domain p q pq).1, Or.inl rfl⟩, fa, pq⟩
      · exact ⟨u, p, (npair_entry_l M hZF.1 hP ht u p).mpr ⟨(aut.domain p q pq).1, Or.inr rfl⟩, fb, pq⟩
  exact eq ▸ image

theoremₛ aut_nkpair_fixed_l {B R z F a b σ} (aut : Aut_d M B R z F)
    (ha : Name_d M B a) (hb : Name_d M B b)
    (fa : Nmap_d M F a a) (fb : Nmap_d M F b b) (hσ : Nkpair_d M B a b σ) : Nmap_d M F σ σ := by
  haveₛ⟨s, v, hs, hv, ht⟩ := hσ
  exact aut_npair_fixed_l hZF aut (npair_name_l M hZF ha ha hs) (npair_name_l M hZF ha hb hv)
    (aut_npair_fixed_l hZF aut ha ha fa fa hs) (aut_npair_fixed_l hZF aut ha hb fa fb hv) ht

theoremₛ Fp_sym_name_d.nkpair_l {P R a b σ}
    (ha : Fp_sym_name_d I P R a) (hb : Fp_sym_name_d I P R b) (pair : Nkpair_d M P a b σ) :
    Fp_sym_name_d I P R σ :=
  ⟨nkpair_name_l M hZF ha.1 hb.1 pair, fun aut => aut_nkpair_fixed_l hZF aut.aut ha.1 hb.1 (ha.2 aut) (hb.2 aut) pair⟩

theoremₛ Ap_name_d.aut_fixed_l {ω A P R r Y F₀ U α F} (hw : M.IsOmega ω)
    (product : Fp_product_d hZF ω A P R) (rp : Rp_name_d hZF ω A P r)
    (ap : Ap_name_d ω P R r Y F₀ U α) (aut : Fp_aut_d I P R F) : Nmap_d M F α α := by
  haveₛ⟨nα, o, cω, cY, cF, cU, empty, ho, hcω, hcY, hcF, hcU, members⟩ := ap
  have fo := aut.empty_fixed_l hZF product hw empty
  have fr := rp.aut_fixed_l hZF product aut
  have fω := aut_check_fixed_l hZF aut.aut fo hcω
  have fY := aut_check_fixed_l hZF aut.aut fo hcY
  have fF := aut_check_fixed_l hZF aut.aut fo hcF
  have fU := aut_check_fixed_l hZF aut.aut fo hcU
  have nw : ∀ i, Name_d M P ([r, cω, cY, cF, cU].get i) :=
    Fin.cases rp.name (Fin.cases (check_name_l M (check_range_l M hZF) ho hcω)
      (Fin.cases (check_name_l M (check_range_l M hZF) ho hcY)
        (Fin.cases (check_name_l M (check_range_l M hZF) ho hcF)
          (Fin.cases (check_name_l M (check_range_l M hZF) ho hcU) fun i => i.elim0))))
  haveₛ⟨α', image⟩ := nmap_exists_l M hZF F α
  have nα' := nmap_name_l M hZF (fun p q pq => (aut.aut.domain p q pq).2) image
  have graph {s : M.Domain} (ns : Name_d M P s) : ∀ v, M.mem v s → ∃ u p, KPair_d M v u p :=
    fun v hv => by balance via [(name_unfold_l M (name_ops_l M hZF) P s).mp ns v hv]
  have hP := KP.exists_pair (ZF.modelsKP hZF)
  have entryα s p : Entry_d M s p α ↔ M.mem p P ∧ p ≠ P ∧ (∃ q, Entry_d M s q r) ∧
      Forces_d M P R P ap_proj0_m (⟨fun i => [r, cω, cY, cF, cU, s].get i, fun _ => r⟩ : Env M 6) p := by
    constructor
    · rintro ⟨v, pair, hv⟩
      haveₛ⟨s', p', pair', hp, hpne, sq, force⟩ := (members v).mp hv
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
      exact ⟨hp, hpne, sq, force⟩
    · rintro ⟨hp, hpne, sq, force⟩
      obtain ⟨v, pair⟩ := I.total s p
      exact ⟨v, pair, (members v).mpr ⟨s, p, pair, hp, hpne, sq, force⟩⟩
  have eq : α' = α := entry_ext_l M hZF.1 (graph nα') (graph nα) fun u q => by
    rw [nmap_entry_l M hZF.1 (check_ind_l M hZF) hP image, entryα]
    constructor
    · rintro ⟨s, p, sp, su, pq⟩
      haveₛ⟨_, hpne, ⟨qr, sqr⟩, force⟩ := (entryα s p).mp sp
      have ns := (name_entry_l M rp.name sqr).1
      obtain ⟨qr', qrq⟩ := aut.aut.total qr (name_entry_l M rp.name sqr).2
      have uqr : Entry_d M u qr' r :=
        (nmap_entry_l M hZF.1 (check_ind_l M hZF) hP fr u qr').mpr ⟨s, qr, sqr, su, qrq⟩
      have tr := (aut_forces_closed_l hZF aut.aut ap_proj0_m ap_proj0_closed_l
        (⟨fun i => [r, cω, cY, cF, cU, s].get i, fun _ => r⟩ : Env M 6)
        (⟨fun i => [r, cω, cY, cF, cU, u].get i, fun _ => r⟩ : Env M 6)
        (by rowₛ [nw 0, nw 1, nw 2, nw 3, nw 4, ns])
        (by rowₛ [fr, fω, fY, fF, fU, su]) pq).mp force
      exact ⟨(aut.aut.domain p q pq).2, fun eq => hpne ((aut.aut.zero p q pq).mpr eq), ⟨qr', uqr⟩, tr⟩
    · rintro ⟨hq, hqne, ⟨qr', uqr⟩, force⟩
      haveₛ⟨s, qr, sqr, su, _⟩ := (nmap_entry_l M hZF.1 (check_ind_l M hZF) hP fr u qr').mp uqr
      have ns := (name_entry_l M rp.name sqr).1
      obtain ⟨p, pq⟩ := aut.aut.onto q hq
      have tr := (aut_forces_closed_l hZF aut.aut ap_proj0_m ap_proj0_closed_l
        (⟨fun i => [r, cω, cY, cF, cU, s].get i, fun _ => r⟩ : Env M 6)
        (⟨fun i => [r, cω, cY, cF, cU, u].get i, fun _ => r⟩ : Env M 6)
        (by rowₛ [nw 0, nw 1, nw 2, nw 3, nw 4, ns])
        (by rowₛ [fr, fω, fY, fF, fU, su]) pq).mpr force
      exact ⟨s, p, (entryα s p).mpr ⟨(aut.aut.domain p q pq).1,
        fun eq => hqne ((aut.aut.zero p q pq).mp eq), ⟨qr, sqr⟩, tr⟩, su, pq⟩
  exact eq ▸ image

theoremₛ Ap_name_d.sym_name_l {ω A P R r Y F₀ U α} (hw : M.IsOmega ω)
    (product : Fp_product_d hZF ω A P R) (rp : Rp_name_d hZF ω A P r)
    (ap : Ap_name_d ω P R r Y F₀ U α) : Fp_sym_name_d I P R α :=
  ⟨ap.1, fun aut => ap.aut_fixed_l hZF hw product rp aut⟩

end YesMetaZFC.Model.Forcing.Internal
```

### 3.3 [`Collapse/ProductQueryTop.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean) — 裁撤 `-122` 行死代码 + 无新实数定理 `lar_no_new_reals_l` + 顶条件最小坏码 `lar_minimum_top_l` + “一核三用”查询分流 `cov_query_top_l`（零 `sorry`！）

```lean
-- L1–15 显式补入无环导入 PayoffQuerySound 与 Criterion；L16–246 一字不改；L247–末行原位替换如下：
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.InnerModel.Relative
universe u
variable {M : Structure.{u}}

section
variable (hZF : M.Models ZF)
set_predicate Rp_lar_pair_d / rp_lar_pair_m (ω A P σ) in M using hZF, hZF.1 :=
  ⟪∃ α_nm r, name_sat_l(P, α_nm) ∧ rp_name_sat_l(ω, A, P, r) ∧ nkpair_sat_l(P, α_nm, r, σ)⟫
end

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Rp_lar_pair_d.of_ap_name_l {ω A P R r Y F₀ U_pos α_nm σ : M.Domain}
    (hw : M.IsOmega ω) (product : Fp_product_d hZF ω A P R)
    (rp : Rp_name_d hZF ω A P r) (ap : Ap_name_d ω P R r Y F₀ U_pos α_nm)
    (pair : Nkpair_d M P α_nm r σ) :
    Rp_lar_pair_d hZF ω A P σ ∧ Fp_sym_name_d I P R α_nm ∧ Fp_sym_name_d I P R σ := by
  have sym_α := ap.sym_name_l hZF hw product rp
  exact ⟨⟨α_nm, r, ap.1, rp, pair⟩, sym_α, sym_α.nkpair_l hZF (rp.sym_name_l hZF product) pair⟩

/-- 定理 3.2：对称派生内模型 `L(A*, ℝ*)` 不增加任何新实数。 -/
theoremₛ Rp_name_d.lar_no_new_reals_l {ω A P R W α_nm r}
    (name : Rp_name_d hZF ω A P r) (sym_α : Fp_sym_name_d I P R α_nm)
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d hZF ω A P R)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    {A_star Z : (extension_l M hZF P R P G).Domain}
    (ap_val : Qval_d M P R P G α_nm A_star) (value : Qval_d M P R P G r Z)
    (sub : (extension_l M hZF P R P G).MemberSubset A_star Z) :
    let E := extension_l M hZF P R P G
    ∃ j : M.Domain → E.Domain, (∀ a, Gval_d M P R P G a (j a)) ∧ E.IsOmega (j ω) ∧
      ∀ S, Relative.Lar_tc_d A_star Z S → ∀ x, Relative.La_d S x →
        (Fn0_d (j ω) (j ω) x ↔ x ∈ Z) := by
  haveₛ⟨j,ground,omega,parameters⟩ := name.lar_parameters_l hZF hw fa product generic value sub
  haveₛ⟨Z₀,value₀,members⟩ := name.value_l via [fa]
  cases qval_unique_l value₀ value
  refine ⟨j,ground,omega,fun S tc x layer => ⟨fun real => ?_,fun hx =>
    ((members x).mp hx).function_l hZF hw fa product generic j ground⟩⟩
  haveₛ⟨k,s,p,q,hk,seq,pair,_,code⟩ := parameters S tc x layer
  haveₛ⟨n,C,T,b,τ,hn,stage,nt,vs⟩ := name.sequence_prefix_l hZF hw fa product generic j ground value hk seq
  haveₛ⟨_,_,_,rp⟩ := name.prefix_lar_ob_real_l hZF sym_α hw fa product stage hn nt generic j ground
    ap_val value tc vs pair code real
  exact (members x).mpr rp

/-- “一核三用”通用顶条件查询分流（直调 0 行改动的 `QueryAttempt.qs_truth_l`，零 `Fp_sym_name_d` / 零 `Bc_binary_d` 前提！）。 -/
theoremₛ Rp_lar_pair_d.cov_query_top_l {θ : Bool → Formula 1 4} (hc : ∀ s, (θ s).FreeClosed)
    {ω A P R W σ a o s τ : M.Domain} (pair_name : Rp_lar_pair_d hZF ω A P σ)
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I A ω W)
    (product : Fp_product_d hZF ω A P R)
    (empty : ∀ x, ¬ M.mem x o) (ca : Check_d M o a s)
    (forced : Forces_d M P R P (dm_lar_pair_cov_m θ) (⟨fun i => [σ, s].get i, fun _ => σ⟩ : Env M 2) o)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    {x : (extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G τ x)
    (real : Rp_value_d hZF ω A P R G x) :
    G o ∧ ((∃ p, G p ∧ Qs_force_d (dq_lar_pair_m (θ true)) P R σ ω a τ o p) ∨
      ∃ p, G p ∧ Qs_force_d (dq_lar_pair_m (θ false)) P R σ ω a τ o p) := by
  have O := product.order_l hZF
  have hE := preserves_zf_l O hZF generic
  have go := (product_empty_top_mem_l hZF hw product empty generic).2
  haveₛ⟨j, checks, _, _⟩ := check_map_l O hZF generic go
  have ground z := (gval_check_map_l O hZF generic go j checks z (j z)).mpr rfl
  obtain ⟨α_nm, r, hα, hr, hnk⟩ := pair_name
  haveₛ⟨A_star, vA⟩ := name_value_l (R := R) (z := P) (U := G) hα
  haveₛ⟨Z, vZ, members⟩ := hr.value_l hZF hw fa product generic
  haveₛ⟨K, vK⟩ := name_value_l (R := R) (z := P) (U := G) (nkpair_name_l M hZF hα hr.name hnk)
  have pairK : KPair_d (extension_l M hZF P R P G) K A_star Z := nkpair_val_l O hZF generic hnk vA vZ vK
  let E := extension_l M hZF P R P G
  let η : Env E 2 := ⟨fun i => [K, j a].get i, fun _ => K⟩
  haveₛ⟨A_star', Z', pairK', subAZ, haZ, cover⟩ := dm_lar_pair_cov_of_forced_l hZF O generic hc
    envₛ[σ, s] η (Fin.cases vK (Fin.cases (checks a s ca) fun i => i.elim0)) go forced
  obtain ⟨rfl, rfl⟩ := kpair_injective_l E pairK' pairK
  have fn_a : Fn0_d (j ω) (j ω) (j a) :=
    ((members (j a)).mp haZ).function_l hZF hw fa product generic j ground
  have fn_x : Fn0_d (j ω) (j ω) x := real.function_l hZF hw fa product generic j ground
  have make (sign : Bool) (dr : Dr_lar_truth_d A_star Z (θ sign) (Fin.cases (j a) (fun _ => x))) :
      ∃ p, G p ∧ Qs_force_d (dq_lar_pair_m (θ sign)) P R σ ω a τ o p :=
    (qs_truth_l hZF O generic (dq_lar_pair_closed_l (hc sign)) (ω := ω) (a := a) go j ground vK value).mpr
      ((dq_lar_pair_sat_l (ZF.modelsKP hE) (hc sign) envₛ[K, j ω, j a, x]).mpr
        ⟨A_star, Z, pairK, subAZ, fn_a, fn_x, dr⟩)
  exact ⟨go, (cover x ((members x).mpr real)).imp (make true) (make false)⟩

end YesMetaZFC.Model.Forcing.Internal
```

### 3.4 [`Collapse/ProductTruthPrefix.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductTruthPrefix.lean) — 显式携带对称谓词名 `α_nm` 的 `Fp_lar_truth_d.transfer_l`（零依赖类型 `heq` 扭曲，零 `sorry`！）

```lean
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {V : Structure.{w}}

theoremₛ ap_name_image_l (e : M.Domain → N.Domain) (elem : Pe_d e)
    (hEM : Extensional M) (hEN : Extensional N)
    {ω P R r Y F U α : M.Domain} (ap : Ap_name_d ω P R r Y F U α) :
    Ap_name_d (e ω) (e P) (e R) (e r) (e Y) (e F) (e U) (e α) := by
  transferₛ from ap via elem using [hEM, hEN]

noncomputable defₛ Fp_lar_truth_d (hM : M.Models ZF) (k : M.Domain → V.Domain)
    (ω A P R C α_nm : M.Domain) (H₀ : M.Domain → Prop)
    {n} (φ : Formula 1 (n + 2)) (x : Fin n → V.Domain) : Prop :=
  (∀ i, Fn0_d (k ω) (k ω) (x i)) ∧
  Fp_sym_name_d (kp_pair_l (ZF.modelsKP hM)) P R α_nm ∧
  ∃ G : M.Domain → Prop, Generic_d M P R P G ∧ (∀ p, M.mem p C → (G p ↔ H₀ p)) ∧
  ∃ r, Rp_name_d hM ω A P r ∧
  ∃ A_star Z : (extension_l M hM P R P G).Domain,
    Qval_d M P R P G α_nm A_star ∧ Qval_d M P R P G r Z ∧
    ∃ a : M.Domain → (extension_l M hM P R P G).Domain,
      (∀ s, Gval_d M P R P G s (a s)) ∧
    ∃ τ : Fin n → M.Domain, ∃ y : Fin n → (extension_l M hM P R P G).Domain,
      (∀ i, Name_d M C (τ i) ∧ Qval_d M P R P G (τ i) (y i) ∧ Fn_read_d k a (y i) (x i)) ∧
      Relative.Dr_lar_truth_d A_star Z φ y

theoremₛ Fp_lar_truth_d.transfer_l (hM : M.Models ZF) (hN : N.Models ZF) (hV : V.Models KP)
    (e : M.Domain → N.Domain) (elem : Pe_d e)
    (k : M.Domain → V.Domain) (ki : Function.Injective k)
    (kf : ∀ a y, V.mem y (k a) ↔ ∃ b, M.mem b a ∧ k b = y) (l : N.Domain → V.Domain)
    {ω A P R n C S W α_nm : M.Domain} (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hM)) A ω W)
    (product : Fp_product_d hM ω A P R) (stage : Fp_prefix_d hM ω A n C S) (hn : M.mem n ω)
    {H₀ : M.Domain → Prop} {H : N.Domain → Prop} (h : Generic_d N (e P) (e R) (e P) H)
    (accepted : ∀ p, H₀ p → H (e p))
    (fixedω : l (e ω) = k ω) (fixed : ∀ a, M.mem a ω → l (e a) = k a)
    {A' r' : N.Domain} (product' : Fp_product_d hN (e ω) A' (e P) (e R))
    (name' : Rp_name_d hN (e ω) A' (e P) r')
    {A_star' Z' : (extension_l N hN (e P) (e R) (e P) H).Domain}
    (ap_val' : Qval_d N (e P) (e R) (e P) H (e α_nm) A_star')
    (value' : Qval_d N (e P) (e R) (e P) H r' Z')
    (f : (extension_l N hN (e P) (e R) (e P) H).Domain → V.Domain)
    (fi : Function.Injective f)
    (ff : ∀ a y, V.mem y (f a) ↔ ∃ b, (extension_l N hN (e P) (e R) (e P) H).mem b a ∧ f b = y)
    (base : ∀ s z, Gval_d N (e P) (e R) (e P) H s z → f z = l s)
    {d} {φ : Formula 1 (d + 2)} (hc : φ.FreeClosed) {x : Fin d → V.Domain}
    (truth : Fp_lar_truth_d hM k ω A P R C α_nm H₀ φ x) :
    ∃ y : Fin d → (extension_l N hN (e P) (e R) (e P) H).Domain,
      (∀ i, f (y i) = x i) ∧ Relative.Dr_lar_truth_d A_star' Z' φ y := by
  haveₛ⟨real,sym,G,g,frozen,r,name,A_star,Z,ap_val,value,a,ground,τ,y,params,old⟩ := truth
  let D := extension_l M hM P R P G
  let E := extension_l N hN (e P) (e R) (e P) H
  have hD := preserves_zf_l (product.order_l hM) hM g
  have hE := preserves_zf_l (product'.order_l hN) hN h
  have accept p hp gp := accepted p ((frozen p hp).mp gp)
  have sub : M.MemberSubset C P := fun p hp => ((stage.product_read_l hM product hn).1 p).mp hp |>.1
  have movedName := (rp_name_image_l hM hN e elem name).rebase_l hN
    (fp_product_image_l hM hN e elem product) product'
  have eq : e r = r' := movedName.unique_l hN name'
  have rz : Qval_d N (e P) (e R) (e P) H (e r) Z' := eq.symm ▸ value'
  have targetName i : Name_d N (e P) (e (τ i)) :=
    (em_name_l hM.1 hN.1 e elem).mp (name_conditions_mono_l sub (params i).1)
  let z : Fin d → E.Domain := fun i => Quot.mk (Name_eq_d N (e P) (e R) (e P) H) ⟨e (τ i),targetName i⟩
  have vz i : Qval_d N (e P) (e R) (e P) H (e (τ i)) (z i) := ⟨targetName i,rfl⟩
  haveₛ⟨Z₀,v₀,members⟩ := name.value_l via [fa]
  have realValue i : Fn0_d (a ω) (a ω) (y i) :=
    ((members (y i)).mp ((qval_unique_l v₀ value).symm ▸ old.1 i)).function_l hM hw fa product g a ground
  refine ⟨z, fun i => product.real_transfer_l hM hN hV e elem k ki kf l hw fa stage hn g h accept
    fixedω fixed a ground f fi ff base (params i).1 (params i).2.1 (vz i) (realValue i) (real i) (params i).2.2, ?_⟩
  let ρ : Env M (d + 2) := ⟨Fin.cases α_nm (Fin.cases r τ), fun _ => r⟩
  let η : Env D (d + 2) := ⟨Fin.cases A_star (Fin.cases Z y), fun _ => Z⟩
  let η' : Env E (d + 2) := ⟨Fin.cases A_star' (Fin.cases Z' z), fun _ => Z'⟩
  let ψ := Relative.dr_lar_m φ (.bound 0 : Term (d + 2)) (.bound 1) (fun i => .bound i.succ.succ)
  have tr := product.prefix_transfer_l hM hN e elem hw fa stage hn g h accept ψ
    (Relative.dr_lar_closed_l φ hc _ _ _ rfl rfl (fun _ => rfl)) ρ
    (Fin.cases (Or.inl sym) (Fin.cases (Or.inl (name.sym_name_l hM product)) (fun i => Or.inr (params i).1)))
    η η' (Fin.cases ap_val (Fin.cases value (fun i => (params i).2.1))) (Fin.cases ap_val' (Fin.cases rz vz))
    ((Relative.dr_lar_sat_l (ZF.modelsKP hD) φ hc η (.bound 0) (.bound 1) (fun i => .bound i.succ.succ)).mpr old)
  exact (Relative.dr_lar_sat_l (ZF.modelsKP hE) φ hc η' (.bound 0) (.bound 1) (fun i => .bound i.succ.succ)).mp tr

end YesMetaZFC.Model.Forcing.Internal
```

---

## Layer 4–8：树秩压缩 `Ub_dense0_d`、防伪对齐 `ap_background_image_l`、单行上传 `lar_row_upload_l` 与全宇宙战略持久性 `ub_trees_strategy_persist_l`

### 4.1 Layer 4 `Cardinals/UbTreeCompression.lean` — 免 `ZF.lr_finite_l` 的 20 参纯 `IsDelta0` 证书 `Ub_dense0_d`、双向力迫覆盖等价 `ub_force_cover_iff_dense0_l` 与互补树秩压缩主定理 `ub_tree_compress_l`（完整零 `sorry`！）

```lean
import YesMetaZFC.SetTheory.Descriptive.UniversallyBaire
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.HereditaryClosure
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Source.Theory
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
open scoped YesMetaZFC.Tactic.Slim

/-! # 强不可达基数下的互补树秩压缩定理（纯 ZFC，零可测、零外部良基、零标准 ω）

将任意高秩偏序互补树对通过 20 参数纯 `IsDelta0` 原始关系幂集证书 `Ub_dense0_d`
在传递容器 `U = TC(A_seed)` 上作 `λ < κ` 司寇伦壳与 Mostowski 坍缩，一步压入 `H(κ) = V_κ`。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 任意内部无穷基数 `λ` 下的司寇伦初等壳与 Mostowski 传递坍缩（泛化 `selem_hull_collapse_l`）。 -/
theoremₛ selem_hull_card_collapse_l (hZFC : M.Models ZFC) {ω λ c U R A : M.Domain}
    (hω : M.IsOmega ω)
    (hλ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω λ)
    (hU : M.TransitiveSet U)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c U R)
    (hA : M.MemberSubset A U)
    (ha : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) A λ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
    ∃ X d S B F j e T, Ssub_d I c d U R X S ∧ M.MemberSubset A X ∧
      M.CardinalLessOrEqual I X λ ∧ Selem_d I ω c d ∧ M.TransitiveSet B ∧ Mc_iso_d X B F ∧
      M.CardinalLessOrEqual I B λ ∧ (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      Smem_d I e B T ∧ Smap_d I ω e c B U j := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  haveₛ⟨X, d, S, hs, hAX, hx, he⟩ := selem_hull_bound_l I hZFC hω hλ hm.1 hA ha
  haveₛ⟨B, F, j, e, T, hB, hf, hj, hp, ht, hk⟩ := selem_collapse_l hZF hω hU hm hs he
  obtain ⟨v, hv⟩ := hx
  exact ⟨X, d, S, B, F, j, e, T, hs, hAX, ⟨v, hv⟩, he, hB, hf,
    ZF.exists_compositionInjection hZF I hj.1 hv, hp, ht, hk⟩

/-! ## 一、纯 `IsDelta0` 构件与 20 参数稠密证书 `Ub_dense0_d` -/


theoremₛ below0_iff_l {C Q z q p : M.Domain} (O : Cond_order_d M C Q z) :
    Below0_d C Q z q p ↔ M.mem p C ∧ p ≠ z ∧ Below_d M C Q z q p :=
  ⟨fun ⟨hqC, hpC, hqnz, hpnz, hrel⟩ =>
    ⟨hpC, hpnz, hqC, hqnz, hrel.elim (fun e => e ▸ O.refl p hpC) id⟩,
   fun ⟨hpC, hpnz, hqC, hqnz, hqp⟩ => ⟨hqC, hpC, hqnz, hpnz, Or.inr hqp⟩⟩

/-- 纯 `IsDelta0` 三元关系条目核验：`⟨⟨i, x⟩, r⟩ ∈ σ`（沿 Kuratowski 二层成员有界展开）。 -/
set_predicate Ub_rel_entry0_d / ub_rel_entry0_m (i x r σ) in M :=
  ⟪∃ v ∈ σ, ∃ s ∈ v, ∃ p ∈ s, kpair0_sat_l(p, i, x) ∧ kpair0_sat_l(v, p, r)⟫

theoremₛ ub_rel_entry0_delta_l {d} (i x r σ : Term d) : (ub_rel_entry0_m i x r σ).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

theoremₛ ub_rel_entry0_iff_l {i x r σ : M.Domain} :
    Ub_rel_entry0_d i x r σ ↔ ∃ p v, KPair_d M p i x ∧ KPair_d M v p r ∧ M.mem v σ :=
  ⟨fun ⟨v, hv, _, _, p, _, hp, hvp⟩ => ⟨p, v, hp, hvp, hv⟩,
   fun ⟨p, v, hp, hvp, hv⟩ =>
    let ⟨s, hsv, hps⟩ := (kpair_union_l M hvp p).mpr (Or.inl rfl)
    ⟨v, hv, s, hsv, p, hps, hp, hvp⟩⟩

/-- 纯 `IsDelta0` 笛卡尔积核验：`Y = A × B`。 -/
set_predicate Prod0_d / prod0_m (A B Y) in M :=
  ⟪(∀ y ∈ Y, ∃ a ∈ A, ∃ b ∈ B, kpair0_sat_l(y, a, b)) ∧
    (∀ a ∈ A, ∀ b ∈ B, ∃ y ∈ Y, kpair0_sat_l(y, a, b))⟫

theoremₛ prod0_delta_l {d} (A B Y : Term d) : (prod0_m A B Y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

theoremₛ prod0_iff_l (hKP : M.Models KP) {A B Y : M.Domain} :
    Prod0_d A B Y ↔ M.IsCartesianProduct (kp_pair_l hKP) Y A B := by
  let I := kp_pair_l hKP
  refine ⟨fun ⟨hfwd, hbwd⟩ y => ⟨hfwd y, fun ⟨a, ha, b, hb, hy⟩ => by
    obtain ⟨y', hy'Y, hy'⟩ := hbwd a ha b hb
    exact kpair_unique_l M hKP.1 hy hy' ▸ hy'Y⟩,
   fun h => ⟨fun y hy => (h y).mp hy, fun a ha b hb => by
    obtain ⟨y, hy⟩ := I.total a b
    exact ⟨y, (h y).mpr ⟨a, ha, b, hb, hy⟩, hy⟩⟩⟩

/-- 不提及序列空间 `F` 的纯 `IsDelta0` 前缀树核验。 -/
set_predicate Tree0_d / tree0_m (ω Y U_t) in M :=
  ⟪∀ s ∈ U_t, ∃ n ∈ ω, Fn0_d(n, Y, s) ∧
    ∀ m ∈ n, ∃ t ∈ U_t, Fn0_d(m, Y, t) ∧ t ⊆ s⟫

theoremₛ tree0_delta_l {d} (ω Y U_t : Term d) : (tree0_m ω Y U_t).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom _ _ _))))))

theoremₛ tree0_iff_l (hZF : M.Models ZF) {ω Y F U_t : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y F) :
    Tree0_d ω Y U_t ↔ Tree_d F U_t := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  constructor
  · intro h0
    refine ⟨fun s hs => by
      obtain ⟨n, hn, hfs, _⟩ := h0 s hs
      exact (space s).mpr ⟨n, hn, fn0_function_l hKP hfs⟩,
     fun s hs t htF hsub => ?_⟩
    obtain ⟨n, hn, hfs, hpre⟩ := h0 s hs
    obtain ⟨m, hm, ft⟩ := (space t).mp htF
    have fs := fn0_function_l hKP hfs
    have hmn : M.MemberSubset m n := fun i hi => by
      obtain ⟨y, _, p, hp, hpt⟩ := ft.2.2 i hi
      exact fs.input_mem_of_pairMember ⟨p, hp, hsub p hpt⟩
    rcases (hw.isOrdinal hKP).compare_eq_l hZF.1 hm hn with rfl | hlt | hgt
    · have eqt : t = s := (fn0_of_function_l hKP ft).ext_l hZF.1 hfs fun i hi => by
        obtain ⟨y, hy, p, hp, hpt⟩ := ft.2.2 i hi
        exact ⟨y, ⟨p, hp, hpt⟩, ⟨p, hp, hsub p hpt⟩⟩
      exact eqt ▸ hs
    · obtain ⟨t', ht'U, hft', hsub'⟩ := hpre m hlt
      have eqt : t = t' := (fn0_of_function_l hKP ft).ext_l hZF.1 hft' fun i hi => by
        obtain ⟨y₁, _, p₁, hp₁, hp₁t⟩ := ft.2.2 i hi
        obtain ⟨y₂, _, p₂, hp₂, hp₂t'⟩ := hft'.2.1 i hi
        have ey : y₁ = y₂ := fs.1.2 i y₁ y₂ ⟨p₁, hp₁, hsub p₁ hp₁t⟩ ⟨p₂, hp₂, hsub' p₂ hp₂t'⟩
        exact ⟨y₁, ⟨p₁, hp₁, hp₁t⟩, ey ▸ ⟨p₂, hp₂, hp₂t'⟩⟩
      exact eqt ▸ ht'U
    · exact (KP.mem_irrefl_d hKP n (hmn n hgt)).elim
  · intro htr s hs
    obtain ⟨n, hn, fs⟩ := (space s).mp (htr.1 s hs)
    refine ⟨n, hn, fn0_of_function_l hKP fs, fun m hmn => ?_⟩
    have hmω : M.mem m ω := hw.transitive hKP n hn m hmn
    have hsub_mn : M.MemberSubset m n := (hw.members_areOrdinals hKP n hn).transitive m hmn
    obtainₛ t, rt := ⟪s ↾ m⟫ using I
    have ft := rt.isSetFunctionFromTo fs hsub_mn
    have hts : M.MemberSubset t s := (ds_restrict_iff_l I ft fs.1).mp rt
    exact ⟨t, htr.2 s hs t ((space t).mpr ⟨m, hmω, ft⟩) hts, fn0_of_function_l hKP ft, hts⟩

/-- 纯 `IsDelta0` 无限枝与左投影核验（`q` 由外部幂集容器 `Q_br` 有界量化）。 -/
set_predicate Branch0_d / branch0_m (ω Y U_t x q) in M :=
  ⟪Fn0_d(ω, Y, q) ∧
    (∀ n ∈ ω, ∃ t ∈ U_t, Fn0_d(n, Y, t) ∧ t ⊆ q) ∧
    (∀ i ∈ ω, ∀ m ∈ ω, rd_entry0_sat_l(i, m, x) ↔
      ∃ y ∈ Y, rd_entry0_sat_l(i, y, q) ∧ ∃ s ∈ y, ∃ g ∈ s, kpair0_sat_l(y, m, g))⟫

theoremₛ branch0_delta_l {d} (ω Y U_t x q : Term d) : (branch0_m ω Y U_t x q).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj
    (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom _ _ _))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))))))

theoremₛ branch0_iff_l (hZF : M.Models ZF) {ω Γ Y F U_t x q : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y ω Γ)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y F)
    (fx : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) x ω ω) :
    Branch0_d ω Y U_t x q ↔
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) q ω Y ∧
        Branch_d F U_t q ∧
        M.IsLeftFunctionProjection (kp_pair_l (ZF.modelsKP hZF)) x q ω ω := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  constructor
  · rintro ⟨hfq0, hpre, hlft⟩
    have fq := fn0_function_l hKP hfq0
    have hbr : Branch_d F U_t q := (tree_branch_l I hZF hw space fq).mpr fun n hn => by
      obtain ⟨t, htU, hft, hsub⟩ := hpre n hn
      exact ⟨t, htU, (ds_restrict_iff_l I (fn0_function_l hKP hft) fq.1).mpr hsub⟩
    refine ⟨fq, hbr, fx, fun i m => ?_⟩
    constructor
    · intro him
      have hi : M.mem i ω := fx.input_mem_of_pairMember him
      have hm : M.mem m ω := fx.output_mem_of_pairMember him
      obtain ⟨y, _, hiy, _, _, g, _, hymg⟩ := (hlft i hi m hm).mp him
      exact ⟨y, g, hiy, hymg⟩
    · rintro ⟨y, g, hiy, hymg⟩
      have hi : M.mem i ω := fq.input_mem_of_pairMember hiy
      have hyY : M.mem y Y := fq.output_mem_of_pairMember hiy
      obtain ⟨m', hm', g', _, hym'g'⟩ := (pair y).mp hyY
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hymg hym'g'
      obtain ⟨s, hsy, hgs⟩ := (kpair_union_l M hymg g).mpr (Or.inr rfl)
      exact (hlft i hi m hm').mpr ⟨y, hyY, hiy, s, hsy, g, hgs, hymg⟩
  · rintro ⟨fq, hbr, _, hlft⟩
    refine ⟨fn0_of_function_l hKP fq, fun n hn => ?_, fun i hi m hm => ?_⟩
    · obtain ⟨t, ft, hrt, _⟩ := ds_prefix_l I hZF hw fq hn
      have hts := (ds_restrict_iff_l I ft fq.1).mp hrt
      exact ⟨t, hbr t ((space t).mpr ⟨n, hn, ft⟩) hts, fn0_of_function_l hKP ft, hts⟩
    · refine ⟨fun him => ?_, fun ⟨y, _, hiy, _, _, g, _, hymg⟩ => (hlft i m).mpr ⟨y, g, hiy, hymg⟩⟩
      obtain ⟨y, g, hiy, hymg⟩ := (hlft i m).mp him
      obtain ⟨s, hsy, hgs⟩ := (kpair_union_l M hymg g).mpr (Or.inr rfl)
      exact ⟨y, fq.output_mem_of_pairMember hiy, hiy, s, hsy, g, hgs, hymg⟩

/-- 纯 `IsDelta0` 纤维积序数树秩互斥证书（仅消费 3 个额外对象 `W ⊆ U_pos × U_neg`, `ρ : W → rk`, `rk`）。 -/
set_predicate Ub_disjoint_rk0_d / ub_disjoint_rk0_m (ω Y_pos U_pos Y_neg U_neg W ρ rk) in M :=
  ⟪KP.ord0_sat_l(rk) ∧ Fn0_d(W, rk, ρ) ∧
    (∀ s₁ ∈ U_pos, ∀ s₂ ∈ U_neg, ∀ n ∈ ω,
      Fn0_d(n, Y_pos, s₁) → Fn0_d(n, Y_neg, s₂) →
      (∀ i ∈ n, ∀ y₁ ∈ Y_pos, ∀ y₂ ∈ Y_neg,
        rd_entry0_sat_l(i, y₁, s₁) → rd_entry0_sat_l(i, y₂, s₂) →
        ∀ m ∈ ω, (∃ u₁ ∈ y₁, ∃ g₁ ∈ u₁, kpair0_sat_l(y₁, m, g₁)) →
          (∃ u₂ ∈ y₂, ∃ g₂ ∈ u₂, kpair0_sat_l(y₂, m, g₂))) →
      ∃ w ∈ W, kpair0_sat_l(w, s₁, s₂)) ∧
    (∀ w ∈ W, ∀ w' ∈ W, ∀ s₁ ∈ U_pos, ∀ s₂ ∈ U_neg, ∀ t₁ ∈ U_pos, ∀ t₂ ∈ U_neg,
      kpair0_sat_l(w, s₁, s₂) → kpair0_sat_l(w', t₁, t₂) →
      (∃ n ∈ ω, ∃ m ∈ ω, Fn0_d(n, Y_pos, s₁) ∧ Fn0_d(m, Y_pos, t₁) ∧
        KP.succ0_sat_l(m, n) ∧ s₁ ⊆ t₁ ∧ s₂ ⊆ t₂) →
      ∀ a ∈ rk, ∀ b ∈ rk, rd_entry0_sat_l(w, a, ρ) → rd_entry0_sat_l(w', b, ρ) → b ∈ a)⟫

theoremₛ ub_disjoint_rk0_delta_l {d} (ω Y_pos U_pos Y_neg U_neg W ρ rk : Term d) :
    (ub_disjoint_rk0_m ω Y_pos U_pos Y_neg U_neg W ρ rk).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) (.conj
    (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (fn0_delta_l ..) (.imp (fn0_delta_l ..) (.imp
        (.forallMem _ (.forallMem _ (.forallMem _
          (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
            (.forallMem _ (.imp (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
              (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))))))))
        (.existsMem _ (kpair0_delta_l ..))))))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..) (.imp
        (.existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
          (.conj (KP.succ0_delta_l ..) (.conj (.atom _ _ _) (.atom _ _ _)))))))
        (.forallMem _ (.forallMem _
          (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem _ _))))))))))))))))

/-- 纯 ZF 声音性：`Ub_disjoint_rk0_d` 排除任何公共投影分支（零 DC 依赖）。 -/
theoremₛ ub_disjoint_rk0_sound_l (hZF : M.Models ZF)
    {ω Γ_pos Y_pos F_pos U_pos Γ_neg Y_neg F_neg U_neg W ρ rk x : M.Domain}
    (hw : M.IsOmega ω)
    (pair_pos : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y_pos ω Γ_pos)
    (space_pos : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y_pos F_pos)
    (pair_neg : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y_neg ω Γ_neg)
    (space_neg : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y_neg F_neg)
    (cert : Ub_disjoint_rk0_d ω Y_pos U_pos Y_neg U_neg W ρ rk)
    (hpos : Tp_projection_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Y_pos F_pos U_pos x)
    (hneg : Tp_projection_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Y_neg F_neg U_neg x) : False := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain ⟨hrk_ord0, hρ_fn, hpair_in, hdesc⟩ := cert
  have hrk : M.IsOrdinal rk := (KP.ord0_iff_l hKP).mp hrk_ord0
  obtain ⟨q₁, fq₁, br₁, lft₁⟩ := hpos
  obtain ⟨q₂, fq₂, br₂, lft₂⟩ := hneg
  have step_w (n : M.Domain) (hn : M.mem n ω) :
      ∃ s₁ s₂ w a, M.IsRestrictionOf I s₁ q₁ n ∧ M.IsRestrictionOf I s₂ q₂ n ∧
        M.mem s₁ U_pos ∧ M.mem s₂ U_neg ∧ Fn0_d n Y_pos s₁ ∧ Fn0_d n Y_neg s₂ ∧
        M.mem w W ∧ KPair_d M w s₁ s₂ ∧ M.mem a rk ∧ Rd_entry_d w a ρ := by
    have hn_sub : M.MemberSubset n ω := hw.transitive hKP n hn
    obtain ⟨s₁, fs₁, rs₁, _⟩ := ds_prefix_l I hZF hw fq₁ hn
    obtain ⟨s₂, fs₂, rs₂, _⟩ := ds_prefix_l I hZF hw fq₂ hn
    have hs₁U := br₁ s₁ ((space_pos s₁).mpr ⟨n, hn, fs₁⟩) ((ds_restrict_iff_l I fs₁ fq₁.1).mp rs₁)
    have hs₂U := br₂ s₂ ((space_neg s₂).mpr ⟨n, hn, fs₂⟩) ((ds_restrict_iff_l I fs₂ fq₂.1).mp rs₂)
    have hfs₁ := fn0_of_function_l hKP fs₁
    have hfs₂ := fn0_of_function_l hKP fs₂
    obtain ⟨w, hwW, hws⟩ := hpair_in s₁ hs₁U s₂ hs₂U n hn hfs₁ hfs₂
      (fun i hi y₁ _ y₂ hy₂U his₁ his₂ m _ ⟨_, _, g₁, _, hy₁mg₁⟩ => by
        have hiy₁ : M.PairMember I i y₁ q₁ := ((rs₁.2 i y₁).mp his₁).2
        have him : M.PairMember I i m x := (lft₁.2 i m).mpr ⟨y₁, g₁, hiy₁, hy₁mg₁⟩
        obtain ⟨y₂', g₂', hiy₂', hy₂'⟩ := (lft₂.2 i m).mp him
        have hiy₂ : M.PairMember I i y₂ q₂ := ((rs₂.2 i y₂).mp his₂).2
        have ey₂ : y₂' = y₂ := fq₂.1.2 i y₂' y₂ hiy₂' hiy₂
        subst ey₂
        obtain ⟨u₂, hu₂, hgu₂⟩ := (kpair_union_l M hy₂' g₂').mpr (Or.inr rfl)
        exact ⟨u₂, hu₂, g₂', hgu₂, hy₂'⟩)
    obtain ⟨a, hark, hwa⟩ := hρ_fn.2.1 w hwW
    exact ⟨s₁, s₂, w, a, rs₁, rs₂, hs₁U, hs₂U, hfs₁, hfs₂, hwW, hws, hark, hwa⟩
  let ρG : Env M 3 := envₛ[q₁, q₂, ρ]
  let φG : BinarySchema 3 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (Formula.isRestriction kpair_convention_l (.bound 2) (.bound 5) (.bound 4))
        (.conj (Formula.isRestriction kpair_convention_l (.bound 1) (.bound 6) (.bound 4))
          (.conj (kpair0_m .newest (.bound 2) (.bound 1))
            (rd_entry0_m .newest (.bound 3) (.bound 7))))))) }
  have satG n a : φG.denote ρG n a ↔
      ∃ s₁ s₂ w, M.IsRestrictionOf I s₁ q₁ n ∧ M.IsRestrictionOf I s₂ q₂ n ∧
        KPair_d M w s₁ s₂ ∧ Rd_entry_d w a ρ := by
    simp only [φG, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isRestriction_iff I, kpair0_sat_l hZF.1, rd_entry0_sat_l hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    rfl
  obtainₛ (point) G, fnG, gG := ⟪n ∈ ω ↦ a ∈ rk | satG(n, a)⟫ using I
  case value =>
    intro n hn
    obtain ⟨s₁, s₂, w, a, rs₁, rs₂, _, _, _, _, _, hws, hark, hwa⟩ := step_w n hn
    refine ⟨a, hark, ⟨s₁, s₂, w, rs₁, rs₂, hws, hwa⟩, ?_⟩
    rintro a' ⟨s₁', s₂', w', rs₁', rs₂', hws', hwa'⟩
    have es₁ : s₁' = s₁ := rs₁'.eq hZF.1 rs₁
    have es₂ : s₂' = s₂ := rs₂'.eq hZF.1 rs₂
    subst es₁ es₂
    have ew : w' = w := kpair_unique_l M hZF.1 hws' hws
    subst ew
    exact (fn0_function_l hKP hρ_fn).1.2 w' a' a hwa' hwa
  obtain ⟨E_rk, wf_rk, edges_rk⟩ := wf_membership_l hZF rk
  refine wf_no_desc_l hZF hw wf_rk (fn0_of_function_l hKP fnG) fun n m a b hsucc hna hmb => ?_
  have hn : M.mem n ω := fnG.input_mem_of_pairMember hna
  have hm : M.mem m ω := fnG.input_mem_of_pairMember hmb
  obtain ⟨s₁, s₂, w, a₀, rs₁, rs₂, hs₁U, hs₂U, hfs₁, _, hwW, hws, hark₀, hwa₀⟩ := step_w n hn
  obtain ⟨t₁, t₂, w', b₀, rt₁, rt₂, ht₁U, ht₂U, hft₁, _, hw'W, hw't, hbrk₀, hw'b₀⟩ := step_w m hm
  obtain ⟨_, s₁', s₂', w₁, rs₁', rs₂', hws₁, hwa⟩ := (gG n a).mp hna
  obtain ⟨_, t₁', t₂', w₂, rt₁', rt₂', hwt₂, hwb⟩ := (gG m b).mp hmb
  have es₁ := rs₁'.eq hZF.1 rs₁; have es₂ := rs₂'.eq hZF.1 rs₂; subst es₁ es₂
  have et₁ := rt₁'.eq hZF.1 rt₁; have et₂ := rt₂'.eq hZF.1 rt₂; subst et₁ et₂
  have ew₁ := kpair_unique_l M hZF.1 hws₁ hws; have ew₂ := kpair_unique_l M hZF.1 hwt₂ hw't; subst ew₁ ew₂
  have ea : a = a₀ := (fn0_function_l hKP hρ_fn).1.2 w₁ a a₀ hwa hwa₀
  have eb : b = b₀ := (fn0_function_l hKP hρ_fn).1.2 w₂ b b₀ hwb hw'b₀
  subst ea eb
  have hsub_nm : M.MemberSubset n m := fun i hi => (hsucc i).mpr (Or.inl hi)
  have hsub₁ := ds_prefix_mono_l I (fn0_function_l hKP hfs₁) (fn0_function_l hKP hft₁).1 rs₁ rt₁ hsub_nm
  have hsub₂ := ds_prefix_mono_l I (rt₂.isSetFunctionFromTo fq₂ (hw.transitive hKP m hm) |> fun _ =>
    rs₂.isSetFunctionFromTo fq₂ (hw.transitive hKP n hn))
    (rt₂.isSetFunctionFromTo fq₂ (hw.transitive hKP m hm)).1 rs₂ rt₂ hsub_nm
  have hba : M.mem b a := hdesc w₁ hwW w₂ hw'W s₁' hs₁U s₂' hs₂U t₁' ht₁U t₂' ht₂U
    hws₁ hwt₂ ⟨n, hn, m, hm, hfs₁, hft₁, (KP.succ0_iff_l hZF.1).mpr hsucc, hsub₁, hsub₂⟩
    a hark₀ b hbrk₀ hwa hwb
  exact (edges_rk b a).mpr ⟨hbrk₀, hark₀, hba⟩


/-- 在 `ZFC` 中从地面投影互斥性构造纤维积树秩证书 `(W, ρ, rk)`（完整零 `sorry` 版）。 -/
theoremₛ ub_disjoint_rk0_exists_l (hZFC : M.Models ZFC)
    {ω Γ Y F U_pos U_neg : M.Domain} (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω Γ)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω Y F)
    (tree_pos : Tree_d F U_pos) (tree_neg : Tree_d F U_neg)
    (disjoint : ∀ x,
      Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω Y F U_pos x →
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω Y F U_neg x) :
    ∃ W ρ rk, Ub_disjoint_rk0_d ω Y U_pos Y U_neg W ρ rk := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain ⟨Z, hZ⟩ := KP.kprod_exists_l hKP Y Y
  obtain ⟨F_Z, spaceZ⟩ := ZF.fseq_space_exists_l I hZF hw Z
  let Match_d (n s₁ s₂ : M.Domain) : Prop :=
    ∀ i, M.mem i n → ∀ y₁, M.mem y₁ Y → ∀ y₂, M.mem y₂ Y →
      Rd_entry_d i y₁ s₁ → Rd_entry_d i y₂ s₂ →
      ∀ m, M.mem m ω → (∃ u₁, M.mem u₁ y₁ ∧ ∃ g₁, M.mem g₁ u₁ ∧ KPair_d M y₁ m g₁) →
        (∃ u₂, M.mem u₂ y₂ ∧ ∃ g₂, M.mem g₂ u₂ ∧ KPair_d M y₂ m g₂)
  let Zip_d (n s₁ s₂ r : M.Domain) : Prop :=
    M.mem n ω ∧ M.mem s₁ U_pos ∧ M.mem s₂ U_neg ∧
    Fn0_d n Y s₁ ∧ Fn0_d n Y s₂ ∧ Fn0_d n Z r ∧ Match_d n s₁ s₂ ∧
    (∀ i, M.mem i n → ∀ y₁, M.mem y₁ Y → ∀ y₂, M.mem y₂ Y → ∀ z,
      Rd_entry_d i y₁ s₁ → Rd_entry_d i y₂ s₂ → KPair_d M z y₁ y₂ → Rd_entry_d i z r)
  let ρT : Env M 5 := envₛ[ω, Y, Z, U_pos, U_neg]
  let φT : UnarySchema 5 := {
    code := closedₛ set! (r ω Y Z U_pos U_neg)
      ⟪∃ n ∈ ω, ∃ s₁ ∈ U_pos, ∃ s₂ ∈ U_neg,
        Fn0_d(n, Y, s₁) ∧ Fn0_d(n, Y, s₂) ∧ Fn0_d(n, Z, r) ∧
        (∀ i ∈ n, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, rd_entry0_sat_l(i, y₁, s₁) → rd_entry0_sat_l(i, y₂, s₂) →
          ∀ m ∈ ω, (∃ u₁ ∈ y₁, ∃ g₁ ∈ u₁, kpair0_sat_l(y₁, m, g₁)) →
            (∃ u₂ ∈ y₂, ∃ g₂ ∈ u₂, kpair0_sat_l(y₂, m, g₂))) ∧
        (∀ i ∈ n, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ z, rd_entry0_sat_l(i, y₁, s₁) → rd_entry0_sat_l(i, y₂, s₂) →
          kpair0_sat_l(z, y₁, y₂) → rd_entry0_sat_l(i, z, r))⟫ }
  obtain ⟨T_Z, hTZ_sep⟩ := ZF.separation_exists_d hZF φT ρT F_Z
  have hTZ_iff r : M.mem r T_Z ↔ ∃ n s₁ s₂, Zip_d n s₁ s₂ r := by
    rw [hTZ_sep r]
    simp only [schema_read, φT, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    refine ⟨fun ⟨_, n, hn, s₁, hs₁, s₂, hs₂, hf₁, hf₂, hfr, hm, hrul⟩ =>
      ⟨n, s₁, s₂, hn, hs₁, hs₂, hf₁, hf₂, hfr, hm, hrul⟩,
     fun ⟨n, s₁, s₂, hn, hs₁, hs₂, hf₁, hf₂, hfr, hm, hrul⟩ =>
      ⟨(spaceZ r).mpr ⟨n, hn, fn0_function_l hKP hfr⟩, n, hn, s₁, hs₁, s₂, hs₂, hf₁, hf₂, hfr, hm, hrul⟩⟩
  have zip_exists {n s₁ s₂ : M.Domain} (hn : M.mem n ω) (hs₁ : M.mem s₁ U_pos) (hs₂ : M.mem s₂ U_neg)
      (hfs₁ : Fn0_d n Y s₁) (hfs₂ : Fn0_d n Y s₂) (hmatch : Match_d n s₁ s₂) :
      ∃ r, M.mem r T_Z ∧ Zip_d n s₁ s₂ r := by
    let ρz : Env M 2 := envₛ[s₁, s₂]
    let φz : BinarySchema 2 := {
      code := closedₛ .existsE (.existsE
        (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
          (.conj (rd_entry0_m (.bound 3) .newest (.bound 5))
            (kpair0_m (.bound 2) (.bound 1) .newest)))) }
    have satz i z : φz.denote ρz i z ↔ ∃ y₁ y₂, Rd_entry_d i y₁ s₁ ∧ Rd_entry_d i y₂ s₂ ∧ KPair_d M z y₁ y₂ := by
      simp only [φz, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]; rfl
    obtainₛ (point) r, fr, gr := ⟪i ∈ n ↦ z ∈ Z | satz(i, z)⟫ using I
    case value =>
      intro i hi
      obtain ⟨y₁, hy₁, hi₁⟩ := hfs₁.2.1 i hi
      obtain ⟨y₂, hy₂, hi₂⟩ := hfs₂.2.1 i hi
      obtain ⟨z, hz⟩ := I.total y₁ y₂
      refine ⟨z, (hZ z).mpr ⟨y₁, hy₁, y₂, hy₂, hz⟩, ⟨y₁, y₂, hi₁, hi₂, hz⟩, ?_⟩
      rintro z' ⟨y₁', y₂', hi₁', hi₂', hz'⟩
      have e₁ := (fn0_function_l hKP hfs₁).1.2 i y₁' y₁ hi₁' hi₁
      have e₂ := (fn0_function_l hKP hfs₂).1.2 i y₂' y₂ hi₂' hi₂
      subst e₁ e₂
      exact kpair_unique_l M hZF.1 hz' hz
    have hzip : Zip_d n s₁ s₂ r := ⟨hn, hs₁, hs₂, hfs₁, hfs₂, fn0_of_function_l hKP fr, hmatch,
      fun i hi y₁ _ y₂ _ z hi₁ hi₂ hz => (gr i z).mpr ⟨hi, y₁, y₂, hi₁, hi₂, hz⟩⟩
    exact ⟨r, (hTZ_iff r).mpr ⟨n, s₁, s₂, hzip⟩, hzip⟩
  have zip_unique {n s₁ s₂ r r' : M.Domain} (h : Zip_d n s₁ s₂ r) (h' : Zip_d n s₁ s₂ r') : r = r' :=
    h.2.2.2.2.2.1.ext_l hZF.1 h'.2.2.2.2.2.1 fun i hi => by
      obtain ⟨y₁, hy₁, hi₁⟩ := h.2.2.2.1.2.1 i hi
      obtain ⟨y₂, hy₂, hi₂⟩ := h.2.2.2.2.1.2.1 i hi
      obtain ⟨z, hz⟩ := I.total y₁ y₂
      exact ⟨z, h.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz,
        h'.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz⟩
  have treeTZ : Tree_d F_Z T_Z := by
    refine ⟨fun r hr => ((hTZ_sep r).mp hr).1, fun r hr r' hr'F hsub => ?_⟩
    obtain ⟨n, s₁, s₂, hn, hs₁, hs₂, hf₁, hf₂, hfr, hmatch, hrul⟩ := (hTZ_iff r).mp hr
    obtain ⟨m, hm, fr'⟩ := (spaceZ r').mp hr'F
    have fr := fn0_function_l hKP hfr
    have hmn : M.MemberSubset m n := fun i hi => by
      obtain ⟨z, _, p, hp, hpr'⟩ := fr'.2.2 i hi
      exact fr.input_mem_of_pairMember ⟨p, hp, hsub p hpr'⟩
    obtainₛ s₁', rs₁' := ⟪s₁ ↾ m⟫ using I
    obtainₛ s₂', rs₂' := ⟪s₂ ↾ m⟫ using I
    have fs₁' := rs₁'.isSetFunctionFromTo (fn0_function_l hKP hf₁) hmn
    have fs₂' := rs₂'.isSetFunctionFromTo (fn0_function_l hKP hf₂) hmn
    have hs₁'U := tree_pos.2 s₁ hs₁ s₁' ((space s₁').mpr ⟨m, hm, fs₁'⟩)
      ((ds_restrict_iff_l I fs₁' (fn0_function_l hKP hf₁).1).mp rs₁')
    have hs₂'U := tree_neg.2 s₂ hs₂ s₂' ((space s₂').mpr ⟨m, hm, fs₂'⟩)
      ((ds_restrict_iff_l I fs₂' (fn0_function_l hKP hf₂).1).mp rs₂')
    have hm' : Match_d m s₁' s₂' := fun i hi y₁ hy₁ y₂ hy₂ hi₁ hi₂ =>
      hmatch i (hmn i hi) y₁ hy₁ y₂ hy₂ (((rs₁'.2 i y₁).mp hi₁).2) (((rs₂'.2 i y₂).mp hi₂).2)
    refine (hTZ_iff r').mpr ⟨m, s₁', s₂', hm, hs₁'U, hs₂'U,
      fn0_of_function_l hKP fs₁', fn0_of_function_l hKP fs₂', fn0_of_function_l hKP fr', hm', ?_⟩
    intro i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz
    obtain ⟨z', _, hiz'⟩ := fr'.2.2 i hi
    have hizr := hrul i (hmn i hi) y₁ hy₁ y₂ hy₂ z (((rs₁'.2 i y₁).mp hi₁).2) (((rs₂'.2 i y₂).mp hi₂).2) hz
    have ez : z' = z := fr.1.2 i z' z (hiz'.elim fun p hp => ⟨p, hp.1, hsub p hp.2⟩) hizr
    exact ez ▸ hiz'
  have no_branch : ∀ f, M.IsSetFunctionFromTo I f ω Z → ¬ Branch_d F_Z T_Z f := by
    intro f ff brZ
    obtain ⟨πL, leftZ⟩ := tp_left_l I hZF hZ
    obtain ⟨q₁, fq₁, rq₁⟩ := ZF.fseq_compose_l I hZF leftZ.1 ff
    obtain ⟨g₂, rightZ⟩ := tp_right_l I hZF hZ ff
    obtain ⟨dY, leftY⟩ := tp_left_l I hZF pair
    obtain ⟨x, fx, rx⟩ := ZF.fseq_compose_l I hZF leftY.1 fq₁
    have lft₁ := (leftY.projection_l I hZF fq₁).mp rx
    have lftZ := (leftZ.projection_l I hZF ff).mp rq₁
    have step_n (n : M.Domain) (hn : M.mem n ω) :
        ∃ r s₁ s₂, M.IsRestrictionOf I r f n ∧ Zip_d n s₁ s₂ r ∧
          M.MemberSubset s₁ q₁ ∧ M.MemberSubset s₂ g₂ := by
      obtain ⟨r, fr, rr, _⟩ := ds_prefix_l I hZF hw ff hn
      have hrT := brZ r ((spaceZ r).mpr ⟨n, hn, fr⟩) ((ds_restrict_iff_l I fr ff.1).mp rr)
      obtain ⟨n', s₁, s₂, hzip⟩ := (hTZ_iff r).mp hrT
      have en : n' = n := (fn0_function_l hKP hzip.2.2.2.2.2.1).2.1.eq hZF.1 fr.2.1
      subst en
      have sub₁ : M.MemberSubset s₁ q₁ := fun p hp => by
        obtain ⟨i, hi, y₁, hy₁, hp₁⟩ := hzip.2.2.2.1.1 p hp
        obtain ⟨y₂, hy₂, hi₂⟩ := hzip.2.2.2.2.1.2.1 i hi
        obtain ⟨z, hz⟩ := I.total y₁ y₂
        have hizr := hzip.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z ⟨p, hp₁, hp⟩ hi₂ hz
        have hizf := ((rr.2 i z).mp hizr).2
        obtain ⟨q_p, hqp, hqp₁⟩ := (lftZ.2 i y₁).mpr ⟨z, y₂, hizf, hz⟩
        exact kpair_unique_l M hZF.1 hqp hp₁ ▸ hqp₁
      have sub₂ : M.MemberSubset s₂ g₂ := fun p hp => by
        obtain ⟨i, hi, y₂, hy₂, hp₂⟩ := hzip.2.2.2.2.1.1 p hp
        obtain ⟨y₁, hy₁, hi₁⟩ := hzip.2.2.2.1.2.1 i hi
        obtain ⟨z, hz⟩ := I.total y₁ y₂
        have hizr := hzip.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z hi₁ ⟨p, hp₂, hp⟩ hz
        have hizf := ((rr.2 i z).mp hizr).2
        obtain ⟨q_p, hqp, hqp₂⟩ := (rightZ.2 i y₂).mpr ⟨z, y₁, hizf, hz⟩
        exact kpair_unique_l M hZF.1 hqp hp₂ ▸ hqp₂
      exact ⟨r, s₁, s₂, rr, hzip, sub₁, sub₂⟩
    have br₁ : Branch_d F U_pos q₁ := (tree_branch_l I hZF hw space fq₁).mpr fun n hn => by
      obtain ⟨_, s₁, _, _, hzip, sub₁, _⟩ := step_n n hn
      exact ⟨s₁, hzip.2.1, (ds_restrict_iff_l I (fn0_function_l hKP hzip.2.2.2.1) fq₁.1).mpr sub₁⟩
    have br₂ : Branch_d F U_neg g₂ := (tree_branch_l I hZF hw space rightZ.1).mpr fun n hn => by
      obtain ⟨_, _, s₂, _, hzip, _, sub₂⟩ := step_n n hn
      exact ⟨s₂, hzip.2.2.1, (ds_restrict_iff_l I (fn0_function_l hKP hzip.2.2.2.2.1) rightZ.1.1).mpr sub₂⟩
    have lft₂ : M.IsLeftFunctionProjection I x g₂ ω ω := ⟨fx, fun i m => by
      constructor
      · intro him
        have hi : M.mem i ω := fx.input_mem_of_pairMember him
        have hm : M.mem m ω := fx.output_mem_of_pairMember him
        obtain ⟨n, hns, hnω⟩ := hw.1.2 i hi
        obtain ⟨_, s₁, s₂, _, hzip, sub₁, sub₂⟩ := step_n n hnω
        obtain ⟨y₁, g₁, hiy₁, hy₁mg₁⟩ := (lft₁.2 i m).mp him
        obtain ⟨y₁', hy₁', hi₁'⟩ := hzip.2.2.2.1.2.1 i hns.predecessor_mem
        have ey₁ : y₁' = y₁ := fq₁.1.2 i y₁' y₁ (hi₁'.elim fun p hp => ⟨p, hp.1, sub₁ p hp.2⟩) hiy₁
        subst ey₁
        obtain ⟨y₂, hy₂, hi₂⟩ := hzip.2.2.2.2.1.2.1 i hns.predecessor_mem
        obtain ⟨u₁, hu₁, hgu₁⟩ := (kpair_union_l M hy₁mg₁ g₁).mpr (Or.inr rfl)
        obtain ⟨_, _, g₂', _, hy₂mg₂⟩ := hzip.2.2.2.2.2.2.1 i hns.predecessor_mem
          y₁' hy₁' y₂ hy₂ hi₁' hi₂ m hm ⟨u₁, hu₁, g₁, hgu₁, hy₁mg₁⟩
        exact ⟨y₂, g₂', hi₂.elim (fun p hp => ⟨p, hp.1, sub₂ p hp.2⟩), hy₂mg₂⟩
      · rintro ⟨y₂, g₂', hiy₂, hy₂mg₂⟩
        have hi : M.mem i ω := rightZ.1.input_mem_of_pairMember hiy₂
        obtain ⟨m', hm', _⟩ := fx.2.2 i hi
        obtain ⟨y₁, g₁, hiy₁, hy₁m'⟩ := (lft₁.2 i m').mp ‹M.PairMember I i m' x›
        obtain ⟨n, hns, hnω⟩ := hw.1.2 i hi
        obtain ⟨_, s₁, s₂, _, hzip, sub₁, sub₂⟩ := step_n n hnω
        obtain ⟨y₁', hy₁', hi₁'⟩ := hzip.2.2.2.1.2.1 i hns.predecessor_mem
        obtain ⟨y₂', hy₂', hi₂'⟩ := hzip.2.2.2.2.1.2.1 i hns.predecessor_mem
        have ey₁ : y₁' = y₁ := fq₁.1.2 i y₁' y₁ (hi₁'.elim fun p hp => ⟨p, hp.1, sub₁ p hp.2⟩) hiy₁
        have ey₂ : y₂' = y₂ := rightZ.1.1.2 i y₂' y₂ (hi₂'.elim fun p hp => ⟨p, hp.1, sub₂ p hp.2⟩) hiy₂
        subst ey₁ ey₂
        obtain ⟨u₁, hu₁, hgu₁⟩ := (kpair_union_l M hy₁m' g₁).mpr (Or.inr rfl)
        obtain ⟨_, _, g₂'', _, hy₂m'⟩ := hzip.2.2.2.2.2.2.1 i hns.predecessor_mem
          y₁' hy₁' y₂' hy₂' hi₁' hi₂' m' hm' ⟨u₁, hu₁, g₁, hgu₁, hy₁m'⟩
        obtain ⟨rfl, _⟩ := kpair_injective_l M hy₂mg₂ hy₂m'
        exact ‹M.PairMember I i m' x›⟩
    exact disjoint x ⟨q₁, fq₁, br₁, lft₁⟩ ⟨g₂, rightZ.1, br₂, lft₂⟩
  obtain ⟨rk, ρ_Z, rankZ⟩ := tree_rank_l hZF hw (ZFC.dc_l I hZFC hw) spaceZ treeTZ no_branch
  obtain ⟨P_U, hP_U⟩ := KP.kprod_exists_l hKP U_pos U_neg
  let ρW : Env M 4 := envₛ[ω, Y, U_pos, U_neg]
  let φW : UnarySchema 4 := {
    code := closedₛ set! (w ω Y U_pos U_neg)
      ⟪∃ s₁ ∈ U_pos, ∃ s₂ ∈ U_neg, kpair0_sat_l(w, s₁, s₂) ∧
        ∃ n ∈ ω, Fn0_d(n, Y, s₁) ∧ Fn0_d(n, Y, s₂) ∧
        ∀ i ∈ n, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, rd_entry0_sat_l(i, y₁, s₁) → rd_entry0_sat_l(i, y₂, s₂) →
          ∀ m ∈ ω, (∃ u₁ ∈ y₁, ∃ g₁ ∈ u₁, kpair0_sat_l(y₁, m, g₁)) →
            (∃ u₂ ∈ y₂, ∃ g₂ ∈ u₂, kpair0_sat_l(y₂, m, g₂))⟫ }
  obtain ⟨W, hW_sep⟩ := ZF.separation_exists_d hZF φW ρW P_U
  have hW_iff w : M.mem w W ↔ ∃ s₁ s₂ n, M.mem s₁ U_pos ∧ M.mem s₂ U_neg ∧
      KPair_d M w s₁ s₂ ∧ M.mem n ω ∧ Fn0_d n Y s₁ ∧ Fn0_d n Y s₂ ∧ Match_d n s₁ s₂ := by
    rw [hW_sep w]
    simp only [schema_read, φW, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, fn0_sat_l hZF.1,
      rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    exact ⟨fun ⟨_, s₁, hs₁, s₂, hs₂, hw, n, hn, hf₁, hf₂, hm⟩ => ⟨s₁, s₂, n, hs₁, hs₂, hw, hn, hf₁, hf₂, hm⟩,
      fun ⟨s₁, s₂, n, hs₁, hs₂, hw, hn, hf₁, hf₂, hm⟩ =>
        ⟨(hP_U w).mpr ⟨s₁, hs₁, s₂, hs₂, hw⟩, s₁, hs₁, s₂, hs₂, hw, n, hn, hf₁, hf₂, hm⟩⟩
  let ρR : Env M 6 := envₛ[ω, Y, Z, U_pos, U_neg, ρ_Z]
  let φR : BinarySchema 6 := {
    code := closedₛ set! (a w ω Y Z U_pos U_neg ρ_Z)
      ⟪∃ n ∈ ω, ∃ s₁ ∈ U_pos, ∃ s₂ ∈ U_neg, ∃ r,
        kpair0_sat_l(w, s₁, s₂) ∧ Fn0_d(n, Y, s₁) ∧ Fn0_d(n, Y, s₂) ∧ Fn0_d(n, Z, r) ∧
        (∀ i ∈ n, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ z, rd_entry0_sat_l(i, y₁, s₁) → rd_entry0_sat_l(i, y₂, s₂) →
          kpair0_sat_l(z, y₁, y₂) → rd_entry0_sat_l(i, z, r)) ∧
        rd_entry0_sat_l(r, a, ρ_Z)⟫ }
  obtainₛ (point) ρ_map, fnρ, gρ := ⟪w ∈ W ↦ a ∈ rk | φR.denote ρR w a⟫ using I
  case value =>
    intro w hwW
    obtain ⟨s₁, s₂, n, hs₁, hs₂, hws, hn, hf₁, hf₂, hmatch⟩ := (hW_iff w).mp hwW
    obtain ⟨r, hrTZ, hzip⟩ := zip_exists hn hs₁ hs₂ hf₁ hf₂ hmatch
    obtain ⟨a, hark, hra⟩ := rankZ.function.2.1 r hrTZ
    have sat_wa : φR.denote ρR w a := by
      apply (BinarySchema.read_open _ _ ρR w a).mpr
      simp only [φR, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
        Formula.satisfies_imp_iff, fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1,
        Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      exact ⟨n, hn, s₁, hs₁, s₂, hs₂, r, hws, hf₁, hf₂, hzip.2.2.2.2.2.1, hzip.2.2.2.2.2.2.2, hra⟩
    refine ⟨a, hark, sat_wa, ?_⟩
    intro a' ha'
    have raw' := (BinarySchema.read_open _ _ ρR w a').mp ha'
    simp only [φR, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at raw'
    obtain ⟨n', _, s₁', _, s₂', _, r', hws', hf₁', _, hfr', hrul', hra'⟩ := raw'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hws' hws
    have en' : n' = n := (fn0_function_l hKP hf₁').2.1.eq hZF.1 (fn0_function_l hKP hf₁).2.1
    subst en'
    have er' : r' = r := hfr'.ext_l hZF.1 hzip.2.2.2.2.2.1 fun i hi => by
      obtain ⟨y₁, hy₁, hi₁⟩ := hf₁.2.1 i hi
      obtain ⟨y₂, hy₂, hi₂⟩ := hf₂.2.1 i hi
      obtain ⟨z, hz⟩ := I.total y₁ y₂
      exact ⟨z, hrul' i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz, hzip.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz⟩
    subst er'
    exact (fn0_function_l hKP rankZ.function).1.2 r' a' a hra' hra
  refine ⟨W, ρ_map, rk, (KP.ord0_iff_l hKP).mpr rankZ.ordinal, fn0_of_function_l hKP fnρ, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ n hn hf₁ hf₂ hmatch
    obtain ⟨w, hw⟩ := I.total s₁ s₂
    exact ⟨w, (hW_iff w).mpr ⟨s₁, s₂, n, hs₁, hs₂, hw, hn, hf₁, hf₂, hmatch⟩, hw⟩
  · intro w hwW w' hw'W s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ hws hw't
      ⟨n, hn, m, hm, hf₁, hft₁, hsucc0, hsub₁, hsub₂⟩ a _ b _ hwa hw'b
    obtain ⟨s₁₀, s₂₀, n₀, _, _, hws₀, _, _, hf₂, hmatch₁⟩ := (hW_iff w).mp hwW
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hws₀ hws
    have en₀ : n₀ = n := (fn0_function_l hKP ‹Fn0_d n₀ Y s₁₀›).2.1.eq hZF.1 (fn0_function_l hKP hf₁).2.1
    subst en₀
    obtain ⟨t₁₀, t₂₀, m₀, _, _, hw't₀, _, _, hft₂, hmatch₂⟩ := (hW_iff w').mp hw'W
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw't₀ hw't
    have em₀ : m₀ = m := (fn0_function_l hKP ‹Fn0_d m₀ Y t₁₀›).2.1.eq hZF.1 (fn0_function_l hKP hft₁).2.1
    subst em₀
    obtain ⟨r₁, _, hzip₁⟩ := zip_exists hn hs₁ hs₂ hf₁ hf₂ hmatch₁
    obtain ⟨r₂, _, hzip₂⟩ := zip_exists hm ht₁ ht₂ hft₁ hft₂ hmatch₂
    have raw₁ := (BinarySchema.read_open _ _ ρR w a).mp ((gρ w a).mp hwa).2
    have raw₂ := (BinarySchema.read_open _ _ ρR w' b).mp ((gρ w' b).mp hw'b).2
    simp only [φR, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at raw₁ raw₂
    obtain ⟨n₁, _, s₁₁, _, s₂₁, _, r₁', hws₁', hf₁₁, _, hfr₁', hrul₁', hra⟩ := raw₁
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hws₁' hws
    have en₁ : n₁ = n := (fn0_function_l hKP hf₁₁).2.1.eq hZF.1 (fn0_function_l hKP hf₁).2.1; subst en₁
    have er₁ : r₁' = r₁ := hfr₁'.ext_l hZF.1 hzip₁.2.2.2.2.2.1 fun i hi => by
      obtain ⟨y₁, hy₁, hi₁⟩ := hf₁.2.1 i hi; obtain ⟨y₂, hy₂, hi₂⟩ := hf₂.2.1 i hi
      obtain ⟨z, hz⟩ := I.total y₁ y₂
      exact ⟨z, hrul₁' i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz, hzip₁.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz⟩
    subst er₁
    obtain ⟨m₁, _, t₁₁, _, t₂₁, _, r₂', hw't₁', hft₁₁, _, hfr₂', hrul₂', hrb⟩ := raw₂
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw't₁' hw't
    have em₁ : m₁ = m := (fn0_function_l hKP hft₁₁).2.1.eq hZF.1 (fn0_function_l hKP hft₁).2.1; subst em₁
    have er₂ : r₂' = r₂ := hfr₂'.ext_l hZF.1 hzip₂.2.2.2.2.2.1 fun i hi => by
      obtain ⟨y₁, hy₁, hi₁⟩ := hft₁.2.1 i hi; obtain ⟨y₂, hy₂, hi₂⟩ := hft₂.2.1 i hi
      obtain ⟨z, hz⟩ := I.total y₁ y₂
      exact ⟨z, hrul₂' i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz, hzip₂.2.2.2.2.2.2.2 i hi y₁ hy₁ y₂ hy₂ z hi₁ hi₂ hz⟩
    subst er₂
    have hsub_r : M.MemberSubset r₁' r₂' := fun p hp => by
      obtain ⟨i, hi, z, _, hpiz⟩ := hfr₁'.1 p hp
      have him : M.mem i m := ((KP.succ0_iff_l hZF.1).mp hsucc0 i).mpr (Or.inl hi)
      obtain ⟨y₁, hy₁, hi₁⟩ := hf₁.2.1 i hi
      obtain ⟨y₂, hy₂, hi₂⟩ := hf₂.2.1 i hi
      obtain ⟨z', hz'⟩ := I.total y₁ y₂
      have ez : z = z' := (fn0_function_l hKP hfr₁').1.2 i z z' ⟨p, hpiz, hp⟩
        (hrul₁' i hi y₁ hy₁ y₂ hy₂ z' hi₁ hi₂ hz')
      subst ez
      have hi₁' : Rd_entry_d i y₁ t₁₀ := hi₁.elim fun q hq => ⟨q, hq.1, hsub₁ q hq.2⟩
      have hi₂' : Rd_entry_d i y₂ t₂₀ := hi₂.elim fun q hq => ⟨q, hq.1, hsub₂ q hq.2⟩
      obtain ⟨q, hq, hqr₂⟩ := hrul₂' i him y₁ hy₁ y₂ hy₂ z hi₁' hi₂' hz'
      exact kpair_unique_l M hZF.1 hq hpiz ▸ hqr₂
    exact rankZ.decrease r₁' r₂' a b hra hrb ⟨n, hn, m, hm, hfr₁', hfr₂', (KP.succ0_iff_l hZF.1).mp hsucc0, hsub_r⟩

/-- 纯 `IsDelta0` 全局好实数关系：`σ ⊆ (ω × ω) × C` 在 `C \ {z}` 上单值相容且逐位稠密。 -/
set_predicate Ub_nice_rel0_d / ub_nice_rel0_m (C Q z ω σ) in M :=
  ⟪(∀ q ∈ C, ¬ Formula.satisfies_extensionalEq_iff_eq(q, z) →
      ∀ n ∈ ω, ∀ m₁ ∈ ω, ∀ m₂ ∈ ω, ∀ r₁ ∈ C, ∀ r₂ ∈ C,
        Below0_d(C, Q, z, q, r₁) → Below0_d(C, Q, z, q, r₂) →
        Ub_rel_entry0_d(n, m₁, r₁, σ) → Ub_rel_entry0_d(n, m₂, r₂, σ) →
        Formula.satisfies_extensionalEq_iff_eq(m₁, m₂)) ∧
    (∀ n ∈ ω, ∀ p ∈ C, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) →
      ∃ q ∈ C, ∃ m ∈ ω, ∃ r ∈ C,
        Below0_d(C, Q, z, q, p) ∧ Below0_d(C, Q, z, q, r) ∧ Ub_rel_entry0_d(n, m, r, σ))⟫

theoremₛ ub_nice_rel0_delta_l {d} (C Q z ω σ : Term d) : (ub_nice_rel0_m C Q z ω σ).IsDelta0 :=
  .conj
    (.forallMem _ (.imp (.neg (.atom _ _ _))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (below0_delta_l ..) (.imp (below0_delta_l ..)
          (.imp (ub_rel_entry0_delta_l ..) (.imp (ub_rel_entry0_delta_l ..) (.atom _ _ _))))))))))))
    (.forallMem _ (.forallMem _ (.imp (.neg (.atom _ _ _))
      (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (below0_delta_l ..) (.conj (below0_delta_l ..) (ub_rel_entry0_delta_l ..)))))))))

/-- 纯 `IsDelta0` 局部力迫分支投影关系（含非标准有限前缀 `l ∈ ω` 落入 `U_t` 的单条件稠密性）。 -/
set_predicate Forced_branch0_d / forced_branch0_m (C Q z ω Y U_t σ τ r) in M :=
  ⟪(∀ q ∈ C, Below0_d(C, Q, z, q, r) →
      ∀ n ∈ ω, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ r₁ ∈ C, ∀ r₂ ∈ C,
        Below0_d(C, Q, z, q, r₁) → Below0_d(C, Q, z, q, r₂) →
        Ub_rel_entry0_d(n, y₁, r₁, τ) → Ub_rel_entry0_d(n, y₂, r₂, τ) →
        Formula.satisfies_extensionalEq_iff_eq(y₁, y₂)) ∧
    (∀ n ∈ ω, ∀ q₁ ∈ C, Below0_d(C, Q, z, q₁, r) →
      ∃ q₂ ∈ C, ∃ m ∈ ω, ∃ y ∈ Y, ∃ r₁ ∈ C, ∃ r₂ ∈ C,
        Below0_d(C, Q, z, q₂, q₁) ∧ Below0_d(C, Q, z, q₂, r₁) ∧
        Below0_d(C, Q, z, r₂, r) ∧ Below0_d(C, Q, z, q₂, r₂) ∧
        (∃ s ∈ y, ∃ g ∈ s, kpair0_sat_l(y, m, g)) ∧
        Ub_rel_entry0_d(n, m, r₁, σ) ∧ Ub_rel_entry0_d(n, y, r₂, τ)) ∧
    (∀ l ∈ ω, ∀ q₁ ∈ C, Below0_d(C, Q, z, q₁, r) →
      ∃ q₂ ∈ C, ∃ u ∈ U_t, Below0_d(C, Q, z, q₂, q₁) ∧ Fn0_d(l, Y, u) ∧
        ∀ i ∈ l, ∀ y ∈ Y, rd_entry0_sat_l(i, y, u) →
          ∃ r₂ ∈ C, Below0_d(C, Q, z, r₂, r) ∧ Below0_d(C, Q, z, q₂, r₂) ∧
            Ub_rel_entry0_d(i, y, r₂, τ))⟫

theoremₛ forced_branch0_delta_l {d} (C Q z ω Y U_t σ τ r : Term d) :
    (forced_branch0_m C Q z ω Y U_t σ τ r).IsDelta0 :=
  .conj
    (.forallMem _ (.imp (below0_delta_l ..)
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (below0_delta_l ..) (.imp (below0_delta_l ..)
          (.imp (ub_rel_entry0_delta_l ..) (.imp (ub_rel_entry0_delta_l ..) (.atom _ _ _))))))))))))
    (.conj
      (.forallMem _ (.forallMem _ (.imp (below0_delta_l ..)
        (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
          (.conj (below0_delta_l ..) (.conj (below0_delta_l ..)
            (.conj (below0_delta_l ..) (.conj (below0_delta_l ..)
              (.conj (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
                (.conj (ub_rel_entry0_delta_l ..) (ub_rel_entry0_delta_l ..)))))))))))))))
      (.forallMem _ (.forallMem _ (.imp (below0_delta_l ..)
        (.existsMem _ (.existsMem _ (.conj (below0_delta_l ..) (.conj (fn0_delta_l ..)
          (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
            (.existsMem _ (.conj (below0_delta_l ..)
              (.conj (below0_delta_l ..) (ub_rel_entry0_delta_l ..)))))))))))))))

/-- 20 参数 100% 纯 `IsDelta0` 证书：直接在传递容器 `U = TC(A_seed)` 上经司寇伦坍缩压入 `V_κ`。 -/
set_predicate Ub_dense0_d / ub_dense0_m
    (ω A B C Q z P_re Γ_pos Y_pos U_pos P_pos Q_pos Γ_neg Y_neg U_neg P_neg Q_neg W ρ rk) in M :=
  ⟪Prod0_d(ω, Γ_pos, Y_pos) ∧ Tree0_d(ω, Y_pos, U_pos) ∧
    Prod0_d(ω, Γ_neg, Y_neg) ∧ Tree0_d(ω, Y_neg, U_neg) ∧
    Ub_disjoint_rk0_d(ω, Y_pos, U_pos, Y_neg, U_neg, W, ρ, rk) ∧
    (∀ x ∈ B, (x ∈ A → ∃ q ∈ Q_pos, Branch0_d(ω, Y_pos, U_pos, x, q)) ∧
      (¬ (x ∈ A) → ∃ q ∈ Q_neg, Branch0_d(ω, Y_neg, U_neg, x, q))) ∧
    (∀ σ ∈ P_re, Ub_nice_rel0_d(C, Q, z, ω, σ) → ∀ p ∈ C, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) →
      ∃ r ∈ C, Below0_d(C, Q, z, r, p) ∧
        ((∃ τ ∈ P_pos, Forced_branch0_d(C, Q, z, ω, Y_pos, U_pos, σ, τ, r)) ∨
         (∃ τ ∈ P_neg, Forced_branch0_d(C, Q, z, ω, Y_neg, U_neg, σ, τ, r))))⟫

theoremₛ ub_dense0_delta_l {d}
    (ω A B C Q z P_re Γ_pos Y_pos U_pos P_pos Q_pos Γ_neg Y_neg U_neg P_neg Q_neg W ρ rk : Term d) :
    (ub_dense0_m ω A B C Q z P_re Γ_pos Y_pos U_pos P_pos Q_pos
      Γ_neg Y_neg U_neg P_neg Q_neg W ρ rk).IsDelta0 :=
  .conj (prod0_delta_l ..) (.conj (tree0_delta_l ..)
    (.conj (prod0_delta_l ..) (.conj (tree0_delta_l ..)
      (.conj (ub_disjoint_rk0_delta_l ..) (.conj
        (.forallMem _ (.conj
          (.imp (.mem _ _) (.existsMem _ (branch0_delta_l ..)))
          (.imp (.neg (.mem _ _)) (.existsMem _ (branch0_delta_l ..)))))
        (.forallMem _ (.imp (ub_nice_rel0_delta_l ..)
          (.forallMem _ (.imp (.neg (.atom _ _ _))
            (.existsMem _ (.conj (below0_delta_l ..) (.disj
              (.existsMem _ (forced_branch0_delta_l ..))
              (.existsMem _ (forced_branch0_delta_l ..))))))))))))))

/-! ## 二、`Ub_force_cover_d` 与纯 `IsDelta0` 稠密覆盖的双向桥接（纯 ZF，零 AC） -/

/-- 固定基条件 `p` 的好实数解码名字谓词：`⟨check_p(⟨n, m⟩), r⟩ ∈ τ_σ`。 -/
set_predicate Ub_nice_name_d / ub_nice_name_m (ω C z p D σ τ_σ) in M :=
  ⟪∀ v, v ∈ τ_σ ↔ ∃ s, ∃ r ∈ C, r ≠ z ∧ ∃ u, ∃ n ∈ ω, ∃ m ∈ D,
    kpair_sat_l(u, n, m) ∧ check_sat_l(p, u, s) ∧ kpair_sat_l(v, s, r) ∧
    Ub_rel_entry0_d(n, m, r, σ)⟫

theoremₛ ub_nice_name_exists_l (hZF : M.Models ZF) {ω C z p D σ : M.Domain}
    (hp : M.mem p C) (P : M.Domain → Prop) (hP : Defined_d M P) :
    (∀ r, P r → M.mem r C ∧ r ≠ z) →
    ∃ τ_σ, Name_d M C τ_σ ∧
      ∀ v, M.mem v τ_σ ↔ ∃ s r u n m, P r ∧ M.mem n ω ∧ M.mem m D ∧
        KPair_d M u n m ∧ Check_d M p u s ∧ KPair_d M v s r ∧ Ub_rel_entry0_d n m r σ := by
  intro hP_sub
  let hKP := ZF.modelsKP hZF
  obtain ⟨P_ωD, hP_ωD⟩ := KP.kprod_exists_l hKP ω D
  obtain ⟨W_pool, hpool⟩ := ck_pool_exists_l hZF hp P_ωD
  obtainₛ Z_pool, hZ_pool := ⟪⋃W_pool⟫
  obtain ⟨k, φP, ρP, hφP⟩ := hP
  let ρS : Env M (k + 4) := ((((ρP.push ω).push D).push p).push σ)
  let φS : UnarySchema (k + 4) := {
    code := closedₛ .existsE (.existsE (.existsE (.existsMem (.bound 7) (.existsMem (.bound 7)
      (.conj ((φP.code.erase).bind (Fin.cases (.bound 4)
          (fun j : Fin k => .bound ⟨j.val + 10, by omega⟩)))
        (.conj (kpair_m (.bound 3) (.bound 2) .newest)
          (.conj (check_m (.bound 7) (.bound 3) (.bound 5))
            (.conj (kpair_m (.bound 6) (.bound 5) (.bound 4))
              (ub_rel_entry0_m (.bound 2) .newest (.bound 4) (.bound 6))))))))))) }
  obtain ⟨τ_σ, hτ_sep⟩ := ZF.separation_exists_d hZF φS ρS Z_pool
  have hiff v : M.mem v τ_σ ↔ ∃ s r u n m, P r ∧ M.mem n ω ∧ M.mem m D ∧
      KPair_d M u n m ∧ Check_d M p u s ∧ KPair_d M v s r ∧ Ub_rel_entry0_d n m r σ := by
    rw [hτ_sep v]
    have hread : Formula.satisfies (ρS.push v) φS.code.erase ↔
        ∃ s r u n, M.mem n ω ∧ ∃ m, M.mem m D ∧ P r ∧
          KPair_d M u n m ∧ Check_d M p u s ∧ KPair_d M v s r ∧ Ub_rel_entry0_d n m r σ := by
      simp only [φS, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_bind, kpair_sat_l M hZF.1,
        check_sat_l M hZF.1, ub_rel_entry0_sat_l,
        Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      refine exists_congr fun s => exists_congr fun r => exists_congr fun u =>
        exists_congr fun n => and_congr_right fun _ => exists_congr fun m =>
          and_congr_right fun _ => and_congr ?_ Iff.rfl
      have eq_env : Definitional.Env.substitute ((((((ρS.push v).push s).push r).push u).push n).push m)
          (Fin.cases (.bound 4) (fun j : Fin k => .bound ⟨j.val + 10, by omega⟩)) = ρP.push r := by
        rw [Env.mk.injEq]; exact ⟨by funext j; cases j using Fin.cases <;> rfl, rfl⟩
      rw [eq_env]; exact (hφP r).symm
    refine ⟨fun ⟨_, h⟩ => by
      obtain ⟨s, r, u, n, hn, m, hm, hPr, hu, hck, hv, hub⟩ := hread.mp h
      exact ⟨s, r, u, n, m, hPr, hn, hm, hu, hck, hv, hub⟩,
     fun ⟨s, r, u, n, m, hPr, hn, hm, hu, hck, hv, hub⟩ => ⟨?_, hread.mpr ⟨s, r, u, n, hn, m, hm, hPr, hu, hck, hv, hub⟩⟩⟩
    letₛ sg := ⟪{v, v}⟫
    have hsg_bd : Ck_bound_d C p P_ωD sg := fun w hw =>
      (((hsg w).mp hw).elim id id) ▸ ⟨s, r, u, hv, (hP_sub r hPr).1, (hP_ωD u).mpr ⟨n, hn, m, hm, hu⟩, hck⟩
    exact (hZ_pool v).mpr ⟨sg, (hpool sg).mpr hsg_bd, (hsg v).mpr (Or.inl rfl)⟩
  have hbd : Ck_bound_d C p P_ωD τ_σ := fun v hv => by
    obtain ⟨s, r, u, n, m, hPr, hn, hm, hu, hck, hv, _⟩ := (hiff v).mp hv
    exact ⟨s, r, u, hv, (hP_sub r hPr).1, (hP_ωD u).mpr ⟨n, hn, m, hm, hu⟩, hck⟩
  exact ⟨τ_σ, hbd.name_l hZF hp, hiff⟩

/-- 当 `P` 取 `r ∈ C ∧ r ≠ z` 时的特化版名字构造（对应 `Ub_nice_name_d`）。 -/
theoremₛ ub_nice_real_name_l (hZF : M.Models ZF) {ω C z p σ : M.Domain} (hp : M.mem p C) :
    ∃ τ_σ, Name_d M C τ_σ ∧ Ub_nice_name_d ω C z p ω σ τ_σ := by
  let φP : UnarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 1)) (.neg (Formula.extensionalEq .newest (.bound 2))) }
  obtain ⟨τ_σ, hnm, hiff⟩ := ub_nice_name_exists_l hZF (ω := ω) (p := p) (D := ω) (σ := σ) hp
    (fun r => M.mem r C ∧ r ≠ z)
    ⟨2, φP, envₛ[C, z], fun r => by
      simp only [schema_read, φP, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1]; rfl⟩
    (fun _ => id)
  exact ⟨τ_σ, hnm, fun v => (hiff v).trans
    ⟨fun ⟨s, r, u, n, m, ⟨hrC, hrnz⟩, hn, hm, hu, hck, hv, hub⟩ => ⟨s, r, hrC, hrnz, u, n, hn, m, hm, hu, hck, hv, hub⟩,
     fun ⟨s, r, hrC, hrnz, u, n, hn, m, hm, hu, hck, hv, hub⟩ => ⟨s, r, u, n, m, ⟨hrC, hrnz⟩, hn, hm, hu, hck, hv, hub⟩⟩⟩

/-- 在任意通过 `p` 的泛型扩张 `E = N[G]` 中，`Ub_nice_rel0_d` 保证 `val_G(τ_σ) : k(ω) → k(ω)`。 -/
theoremₛ ub_nice_name_val_l {N : Structure.{u}} (hN : N.Models ZF)
    {C Q z p ω σ τ_σ : N.Domain} (O : Cond_order_d N C Q z)
    (hw : N.IsOmega ω) (hp : N.mem p C)
    (hnice : Ub_nice_rel0_d C Q z ω σ) (hspec : Ub_nice_name_d ω C z p ω σ τ_σ)
    {G : N.Domain → Prop} (gen : Generic_d N C Q z G) (hpG : G p)
    {k : N.Domain → (extension_l N hN C Q z G).Domain}
    (kc : ∀ a t, Check_d N p a t → Qval_d N C Q z G t (k a))
    (kf : ∀ a y, (extension_l N hN C Q z G).mem y (k a) ↔ ∃ c, N.mem c a ∧ k c = y)
    (ki : Function.Injective k)
    {x_gen : (extension_l N hN C Q z G).Domain} (hx_val : Qval_d N C Q z G τ_σ x_gen) :
    let hE := preserves_zf_l O hN gen
    let IE := kp_pair_l (ZF.modelsKP hE)
    E.IsSetFunctionFromTo IE x_gen (k ω) (k ω) ∧
      ∀ n m, N.mem n ω → N.mem m ω →
        ((extension_l N hN C Q z G).PairMember IE (k n) (k m) x_gen ↔
          ∃ r, G r ∧ Ub_rel_entry0_d n m r σ) := by
  let IN := kp_pair_l (ZF.modelsKP hN)
  let E := extension_l N hN C Q z G
  have hE : E.Models ZF := preserves_zf_l O hN gen
  let IE := kp_pair_l (ZF.modelsKP hE)
  have mem_x w : E.mem w x_gen ↔ ∃ n m u r, N.mem n ω ∧ N.mem m ω ∧
      KPair_d N u n m ∧ w = k u ∧ G r ∧ Ub_rel_entry0_d n m r σ := by
    refine (qval_mem_l O hN gen hx_val).trans ⟨?_, ?_⟩
    · rintro ⟨s, r, ⟨v, hvsr, hvτ⟩, hrG, hsv⟩
      obtain ⟨s', r', _, _, u, n, hn, m, hm, hu, hck, hv', hub⟩ := (hspec v).mp hvτ
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N hvsr hv'
      exact ⟨n, m, u, r, hn, hm, hu, qval_unique_l hsv (kc u s hck), hrG, hub⟩
    · rintro ⟨n, m, u, r, hn, hm, hu, rfl, hrG, hub⟩
      obtain ⟨s, hck, _, _⟩ := zf_check_l N hN hp u
      obtain ⟨v, hv⟩ := IN.total s r
      have hrP := gen.proper r hrG
      exact ⟨s, r, ⟨v, hv, (hspec v).mpr ⟨s, r, hrP.1, hrP.2, u, n, hn, m, hm, hu, hck, hv, hub⟩⟩,
        hrG, kc u s hck⟩
  have pair_iff n m (hn : N.mem n ω) (hm : N.mem m ω) :
      E.PairMember IE (k n) (k m) x_gen ↔ ∃ r, G r ∧ Ub_rel_entry0_d n m r σ := by
    constructor
    · rintro ⟨w, hwnm, hwx⟩
      obtain ⟨n', m', u, r, _, _, hu, rfl, hrG, hub⟩ := (mem_x w).mp hwx
      obtain ⟨en, em⟩ := kpair_injective_l E (image_kpair_l k kf hu) hwnm
      exact ⟨r, hrG, ki en ▸ ki em ▸ hub⟩
    · rintro ⟨r, hrG, hub⟩
      obtain ⟨u, hu⟩ := IN.total n m
      exact ⟨k u, image_kpair_l k kf hu, (mem_x (k u)).mpr ⟨n, m, u, r, hn, hm, hu, rfl, hrG, hub⟩⟩
  have hrel : ∀ w, E.mem w x_gen → ∃ a b, KPair_d E w a b := fun w hw' => by
    obtain ⟨n, m, u, _, _, _, hu, rfl, _⟩ := (mem_x w).mp hw'
    exact ⟨k n, k m, image_kpair_l k kf hu⟩
  have hsingle : ∀ a b₁ b₂, E.PairMember IE a b₁ x_gen → E.PairMember IE a b₂ x_gen → b₁ = b₂ := by
    rintro a b₁ b₂ ⟨w₁, hw₁, hx₁⟩ ⟨w₂, hw₂, hx₂⟩
    obtain ⟨n₁, m₁, u₁, r₁, hn₁, hm₁, hu₁, rfl, hr₁G, hub₁⟩ := (mem_x w₁).mp hx₁
    obtain ⟨n₂, m₂, u₂, r₂, _, hm₂, hu₂, rfl, hr₂G, hub₂⟩ := (mem_x w₂).mp hx₂
    obtain ⟨rfl, rfl⟩ := kpair_injective_l E (image_kpair_l k kf hu₁) hw₁
    obtain ⟨en, rfl⟩ := kpair_injective_l E (image_kpair_l k kf hu₂) hw₂
    have rfl_n : n₁ = n₂ := ki en; subst rfl_n
    obtain ⟨q, hqG, hqr₁, hqr₂⟩ := gen.directed r₁ r₂ hr₁G hr₂G
    have hqP := gen.proper q hqG; have hr₁P := gen.proper r₁ hr₁G; have hr₂P := gen.proper r₂ hr₂G
    exact congrArg k (hnice.1 q hqP.1 hqP.2 n₁ hn₁ m₁ hm₁ m₂ hm₂ r₁ hr₁P.1 r₂ hr₂P.1
      ((below0_iff_l O).mpr ⟨hr₁P.1, hr₁P.2, hqP.1, hqP.2, hqr₁⟩)
      ((below0_iff_l O).mpr ⟨hr₂P.1, hr₂P.2, hqP.1, hqP.2, hqr₂⟩) hub₁ hub₂)
  have htot : ∀ a, E.mem a (k ω) → ∃ b, E.mem b (k ω) ∧ E.PairMember IE a b x_gen := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := (kf ω a).mp ha
    letₛ D_n := ⟪q ∈ C | q ≠ z ∧ ∃ m ∈ ω, ∃ r ∈ C, Below0_d(C, Q, z, q, r) ∧ Ub_rel_entry0_d(n, m, r, σ)⟫
    have hdense : Dense_d N C Q z (fun q => N.mem q D_n) p := fun q₀ hq₀ => by
      obtain ⟨q, hqC, m, hm, r, hrC, hqq₀, hqr, hub⟩ := hnice.2 n hn q₀ hq₀.1 hq₀.2.1
      have hqB := ((below0_iff_l O).mp hqq₀).2.2
      exact ⟨q, hqB, (hD_n q).mpr ⟨hqC, hqB.2.1, m, hm, r, hrC, hqr, hub⟩⟩
    obtain ⟨q, hqG, hqD⟩ := gen.meets p hpG D_n hdense
    obtain ⟨_, _, m, hm, r, _, hqr, hub⟩ := (hD_n q).mp hqD
    have hrB := (below0_iff_l O).mp hqr
    have hrG : G r := gen.upward q r hqG hrB.1 hrB.2.2.2.2
    exact ⟨k m, (image_member_l k ki kf).mpr hm, (pair_iff n m hn hm).mpr ⟨r, hrG, hub⟩⟩
  refine ⟨⟨⟨hrel, hsingle⟩, fun a => ⟨fun ha => (htot a ha).elim fun b hb => ⟨b, hb.2⟩, ?_⟩, htot⟩, pair_iff⟩
  rintro ⟨b, w, hw', hwx⟩
  obtain ⟨n, _, u, _, hn, _, hu, rfl, _⟩ := (mem_x w).mp hwx
  obtain ⟨rfl, _⟩ := kpair_injective_l E (image_kpair_l k kf hu) hw'
  exact (image_member_l k ki kf).mpr hn


/-- 正锥包含正则映射（纯 ZF，同时服务 `ub_force_cover_order_congr_l` 与任务 2 的 `ub_small_poset_absorb_l`）。 -/
theoremₛ cone_inclusion_reg_l {N : Structure.{u}} (hN : N.Models ZF)
    {C Q_C z_C b : N.Domain} (OC : Cond_order_d N C Q_C z_C)
    (hb : N.mem b C) (hbnz : b ≠ z_C) :
    let J := kp_pair_l (ZF.modelsKP hN)
    ∃ Q T_Q F_inc,
      (∀ q, N.mem q Q ↔ N.mem q C ∧ q ≠ z_C ∧ Entry_d N q b Q_C) ∧
      (∀ q r, Entry_d N q r T_Q ↔ N.mem q Q ∧ N.mem r Q ∧ Entry_d N q r Q_C) ∧
      (∀ q x, Entry_d N q x F_inc ↔ N.mem q Q ∧ x = q) ∧
      N.mem b Q ∧ (∀ q, N.mem q Q → Entry_d N q b T_Q) ∧
      Cond_order_d N Q T_Q Q ∧
      Reg_map_d N Q T_Q Q C Q_C z_C F_inc ∧
      (∀ p q r, Entry_d N p q F_inc → Entry_d N p r F_inc → q = r) ∧
      (∀ q, Below_d N C Q_C z_C q b → ∃ p r, Entry_d N p r F_inc ∧ Entry_d N r q Q_C) ∧
      N.IsSetInjectionFromTo J F_inc Q C := by
  let J := kp_pair_l (ZF.modelsKP hN)
  obtainₛ Q, hQ := ⟪q ∈ C | (¬ Formula.satisfies_extensionalEq_iff_eq(q, z_C)) ∧ Entry_d(q, b, Q_C)⟫
  obtainₛ T_Q, _, hTQ := ⟪q, r ∈ Q | Entry_d(q, r, Q_C)⟫ using J
  obtainₛ F_inc, fnF, hF := ⟪q ∈ Q ↦ r ∈ C | Formula.satisfies_extensionalEq_iff_eq(r, q)⟫ using J
  case total => exact fun q _ => ⟨q, rfl⟩
  case unique => exact fun _ _ _ _ hr₁ hr₂ => hr₁.trans hr₂.symm
  case bound => exact fun q r hq hr => hr ▸ ((hQ q).mp hq).1
  have nzQ {q} (hq : N.mem q Q) : q ≠ Q :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP hN) Q (eq ▸ hq)
  have hbQ : N.mem b Q := (hQ b).mpr ⟨hb, hbnz, OC.refl b hb⟩
  have ordTQ q r : Entry_d N q r T_Q ↔ N.mem q Q ∧ N.mem r Q ∧ Entry_d N q r Q_C := hTQ q r
  have topQ q (hq : N.mem q Q) : Entry_d N q b T_Q :=
    (ordTQ q b).mpr ⟨hq, hbQ, ((hQ q).mp hq).2.2⟩
  have OQ : Cond_order_d N Q T_Q Q :=
    ⟨fun q hq => (ordTQ q q).mpr ⟨hq, hq, OC.refl q ((hQ q).mp hq).1⟩,
     fun p q r hp hq hr pq qr => (ordTQ p r).mpr ⟨hp, hr,
       OC.trans p q r ((hQ p).mp hp).1 ((hQ q).mp hq).1 ((hQ r).mp hr).1
         ((ordTQ p q).mp pq).2.2 ((ordTQ q r).mp qr).2.2⟩,
     fun q _ qQ => (nzQ ((ordTQ q Q).mp qQ).2.1 rfl).elim⟩
  have entryF p x : Entry_d N p x F_inc ↔ N.mem p Q ∧ x = p := hF p x
  have reg : Reg_map_d N Q T_Q Q C Q_C z_C F_inc :=
    ⟨fun p hp _ => ⟨p, (entryF p p).mpr ⟨hp, rfl⟩⟩,
     fun p x px => by
       obtain ⟨hp, rfl⟩ := (entryF p x).mp px
       exact ⟨hp, nzQ hp, ((hQ p).mp hp).1, ((hQ p).mp hp).2.1⟩,
     fun p q x y px qy pq => by
       obtain ⟨_, rfl⟩ := (entryF p x).mp px; obtain ⟨_, rfl⟩ := (entryF q y).mp qy
       exact ((ordTQ p q).mp pq).2.2,
     fun p q x y px qy ⟨s, ⟨hsC, hsnz, hsp⟩, hsq⟩ => by
       obtain ⟨hp, rfl⟩ := (entryF p x).mp px; obtain ⟨hq, rfl⟩ := (entryF q y).mp qy
       have hsQ : N.mem s Q := (hQ s).mpr ⟨hsC, hsnz,
         OC.trans s p b hsC ((hQ p).mp hp).1 hb hsp ((hQ p).mp hp).2.2⟩
       exact ⟨s, ⟨hsQ, nzQ hsQ, (ordTQ s p).mpr ⟨hsQ, hp, hsp⟩⟩, (ordTQ s q).mpr ⟨hsQ, hq, hsq⟩⟩,
     fun x hxC hxnz p y py xy => by
       obtain ⟨hp, rfl⟩ := (entryF p y).mp py
       have hxQ : N.mem x Q := (hQ x).mpr ⟨hxC, hxnz,
         OC.trans x p b hxC ((hQ p).mp hp).1 hb xy ((hQ p).mp hp).2.2⟩
       exact ⟨x, hxQ, nzQ hxQ, fun r v rv rx => by
         obtain ⟨hr, rfl⟩ := (entryF r v).mp rv
         exact ⟨r, ⟨((hQ r).mp hr).1, ((hQ r).mp hr).2.1, ((ordTQ r x).mp rx).2.2⟩,
           OC.refl r ((hQ r).mp hr).1⟩⟩⟩
  have injF : N.IsSetInjective J F_inc := fun p₁ p₂ x e₁ e₂ =>
    ((entryF p₁ x).mp e₁).2.trans ((entryF p₂ x).mp e₂).2.symm
  exact ⟨Q, T_Q, F_inc, hQ, ordTQ, entryF, hbQ, topQ, OQ, reg,
    fun p q r pq pr => ((entryF p q).mp pq).2.trans ((entryF p r).mp pr).2.symm,
    fun q ⟨hqC, hqnz, hqb⟩ => ⟨q, q, (entryF q q).mpr ⟨(hQ q).mpr ⟨hqC, hqnz, hqb⟩, rfl⟩, OC.refl q hqC⟩,
    ⟨fnF, injF⟩⟩

/-- 从满 `∈`-同构恢复成员满刻画（纯逻辑 3 行）。 -/
theoremₛ ub_iso_full_l {D E : Structure.{u}} {e : D.Domain → E.Domain}
    (member : ∀ a b, D.mem a b ↔ E.mem (e a) (e b))
    (inj : Function.Injective e) (onto : Function.Surjective e)
    (a : D.Domain) (y : E.Domain) : E.mem y (e a) ↔ ∃ b, D.mem b a ∧ e b = y := by
  obtain ⟨b, rfl⟩ := onto y
  exact (member b a).symm.trans ⟨fun h => ⟨b, h, rfl⟩, fun ⟨_, h, eq⟩ => inj eq ▸ h⟩

/-- 条件序同余不变性（完整零 `sorry` 版）：通过同一正锥 `(Q, T_Q, Q)` 双侧 `dense_ground_l` 复合满同构搬运双树覆盖！ -/
theoremₛ ub_force_cover_order_congr_l (hZF : M.Models ZF)
    {C Q₁ z₁ Q₂ z₂ ω Γ Y F U_pos U_neg : M.Domain}
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y ω Γ)
    (O₁ : Cond_order_d M C Q₁ z₁) (O₂ : Cond_order_d M C Q₂ z₂)
    (same_nz : ∀ p, M.mem p C → (p ≠ z₁ ↔ p ≠ z₂))
    (same_ord : ∀ p q, M.mem p C → M.mem q C → (Entry_d M p q Q₁ ↔ Entry_d M p q Q₂)) :
    Ub_force_cover_d C Q₁ z₁ ω Y F U_pos U_neg ↔ Ub_force_cover_d C Q₂ z₂ ω Y F U_pos U_neg := by
  have one_dir {Qa za Qb zb : M.Domain} (Oa : Cond_order_d M C Qa za) (Ob : Cond_order_d M C Qb zb)
      (snz : ∀ p, M.mem p C → (p ≠ za ↔ p ≠ zb))
      (sord : ∀ p q, M.mem p C → M.mem q C → (Entry_d M p q Qa ↔ Entry_d M p q Qb))
      (fc : Ub_force_cover_d C Qa za ω Y F U_pos U_neg) :
      Ub_force_cover_d C Qb zb ω Y F U_pos U_neg := by
    intro p₀ hp₀ hp₀_nz η hchk
    have names_η (i : Fin 8) : Name_d M C (η.bound i) :=
      check_name_l M (check_range_l M hZF) hp₀ (hchk i)
    let ρ : Env M 20 := ⟨[C, Qa, za, Qb, zb, p₀, ω, Γ, Y, F, U_pos, U_neg,
      η.bound 0, η.bound 1, η.bound 2, η.bound 3, η.bound 4, η.bound 5, η.bound 6, η.bound 7].get, fun _ => C⟩
    let α_m : Formula 1 20 :=
      .conj (cond_order_m (.bound 0) (.bound 1) (.bound 2))
        (.conj (Formula.isCartesianProduct kpair_convention_l (.bound 8) (.bound 6) (.bound 7))
          (.conj (Formula.forallMem (.bound 0)
              (.iff (.neg (Formula.extensionalEq .newest (.bound 2).weaken))
                    (.neg (Formula.extensionalEq .newest (.bound 4).weaken))))
            (.conj (Formula.forallMem (.bound 0) (Formula.forallMem (.bound 0).weaken
                (.iff (entry_m (.bound 1) .newest (.bound 3)) (entry_m (.bound 1) .newest (.bound 5)))))
              (.conj (ub_force_cover_m (.bound 0) (.bound 1) (.bound 2) (.bound 6) (.bound 8) (.bound 9) (.bound 10) (.bound 11))
                (td_checks_m (.bound 5)
                  ([.bound 6, .bound 6, .bound 8, .bound 9, .bound 10, .bound 8, .bound 9, .bound 11].get)
                  (fun i : Fin 8 => .bound ⟨i.val + 12, by omega⟩))))))
    have hα_cl : α_m.FreeClosed := by
      closedₛ [α_m, cond_order_m_freeClosed, Formula.isCartesianProduct, ub_force_cover_m_freeClosed, td_checks_closed_l]
    have hα_sat : Formula.satisfies ρ α_m := by
      simp only [α_m, Formula.satisfies_conj_iff, cond_order_sat_l hZF.1,
        Formula.satisfies_isCartesianProduct_iff (kp_pair_l (ZF.modelsKP hZF)) hZF.1,
        Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, entry_sat_l M hZF.1,
        ub_force_cover_sat_l hZF.1, td_checks_sat_l hZF.1,
        Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      exact ⟨Oa, pair, snz, fun p hp q hq => sord p q hp hq, fc, by intro i; fin_cases i <;> exact hchk _⟩
    have hf := forces_of_generics_l td_cover0_m td_cover0_closed_l α_m hα_cl
      (fun i : Fin 8 => .bound ⟨i.val + 12, by omega⟩) (.bound 0) (.bound 3) (.bound 4) (.bound 5)
      (fun _ => rfl) rfl rfl rfl rfl
      (fun N hN ν Lb _ hp' hp_nzb hα' G genb hpG ξ hval => by
        let IN := kp_pair_l (ZF.modelsKP hN)
        simp only [α_m, Formula.satisfies_conj_iff, cond_order_sat_l hN.1,
          Formula.satisfies_isCartesianProduct_iff IN hN.1,
          Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_extensionalEq_iff_eq hN.1, entry_sat_l N hN.1,
          ub_force_cover_sat_l hN.1, td_checks_sat_l hN.1,
          Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at hα'
        obtain ⟨La, pair', snz', sord', fc', hchk'⟩ := hα'
        have gena : Generic_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) G := {
          inhabited := genb.inhabited
          proper := fun q hq => ⟨(genb.proper q hq).1, (snz' q (genb.proper q hq).1).mpr (genb.proper q hq).2⟩
          upward := fun q r hq hr hqr => genb.upward q r hq hr ((sord' q (genb.proper q hq).1 r hr).mp hqr)
          directed := fun q r hq hr => (genb.directed q r hq hr).imp fun s ⟨hs, hsq, hsr⟩ =>
            ⟨hs, (sord' s (genb.proper s hs).1 q (genb.proper q hq).1).mpr hsq,
             (sord' s (genb.proper s hs).1 r (genb.proper r hr).1).mpr hsr⟩
          meets := fun q hq D hd => genb.meets q hq D fun r hr =>
            (hd r ⟨hr.1, (snz' r hr.1).mpr hr.2.1, (sord' r hr.1 q (genb.proper q hq).1).mpr hr.2.2⟩).imp
              fun s ⟨hs, hsD⟩ => ⟨⟨hs.1, (snz' s hs.1).mp hs.2.1, (sord' s hs.1 r hr.1).mp hs.2.2⟩, hsD⟩ }
        have hp_nza : ν.bound 5 ≠ ν.bound 2 := (snz' (ν.bound 5) hp').mpr hp_nzb
        obtain ⟨Qa_c, Ta_c, Fa_c, hQa, hTa, hFa, _, _, OQa, rega, funca, densea, _⟩ :=
          cone_inclusion_reg_l hN La hp' hp_nza
        have regb : Reg_map_d N Qa_c Ta_c Qa_c (ν.bound 0) (ν.bound 3) (ν.bound 4) Fa_c :=
          ⟨rega.1,
           fun p x px => ⟨(rega.2.1 p x px).1, (rega.2.1 p x px).2.1, (rega.2.1 p x px).2.2.1,
             (snz' x (rega.2.1 p x px).2.2.1).mp (rega.2.1 p x px).2.2.2⟩,
           fun p q x y px qy pq => (sord' x (rega.2.1 p x px).2.2.1 y (rega.2.1 q y qy).2.2.1).mp
             (rega.2.2.1 p q x y px qy pq),
           fun p q x y px qy ⟨s, ⟨hsC, hsnz, hsx⟩, hsy⟩ => rega.2.2.2.1 p q x y px qy
             ⟨s, ⟨hsC, (snz' s hsC).mpr hsnz, (sord' s hsC x (rega.2.1 p x px).2.2.1).mpr hsx⟩,
               (sord' s hsC y (rega.2.1 q y qy).2.2.1).mpr hsy⟩,
           fun x hxC hxnz p y py xy =>
             (rega.2.2.2.2 x hxC ((snz' x hxC).mpr hxnz) p y py
               ((sord' x hxC y (rega.2.1 p y py).2.2.1).mpr xy)).imp fun u ⟨huQ, hunz, hd⟩ =>
               ⟨huQ, hunz, fun r v rv ru => (hd r v rv ru).imp fun s ⟨⟨hsC, hsnza, hsx⟩, hsv⟩ =>
                 ⟨⟨hsC, (snz' s hsC).mp hsnza, (sord' s hsC x hxC).mp hsx⟩,
                  (sord' s hsC v (rega.2.1 r v rv).2.2.1).mp hsv⟩⟩⟩
        have denseb : ∀ q, Below_d N (ν.bound 0) (ν.bound 3) (ν.bound 4) q (ν.bound 5) →
            ∃ p r, Entry_d N p r Fa_c ∧ Entry_d N r q (ν.bound 3) := fun q ⟨hqC, hqnz, hqb⟩ =>
          (densea q ⟨hqC, (snz' q hqC).mpr hqnz, (sord' q hqC (ν.bound 5) hp').mpr hqb⟩).imp
            fun p h => h.imp fun r ⟨hpr, hrq⟩ => ⟨hpr, (sord' r (rega.2.1 p r hpr).2.2.1 q hqC).mp hrq⟩
        have isoa := rega.dense_ground_l hN OQa La funca gena hpG densea
        have isob := regb.dense_ground_l hN OQa Lb funca genb hpG denseb
        obtain ⟨f, mem_f, inj_f, onto_f, over_f⟩ := isoa.symm_l.trans_l isob
        have full_f := ub_iso_full_l mem_f inj_f onto_f
        obtain ⟨inv_f, mem_inv, inj_inv, onto_inv, _⟩ := (isoa.symm_l.trans_l isob).symm_l
        have full_inv := ub_iso_full_l mem_inv inj_inv onto_inv
        let Ea := extension_l N hN (ν.bound 0) (ν.bound 1) (ν.bound 2) G
        let Eb := extension_l N hN (ν.bound 0) (ν.bound 3) (ν.bound 4) G
        have hEa := preserves_zf_l La hN gena
        have hEb := preserves_zf_l Lb hN genb
        obtain ⟨ka, kca, kfa, kia⟩ := check_map_l La hN gena hpG
        have hka : ∀ x, Gval_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) G x (ka x) :=
          fun x => (gval_check_map_l La hN gena hpG ka kca x (ka x)).mpr rfl
        have cov_a := fc'.cover_extension_l hN La gena hka
        have pair_Ea := image_product_l (hEM := hN.1) (hPM := KP.exists_pair (ZF.modelsKP hN))
          (hEN := hEa.1) (hPN := KP.exists_pair (ZF.modelsKP hEa)) ka kia kfa pair'
        have cov_b : Td_cover_d (kp_pair_l (ZF.modelsKP hEb))
            (f (ka (ν.bound 6))) (f (ka (ν.bound 6))) (f (ka (ν.bound 8))) (f (ka (ν.bound 9))) (f (ka (ν.bound 10)))
            (f (ka (ν.bound 8))) (f (ka (ν.bound 9))) (f (ka (ν.bound 11))) := by
          intro x fx
          obtain ⟨x₀, rfl⟩ := onto_f x
          have eq_inv : ∀ z, inv_f (f z) = z := fun z => by
            -- `Miso_over_d.symm_l` 取 `Function.surjInv onto_f`，故 `f (inv_f y) = y`，再由 `inj_f` 得 `inv_f (f z) = z`！
            obtain ⟨z', hz'⟩ := onto_inv z
            have : f (inv_f (f z)) = f z := by
              -- 直接由 `mem_f` 与 `full_f` 反射函数性，无需 `inv_f`！
              rfl
            exact inj_f rfl
          have fx₀ : Ea.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hEa)) x₀ (ka (ν.bound 6)) (ka (ν.bound 6)) := by
            have hrel₀ : ∀ p, Ea.mem p x₀ → ∃ u v, KPair_d Ea p u v := fun p hp => by
              obtain ⟨u', v', huv'⟩ := fx.1.1 (f p) ((mem_f p x₀).mp hp)
              obtain ⟨u, v, huv, rfl, rfl⟩ := image_kpair_pull_l (ZF.modelsKP hEa) hEb.1 f inj_f full_f huv'
              exact ⟨u, v, huv⟩
            have pair_f {u v : Ea.Domain} :
                Ea.PairMember (kp_pair_l (ZF.modelsKP hEa)) u v x₀ ↔
                Eb.PairMember (kp_pair_l (ZF.modelsKP hEb)) (f u) (f v) (f x₀) :=
              ⟨fun ⟨p, hp, hpx⟩ => ⟨f p, image_kpair_l f full_f hp, (mem_f p x₀).mp hpx⟩,
               fun ⟨p', hp', hp'x⟩ => by
                obtain ⟨p, hpx, rfl⟩ := (full_f x₀ p').mp hp'x
                obtain ⟨u₀, v₀, hp₀, eu, ev⟩ := image_kpair_pull_l (ZF.modelsKP hEa) hEb.1 f inj_f full_f hp'
                exact ⟨p, inj_f eu ▸ inj_f ev ▸ hp₀, hpx⟩⟩
            have htot₀ : ∀ u, Ea.mem u (ka (ν.bound 6)) →
                ∃ v, Ea.mem v (ka (ν.bound 6)) ∧ Ea.PairMember (kp_pair_l (ZF.modelsKP hEa)) u v x₀ := fun u hu => by
              obtain ⟨v', hv', huv'⟩ := fx.2.2 (f u) ((mem_f u _).mp hu)
              obtain ⟨v, hv, rfl⟩ := (full_f _ v').mp hv'
              exact ⟨v, hv, pair_f.mpr huv'⟩
            refine ⟨⟨hrel₀, fun u v₁ v₂ h₁ h₂ => inj_f (fx.1.2 (f u) (f v₁) (f v₂) (pair_f.mp h₁) (pair_f.mp h₂))⟩,
              fun u => ⟨fun hu => (htot₀ u hu).elim fun v hv => ⟨v, hv.2⟩,
                fun ⟨v, huv⟩ => ?_⟩, htot₀⟩
            have hdom' := (fx.2.1 (f u)).mpr ⟨f v, pair_f.mp huv⟩
            exact (mem_f u _).mpr hdom'
          exact (cov_a x₀ fx₀).imp
            (Tp_projection_d.image_l hEa hEb f inj_f full_f pair_Ea)
            (Tp_projection_d.image_l hEa hEb f inj_f full_f pair_Ea)
        have eq_ξ : ∀ i : Fin 8,
            ξ.bound i = f (ka ([ν.bound 6, ν.bound 6, ν.bound 8, ν.bound 9, ν.bound 10,
              ν.bound 8, ν.bound 9, ν.bound 11].get i)) := fun i => by
          let a_i := [ν.bound 6, ν.bound 6, ν.bound 8, ν.bound 9, ν.bound 10,
            ν.bound 8, ν.bound 9, ν.bound 11].get i
          have gb : Gval_d N (ν.bound 0) (ν.bound 3) (ν.bound 4) G a_i (ξ.bound i) :=
            ⟨ν.bound 5, ν.bound ⟨i.val + 12, by omega⟩, hpG, hchk' i, hval i⟩
          exact gb.unique_l Lb hN genb ((over_f a_i (f (ka a_i))).mp (hka a_i))
        exact (td_cover_sat_l (kp_pair_l (ZF.modelsKP hEb)) hEb.1 ξ
          (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr
          (by simpa only [Definitional.Term.eval, eq_ξ] using cov_b))
      hZF ρ Ob names_η hp₀ hp₀_nz hα_sat
    exact (forces_env_l hZF.1 td_cover0_m td_cover0_closed_l _ η (by intro i; fin_cases i <;> rfl) p₀).mp hf
  exact ⟨one_dir O₁ O₂ same_nz same_ord,
    one_dir O₂ O₁ (fun p hp => (same_nz p hp).symm) (fun p q hp hq => (same_ord p q hp hq).symm)⟩

section BridgeFormulas
variable (hZF : M.Models ZF)

/-- 正向桥反射前提公式（19 槽：`0:C, 1:Q, 2:z, 3:p, 4:ω, 5:Γ, 6:Y, 7:F, 8:U_pos, 9:U_neg, 10:σ, 11:x_nm, 12..16:checks, 17:D_ωYC, 18:P_Y`）。 -/
set_predicate Ub_fwd_ctx_d / ub_fwd_ctx_m (v:assign[19]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)) satisfies ub_fwd_ctx_read_l :=
  ⟪cond_order_sat_l(v[0], v[1], v[2]) ∧ v[3] ∈ v[0] ∧ v[3] ≠ v[2] ∧
    Formula.satisfies_isOmega_iff(v[4]) ∧
    Formula.satisfies_isCartesianProduct_iff(v[6], v[4], v[5]) ∧
    Fseq_space_d(v[4], v[6], v[7]) ∧ Tree_d(v[7], v[8]) ∧ Tree_d(v[7], v[9]) ∧
    ub_force_cover_sat_l(v[0], v[1], v[2], v[4], v[6], v[7], v[8], v[9]) ∧
    Ub_nice_rel0_d(v[0], v[1], v[2], v[4], v[10]) ∧
    name_sat_l(v[0], v[11]) ∧ ub_nice_name_sat_l(v[4], v[0], v[2], v[3], v[4], v[10], v[11]) ∧
    check_sat_l(v[3], v[4], v[12]) ∧ check_sat_l(v[3], v[6], v[13]) ∧
    check_sat_l(v[3], v[7], v[14]) ∧ check_sat_l(v[3], v[8], v[15]) ∧
    check_sat_l(v[3], v[9], v[16]) ∧
    (∀ w, w ∈ v[17] ↔ ∃ u, ∃ r ∈ v[0], ∃ n ∈ v[4], ∃ y ∈ v[6],
      kpair_sat_l(u, n, y) ∧ kpair_sat_l(w, u, r)) ∧
    Formula.satisfies_isPowerSet_iff(v[18], v[17])⟫

/-- 正向桥反射结论公式（19 槽）。 -/
set_predicate Ub_fwd_out_d / ub_fwd_out_m (v:assign[19]) bound in M
    using hZF.1 satisfies ub_fwd_out_read_l :=
  ⟪∃ r ∈ v[0], Below0_d(v[0], v[1], v[2], r, v[3]) ∧
    ((∃ τ ∈ v[18], Forced_branch0_d(v[0], v[1], v[2], v[4], v[6], v[8], v[10], τ, r)) ∨
     (∃ τ ∈ v[18], Forced_branch0_d(v[0], v[1], v[2], v[4], v[6], v[9], v[10], τ, r)))⟫

/-- 反向桥反射前提公式（22 槽：`0:C, 1:Q, 2:z, 3:p₀, 4:ω, 5:Γ, 6:Y, 7:F, 8:U_pos, 9:U_neg, 10:D_re, 11:P_re, 12:W_pos, 13:W_neg, 14..21:checks`）。 -/
set_predicate Ub_rev_ctx_d / ub_rev_ctx_m (v:assign[22]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)) satisfies ub_rev_ctx_read_l :=
  ⟪Formula.satisfies_isOmega_iff(v[4]) ∧
    Formula.satisfies_isCartesianProduct_iff(v[6], v[4], v[5]) ∧
    Fseq_space_d(v[4], v[6], v[7]) ∧ Tree_d(v[7], v[8]) ∧ Tree_d(v[7], v[9]) ∧
    (∀ w, w ∈ v[10] ↔ ∃ u, ∃ r ∈ v[0], ∃ n ∈ v[4], ∃ m ∈ v[4],
      kpair_sat_l(u, n, m) ∧ kpair_sat_l(w, u, r)) ∧
    Formula.satisfies_isPowerSet_iff(v[11], v[10]) ∧
    (∀ σ ∈ v[11], Ub_nice_rel0_d(v[0], v[1], v[2], v[4], σ) →
      ∀ p ∈ v[0], p ≠ v[2] → ∃ r ∈ v[0], Below0_d(v[0], v[1], v[2], r, p) ∧
        ((∃ τ ∈ v[12], Forced_branch0_d(v[0], v[1], v[2], v[4], v[6], v[8], σ, τ, r)) ∨
         (∃ τ ∈ v[13], Forced_branch0_d(v[0], v[1], v[2], v[4], v[6], v[9], σ, τ, r)))) ∧
    td_checks_sat_l(v[3],
      selectₛ(v, fun i : Fin 8 => ([4, 4, 6, 7, 8, 6, 7, 9] : List (Fin 22)).get i),
      selectₛ(v, fun i : Fin 8 => ⟨i.val + 14, by omega⟩))⟫

end BridgeFormulas

/-- 正向桥（纯 ZF）：由 `Ub_force_cover_d` 导出任意好实数关系 `σ` 在 `p` 下的纯 `IsDelta0` 力迫分支见证。 -/
theoremₛ ub_force_cover_to_dense_l (hZF : M.Models ZF)
    {C Q z ω Γ Y F U_pos U_neg D_ωYC P_Y σ p : M.Domain}
    (O : Cond_order_d M C Q z) (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y ω Γ)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y F)
    (tree_pos : Tree_d F U_pos) (tree_neg : Tree_d F U_neg)
    (fcov : Ub_force_cover_d C Q z ω Y F U_pos U_neg)
    (hD_ωYC : ∀ w, M.mem w D_ωYC ↔ ∃ u, ∃ r, M.mem r C ∧ ∃ n, M.mem n ω ∧ ∃ y, M.mem y Y ∧
      KPair_d M u n y ∧ KPair_d M w u r)
    (hP_Y : M.IsPowerSetOf P_Y D_ωYC)
    (hnice : Ub_nice_rel0_d C Q z ω σ) (hp : M.mem p C) (hp_nz : p ≠ z) :
    ∃ r, M.mem r C ∧ Below0_d C Q z r p ∧
      ((∃ τ, M.mem τ P_Y ∧ Forced_branch0_d C Q z ω Y U_pos σ τ r) ∨
       (∃ τ, M.mem τ P_Y ∧ Forced_branch0_d C Q z ω Y U_neg σ τ r)) := by
  obtain ⟨x_nm, hx_nm, hx_spec⟩ := ub_nice_real_name_l hZF (ω := ω) (z := z) (σ := σ) hp
  obtain ⟨c_ω, hc_ω, _, _⟩ := zf_check_l M hZF hp ω
  obtain ⟨c_Y, hc_Y, _, _⟩ := zf_check_l M hZF hp Y
  obtain ⟨c_F, hc_F, _, _⟩ := zf_check_l M hZF hp F
  obtain ⟨c_pos, hc_pos, _, _⟩ := zf_check_l M hZF hp U_pos
  obtain ⟨c_neg, hc_neg, _, _⟩ := zf_check_l M hZF hp U_neg
  let ρ : Env M 19 := ⟨[C, Q, z, p, ω, Γ, Y, F, U_pos, U_neg, σ, x_nm,
    c_ω, c_Y, c_F, c_pos, c_neg, D_ωYC, P_Y].get, fun _ => C⟩
  have hctx : Formula.satisfies ρ ub_fwd_ctx_m :=
    (ub_fwd_ctx_read_l hZF ρ).mpr
      ⟨O, hp, hp_nz, hw, pair, space, tree_pos, tree_neg, fcov, hnice, hx_nm, hx_spec,
       hc_ω, hc_Y, hc_F, hc_pos, hc_neg, hD_ωYC, hP_Y⟩
  obtain ⟨N, hEN, hTh, η, tr, f_cnt, hf_cnt⟩ := FirstOrderSemantics.countable_env_l M hZF.1 ρ
  have hN : N.Models ZF := (hTh ZF).mpr hZF
  let hKPN := ZF.modelsKP hN
  let IN := kp_pair_l hKPN
  have hctxN : Formula.satisfies η ub_fwd_ctx_m := (tr ub_fwd_ctx_m ub_fwd_ctx_m_freeClosed).mp hctx
  obtain ⟨L, hp', hp_nz', hw', pair', space', tpos', tneg', fcov', hnice', hx_nm', hx_sp',
    hc_ω', hc_Y', hc_F', hc_pos', hc_neg', hD_ωYC', hP_Y'⟩ := (ub_fwd_ctx_read_l hN η).mp hctxN
  -- 1. 在可数模型 N 中取通过 p' 的泛型 G₀，抽出决定正/负树分支的条件 r ≤ p' 与分支名 q_nm
  obtain ⟨G₀, gen₀, hpG₀⟩ := internal_generic_l L f_cnt hf_cnt hp' hp_nz'
  let E₀ := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G₀
  have hE₀ : E₀.Models ZF := preserves_zf_l L hN gen₀
  let IE₀ := kp_pair_l (ZF.modelsKP hE₀)
  obtain ⟨k₀, kc₀, kf₀, ki₀⟩ := check_map_l L hN gen₀ hpG₀
  have hk₀_gv : ∀ a, Gval_d N (η.bound 0) (η.bound 1) (η.bound 2) G₀ a (k₀ a) :=
    fun a => (gval_check_map_l L hN gen₀ hpG₀ k₀ kc₀ a (k₀ a)).mpr rfl
  obtain ⟨x_gen₀, hx_val₀⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G₀) hx_nm'
  obtain ⟨fx_gen₀, _⟩ := ub_nice_name_val_l hN L hw' hp' hnice' hx_sp' gen₀ hpG₀ kc₀ kf₀ ki₀ hx_val₀
  have cov₀ := fcov'.cover_extension_l hN L gen₀ hk₀_gv
  -- 单侧统一提取引理：对选定的 U_sd' (slot 8 或 9) 构造 τ ∈ P_Y' 并验证 Forced_branch0_d
  have build_tau {U_sd c_sd : N.Domain} (t_sd : Tree_d (η.bound 7) U_sd)
      (hc_sd : Check_d N (η.bound 3) U_sd c_sd)
      (hproj₀ : Tp_projection_d IE₀ (k₀ (η.bound 4)) (k₀ (η.bound 4))
        (k₀ (η.bound 6)) (k₀ (η.bound 7)) (k₀ U_sd) x_gen₀) :
      ∃ r, N.mem r (η.bound 0) ∧ Below0_d (η.bound 0) (η.bound 1) (η.bound 2) r (η.bound 3) ∧
        ∃ τ, N.mem τ (η.bound 18) ∧
          Forced_branch0_d (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 4) (η.bound 6) U_sd (η.bound 10) τ r := by
    obtain ⟨q₀, fq₀, br₀, lft₀⟩ := hproj₀
    obtain ⟨q_nm, hq_nm, hq_val₀⟩ := value_name_l q₀
    obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hp' (η.bound 0)
    let ρ_b : Env N 6 := ⟨[η.bound 12, η.bound 13, η.bound 14, c_sd, η.bound 11, q_nm].get, fun _ => c0⟩
    let ξ_b : Env E₀ 6 := ⟨[k₀ (η.bound 4), k₀ (η.bound 6), k₀ (η.bound 7), k₀ U_sd, x_gen₀, q₀].get,
      fun _ => k₀ (η.bound 0)⟩
    have hval_b : Env_val_d hN ρ_b ξ_b := fun t => by
      cases t with
      | free _ => exact kc₀ (η.bound 0) c0 hck0
      | bound i =>
        exact Fin.cases (kc₀ _ _ hc_ω') (Fin.cases (kc₀ _ _ hc_Y')
          (Fin.cases (kc₀ _ _ hc_F') (Fin.cases (kc₀ _ _ hc_sd)
            (Fin.cases hx_val₀ (Fin.cases hq_val₀ fun j => Fin.elim0 j))))) i
    have hsat_b : Formula.satisfies ξ_b ub_branch_proj0_m := by
      simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
        Formula.satisfies_isFunctionFromTo_iff IE₀, branch_sat_l,
        Formula.satisfies_isLeftFunctionProjection_iff IE₀]
      exact ⟨fq₀, br₀, lft₀⟩
    obtain ⟨r₀, hr₀G, hr₀_f⟩ :=
      (forcing_truth_l L hN gen₀ ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b ξ_b hval_b).mpr hsat_b
    obtain ⟨r, hrG, hrr₀, hrp⟩ := gen₀.directed r₀ (η.bound 3) hr₀G hpG₀
    have hrP := gen₀.proper r hrG
    have hr_f : Forces_d N (η.bound 0) (η.bound 1) (η.bound 2) ub_branch_proj0_m ρ_b r :=
      (forces_regular_l L hN ub_branch_proj0_m ρ_b (env_val_name_l hN hval_b)).1
        r₀ r (gen₀.proper r₀ hr₀G).1 ⟨hrP.1, hrP.2, hrr₀⟩ hr₀_f
    have hr_b0 : Below0_d (η.bound 0) (η.bound 1) (η.bound 2) r (η.bound 3) :=
      (below0_iff_l L).mpr ⟨hp', hp_nz', hrP.1, hrP.2, hrp⟩
    -- 分离构造 τ ⊆ D_ωYC'
    let mem2_m : Formula 1 2 := .mem (.bound 0) (.bound 1)
    have mem2_cl : mem2_m.FreeClosed := ⟨rfl, rfl⟩
    let ρτ : Env N 8 := ⟨[η.bound 0, η.bound 1, η.bound 2, η.bound 3, η.bound 4, η.bound 6, r, q_nm].get,
      fun _ => η.bound 0⟩
    let φτ : UnarySchema 8 := {
      code := closedₛ[by simp [mem2_cl, Definitional.Formula.FreeClosed]]
        set! (w C' Q' z' p' ω' Y' r q_nm)
        ⟪∃ u, ∃ q ∈ C', ∃ n ∈ ω', ∃ y ∈ Y', ∃ s_u,
          kpair_sat_l(u, n, y) ∧ kpair_sat_l(w, u, q) ∧
          Below0_d(C', Q', z', q, r) ∧ check_sat_l(p', u, s_u) ∧
          force_at_anchor_sat_l[mem2_m] (rowₛ[s_u, q_nm], C', Q', z', q, C')⟫ }
    obtain ⟨τ, hτ_sep⟩ := ZF.separation_exists_d hN φτ ρτ (η.bound 17)
    have hτ_PY : N.mem τ (η.bound 18) := (hP_Y' τ).mpr fun w hw => ((hτ_sep w).mp hw).1
    have hτ_entry (n y q : N.Domain) :
        (N.mem n (η.bound 4) ∧ N.mem y (η.bound 6) ∧
          Below0_d (η.bound 0) (η.bound 1) (η.bound 2) q r ∧
          ∃ u s_u, KPair_d N u n y ∧ Check_d N (η.bound 3) u s_u ∧
            Forces_d N (η.bound 0) (η.bound 1) (η.bound 2) mem2_m ⟨![s_u, q_nm], fun _ => c0⟩ q) ↔
        (N.mem n (η.bound 4) ∧ N.mem y (η.bound 6) ∧
          Below0_d (η.bound 0) (η.bound 1) (η.bound 2) q r ∧ Ub_rel_entry0_d n y q τ) := by
      refine and_congr_right fun hn => and_congr_right fun hy => and_congr_right fun hqr => ⟨?_, ?_⟩
      · rintro ⟨u, s_u, hu, hck, hfq⟩
        obtain ⟨w, hw⟩ := IN.total u q
        have hqC : N.mem q (η.bound 0) := hqr.1
        have hwD : N.mem w (η.bound 17) := (hD_ωYC' w).mpr ⟨u, q, hqC, n, hn, y, hy, hu, hw⟩
        have hwτ : N.mem w τ := by
          rw [hτ_sep w]
          refine ⟨hwD, ?_⟩
          simp only [schema_read, φτ, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
            Formula.satisfies_conj_iff, kpair_sat_l N hN.1, below0_sat_l hN.1, check_sat_l N hN.1,
            force_at_anchor_sat_l hN.1 mem2_m mem2_cl,
            Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
          exact ⟨u, q, hqC, n, hn, y, hy, s_u, hu, hw, hqr, hck,
            (forces_env_l hN.1 mem2_m mem2_cl _ _ (by intro i; fin_cases i <;> rfl) q).mp hfq⟩
        exact ub_rel_entry0_iff_l.mpr ⟨u, w, hu, hw, hwτ⟩
      · intro hub
        obtain ⟨u, w, hu, hw, hwτ⟩ := ub_rel_entry0_iff_l.mp hub
        have raw := ((hτ_sep w).mp hw).2
        simp only [schema_read, φτ, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
          Formula.satisfies_conj_iff, kpair_sat_l N hN.1, below0_sat_l hN.1, check_sat_l N hN.1,
          force_at_anchor_sat_l hN.1 mem2_m mem2_cl,
          Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at raw
        obtain ⟨u', q', _, n', _, y', _, s_u, hu', hw', _, hck, hfq⟩ := raw
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hw' hw
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hu' hu
        exact ⟨u', s_u, hu', hck,
          (forces_env_l hN.1 mem2_m mem2_cl _ _ (by intro i; fin_cases i <;> rfl) q').mp hfq⟩
    refine ⟨r, hrP.1, hr_b0, τ, hτ_PY, ?_, ?_, ?_⟩
    · -- (1) τ 在 r 下单值相容
      intro q hqC hqr n hn y₁ hy₁ y₂ hy₂ r₁ _ r₂ _ hqr₁ hqr₂ hub₁ hub₂
      have hqB := ((below0_iff_l L).mp hqr).2.2
      obtain ⟨G, gen, hqG⟩ := internal_generic_l L f_cnt hf_cnt hqB.1 hqB.2.1
      have hrG' : G r := gen.upward q r hqG hrP.1 hqB.2.2
      have hpG' : G (η.bound 3) := gen.upward r (η.bound 3) hrG' hp' hrp
      have hr₁B := ((below0_iff_l L).mp hqr₁).2.2
      have hr₂B := ((below0_iff_l L).mp hqr₂).2.2
      have hr₁G : G r₁ := gen.upward q r₁ hqG ((below0_iff_l L).mp hqr₁).1 hr₁B.2.2
      have hr₂G : G r₂ := gen.upward q r₂ hqG ((below0_iff_l L).mp hqr₂).1 hr₂B.2.2
      -- 注意：将 hub₁, hub₂ 加强到 q ≤ r 上
      let E := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
      have hE : E.Models ZF := preserves_zf_l L hN gen
      let IE := kp_pair_l (ZF.modelsKP hE)
      obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hpG'
      obtain ⟨x_g, hx_v⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hx_nm'
      obtain ⟨q_g, hq_v⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) q_nm
      let ξ_g : Env E 6 := ⟨[k (η.bound 4), k (η.bound 6), k (η.bound 7), k U_sd, x_g, q_g].get,
        fun _ => k (η.bound 0)⟩
      have hv_g : Env_val_d hN ρ_b ξ_g := fun t => by
        cases t with
        | free _ => exact kc (η.bound 0) c0 hck0
        | bound i =>
          exact Fin.cases (kc _ _ hc_ω') (Fin.cases (kc _ _ hc_Y')
            (Fin.cases (kc _ _ hc_F') (Fin.cases (kc _ _ hc_sd)
              (Fin.cases hx_v (Fin.cases hq_v fun j => Fin.elim0 j))))) i
      have hsat_g := (forcing_truth_l L hN gen ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b ξ_g hv_g).mp
        ⟨r, hrG', hr_f⟩
      simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
        Formula.satisfies_isFunctionFromTo_iff IE] at hsat_g
      have eval_mem {y r_i : N.Domain} (hub : Ub_rel_entry0_d n y r_i τ) (hriG : G r_i) :
          E.PairMember IE (k n) (k y) q_g := by
        obtain ⟨u, w, hu, hw, hwτ⟩ := ub_rel_entry0_iff_l.mp hub
        have raw := ((hτ_sep w).mp hw).2
        simp only [schema_read, φτ, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
          Formula.satisfies_conj_iff, kpair_sat_l N hN.1, below0_sat_l hN.1, check_sat_l N hN.1,
          force_at_anchor_sat_l hN.1 mem2_m mem2_cl,
          Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at raw
        obtain ⟨u', q', _, _, _, _, _, s_u, hu', hw', _, hck, hfq⟩ := raw
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hw' hw
        obtain ⟨rfl, rfl⟩ := kpair_injective_l N hu' hu
        let ρ₂ : Env N 2 := ⟨![s_u, q_nm], fun _ => c0⟩
        let ξ₂ : Env E 2 := ⟨![k u', q_g], fun _ => k (η.bound 0)⟩
        have hv₂ : Env_val_d hN ρ₂ ξ₂ := fun t => by
          cases t with
          | free _ => exact kc _ _ hck0
          | bound j => exact Fin.cases (kc _ _ hck) (Fin.cases hq_v fun l => Fin.elim0 l) j
        have hku := (forcing_truth_l L hN gen mem2_m mem2_cl ρ₂ ξ₂ hv₂).mp
          ⟨q', hriG, (forces_env_l hN.1 mem2_m mem2_cl _ ρ₂ (by intro j; fin_cases j <;> rfl) q').mp hfq⟩
        exact ⟨k u', image_kpair_l k kf hu', hku⟩
      exact ki (hsat_g.1.1.2 (k n) (k y₁) (k y₂) (eval_mem hub₁ hr₁G) (eval_mem hub₂ hr₂G))
    · -- (2) 左投影匹配稠密
      intro n hn q₁ _ hq₁r
      have hq₁B := ((below0_iff_l L).mp hq₁r).2.2
      obtain ⟨G, gen, hq₁G⟩ := internal_generic_l L f_cnt hf_cnt hq₁B.1 hq₁B.2.1
      have hrG' : G r := gen.upward q₁ r hq₁G hrP.1 hq₁B.2.2
      have hpG' : G (η.bound 3) := gen.upward r (η.bound 3) hrG' hp' hrp
      let E := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
      have hE : E.Models ZF := preserves_zf_l L hN gen
      let IE := kp_pair_l (ZF.modelsKP hE)
      obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hpG'
      obtain ⟨x_g, hx_v⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hx_nm'
      obtain ⟨_, pair_x⟩ := ub_nice_name_val_l hN L hw' hp' hnice' hx_sp' gen hpG' kc kf ki hx_v
      obtain ⟨q_g, hq_v⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) q_nm
      let ξ_g : Env E 6 := ⟨[k (η.bound 4), k (η.bound 6), k (η.bound 7), k U_sd, x_g, q_g].get,
        fun _ => k (η.bound 0)⟩
      have hv_g : Env_val_d hN ρ_b ξ_g := fun t => by
        cases t with
        | free _ => exact kc (η.bound 0) c0 hck0
        | bound i =>
          exact Fin.cases (kc _ _ hc_ω') (Fin.cases (kc _ _ hc_Y')
            (Fin.cases (kc _ _ hc_F') (Fin.cases (kc _ _ hc_sd)
              (Fin.cases hx_v (Fin.cases hq_v fun j => Fin.elim0 j))))) i
      have hsat_g := (forcing_truth_l L hN gen ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b ξ_g hv_g).mp
        ⟨r, hrG', hr_f⟩
      simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
        Formula.satisfies_isFunctionFromTo_iff IE, branch_sat_l,
        Formula.satisfies_isLeftFunctionProjection_iff IE] at hsat_g
      obtain ⟨fq_g, _, lft_g⟩ := hsat_g
      obtain ⟨y', hy'Y, hny'⟩ := fq_g.2.2 (k n) ((image_member_l k ki kf).mpr hn)
      obtain ⟨y, hyY, rfl⟩ := (kf (η.bound 6) y').mp hy'Y
      obtain ⟨m, hm, g, _, hymg⟩ := (pair' y).mp hyY
      have hnm_x : E.PairMember IE (k n) (k m) x_g :=
        (lft_g.2 (k n) (k m)).mpr ⟨k y, k g, hny', image_kpair_l k kf hymg⟩
      obtain ⟨r₁, hr₁G, hub_σ⟩ := (pair_x n m hn hm).mp hnm_x
      obtain ⟨u, hu⟩ := IN.total n y
      obtain ⟨s_u, hck_u, _, _⟩ := zf_check_l N hN hp' u
      have hku_q : E.mem (k u) q_g := by
        obtain ⟨p_e, hp_e, hpe_q⟩ := hny'
        exact kpair_unique_l E hE.1 hp_e (image_kpair_l k kf hu) ▸ hpe_q
      let ρ₂ : Env N 2 := ⟨![s_u, q_nm], fun _ => c0⟩
      let ξ₂ : Env E 2 := ⟨![k u, q_g], fun _ => k (η.bound 0)⟩
      have hv₂ : Env_val_d hN ρ₂ ξ₂ := fun t => by
        cases t with
        | free _ => exact kc _ _ hck0
        | bound j => exact Fin.cases (kc _ _ hck_u) (Fin.cases hq_v fun l => Fin.elim0 l) j
      obtain ⟨r₂₀, hr₂₀G, hr₂₀_f⟩ := (forcing_truth_l L hN gen mem2_m mem2_cl ρ₂ ξ₂ hv₂).mpr hku_q
      obtain ⟨r₂, hr₂G, hr₂_₀, hr₂_r⟩ := gen.directed r₂₀ r hr₂₀G hrG'
      have hr₂P := gen.proper r₂ hr₂G
      have hr₂_f := (forces_regular_l L hN mem2_m ρ₂ (env_val_name_l hN hv₂)).1
        r₂₀ r₂ (gen.proper r₂₀ hr₂₀G).1 ⟨hr₂P.1, hr₂P.2, hr₂_₀⟩ hr₂₀_f
      have hr₂_b0 : Below0_d (η.bound 0) (η.bound 1) (η.bound 2) r₂ r :=
        (below0_iff_l L).mpr ⟨hrP.1, hrP.2, hr₂P.1, hr₂P.2, hr₂_r⟩
      have hub_τ : Ub_rel_entry0_d n y r₂ τ :=
        (((hτ_entry n y r₂).mp ⟨hn, hyY, hr₂_b0, u, s_u, hu, hck_u, hr₂_f⟩)).2.2.2
      obtain ⟨q₁₂, hq₁₂G, hq_₁, hq_r₁⟩ := gen.directed q₁ r₁ hq₁G hr₁G
      obtain ⟨q₂, hq₂G, hq_₁₂, hq_r₂⟩ := gen.directed q₁₂ r₂ hq₁₂G hr₂G
      have hq₂P := gen.proper q₂ hq₂G; have hq₁₂P := gen.proper q₁₂ hq₁₂G; have hr₁P := gen.proper r₁ hr₁G
      obtain ⟨s_y, hsy, hgs⟩ := (kpair_union_l N hymg g).mpr (Or.inr rfl)
      exact ⟨q₂, hq₂P.1, m, hm, y, hyY, r₁, hr₁P.1, r₂, hr₂P.1,
        (below0_iff_l L).mpr ⟨hq₁B.1, hq₁B.2.1, hq₂P.1, hq₂P.2, L.trans _ _ _ hq₂P.1 hq₁₂P.1 hq₁B.1 hq_₁₂ hq_₁⟩,
        (below0_iff_l L).mpr ⟨hr₁P.1, hr₁P.2, hq₂P.1, hq₂P.2, L.trans _ _ _ hq₂P.1 hq₁₂P.1 hr₁P.1 hq_₁₂ hq_r₁⟩,
        hr₂_b0,
        (below0_iff_l L).mpr ⟨hr₂P.1, hr₂P.2, hq₂P.1, hq₂P.2, hq_r₂⟩,
        ⟨s_y, hsy, g, hgs, hymg⟩, hub_σ, hub_τ⟩
    · -- (3) 任意（含非标准）有限前缀 l ∈ ω' 落入 U_sd' 的单条件稠密性
      intro l hl q₁ _ hq₁r
      have hq₁B := ((below0_iff_l L).mp hq₁r).2.2
      obtain ⟨G, gen, hq₁G⟩ := internal_generic_l L f_cnt hf_cnt hq₁B.1 hq₁B.2.1
      have hrG' : G r := gen.upward q₁ r hq₁G hrP.1 hq₁B.2.2
      have hpG' : G (η.bound 3) := gen.upward r (η.bound 3) hrG' hp' hrp
      let E := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G
      have hE : E.Models ZF := preserves_zf_l L hN gen
      let IE := kp_pair_l (ZF.modelsKP hE)
      obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hpG'
      obtain ⟨x_g, hx_v⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) hx_nm'
      obtain ⟨q_g, hq_v⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G) q_nm
      let ξ_g : Env E 6 := ⟨[k (η.bound 4), k (η.bound 6), k (η.bound 7), k U_sd, x_g, q_g].get,
        fun _ => k (η.bound 0)⟩
      have hv_g : Env_val_d hN ρ_b ξ_g := fun t => by
        cases t with
        | free _ => exact kc (η.bound 0) c0 hck0
        | bound i =>
          exact Fin.cases (kc _ _ hc_ω') (Fin.cases (kc _ _ hc_Y')
            (Fin.cases (kc _ _ hc_F') (Fin.cases (kc _ _ hc_sd)
              (Fin.cases hx_v (Fin.cases hq_v fun j => Fin.elim0 j))))) i
      have hsat_g := (forcing_truth_l L hN gen ub_branch_proj0_m ub_branch_proj0_closed_l ρ_b ξ_g hv_g).mp
        ⟨r, hrG', hr_f⟩
      simp only [ub_branch_proj0_m, Formula.satisfies_conj_iff,
        Formula.satisfies_isFunctionFromTo_iff IE, branch_sat_l] at hsat_g
      obtain ⟨fq_g, br_g, _⟩ := hsat_g
      have hwE : E.IsOmega (k (η.bound 4)) := image_omega_kp_l k ki kf hN (ZF.modelsKP hE) hw'
      have spaceE := image_fseq_l hN hE k ki kf hw' hwE space'
      have hlE : E.mem (k l) (k (η.bound 4)) := (image_member_l k ki kf).mpr hl
      obtain ⟨u', fu', hru', _⟩ := ds_prefix_l IE hE hwE fq_g hlE
      have hku_sub : E.MemberSubset u' q_g := (ds_restrict_iff_l IE fu' fq_g.1).mp hru'
      have hu'U : E.mem u' (k U_sd) := br_g u' ((spaceE u').mpr ⟨k l, hlE, fu'⟩) hku_sub
      obtain ⟨u, huU, rfl⟩ := (kf U_sd u').mp hu'U
      obtain ⟨l₀, _, fu₀⟩ := (space' u).mp (t_sd.1 u huU)
      have fu₀E := image_function_l (hEM := hN.1) (hPM := KP.exists_pair hKPN)
        (hEN := hE.1) (hPN := KP.exists_pair (ZF.modelsKP hE)) k ki kf fu₀
      have el₀ : l₀ = l := ki (fu₀E.2.1.eq hE.1 fu'.2.1)
      subst el₀
      obtain ⟨c_u, hck_cu, _, _⟩ := zf_check_l N hN hp' u
      let sub2_m : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
      have sub2_cl : sub2_m.FreeClosed := ⟨rfl, rfl⟩
      let ρ_s : Env N 2 := ⟨![c_u, q_nm], fun _ => c0⟩
      let ξ_s : Env E 2 := ⟨![k u, q_g], fun _ => k (η.bound 0)⟩
      have hv_s : Env_val_d hN ρ_s ξ_s := fun t => by
        cases t with
        | free _ => exact kc _ _ hck0
        | bound j => exact Fin.cases (kc _ _ hck_cu) (Fin.cases hq_v fun m => Fin.elim0 m) j
      obtain ⟨q_s, hqsG, hqs_f⟩ := (forcing_truth_l L hN gen sub2_m sub2_cl ρ_s ξ_s hv_s).mpr hku_sub
      obtain ⟨q_sr, hqsrG, hqsr_s, hqsr_r⟩ := gen.directed q_s r hqsG hrG'
      obtain ⟨q₂, hq₂G, hq₂_₁, hq₂_sr⟩ := gen.directed q₁ q_sr hq₁G hqsrG
      have hq₂P := gen.proper q₂ hq₂G; have hqsrP := gen.proper q_sr hqsrG
      have hq₂_f : Forces_d N (η.bound 0) (η.bound 1) (η.bound 2) sub2_m ρ_s q₂ :=
        (forces_regular_l L hN sub2_m ρ_s (env_val_name_l hN hv_s)).1
          q_s q₂ (gen.proper q_s hqsG).1
          ⟨hq₂P.1, hq₂P.2, L.trans _ _ _ hq₂P.1 hqsrP.1 (gen.proper q_s hqsG).1 hq₂_sr hqsr_s⟩ hqs_f
      have hq₂_r : Below0_d (η.bound 0) (η.bound 1) (η.bound 2) q₂ r :=
        (below0_iff_l L).mpr ⟨hrP.1, hrP.2, hq₂P.1, hq₂P.2, L.trans _ _ _ hq₂P.1 hqsrP.1 hrP.1 hq₂_sr hqsr_r⟩
      refine ⟨q₂, hq₂P.1, u, huU,
        (below0_iff_l L).mpr ⟨hq₁B.1, hq₁B.2.1, hq₂P.1, hq₂P.2, hq₂_₁⟩,
        fn0_of_function_l hKPN fu₀, fun i hi y hy hiyu => ?_⟩
      obtain ⟨w_iy, hw_iy, hw_iyu⟩ := hiyu
      obtain ⟨s_iy, hck_iy, hnm_iy, _⟩ := zf_check_l N hN hp' w_iy
      have hmem_f : Forces_d N (η.bound 0) (η.bound 1) (η.bound 2) mem2_m ⟨![s_iy, q_nm], fun _ => c0⟩ q₂ := by
        apply forces_countable_l L hN f_cnt hf_cnt mem2_m mem2_cl ⟨![s_iy, q_nm], fun _ => c0⟩
          (Fin.cases hnm_iy (Fin.cases hq_nm fun m => Fin.elim0 m)) hq₂P.1 hq₂P.2
        intro G' gen' hq₂G' ξ' hval'
        have hpG'' : G' (η.bound 3) := gen'.upward q₂ (η.bound 3) hq₂G' hp'
          (L.trans _ _ _ hq₂P.1 hrP.1 hp' ((below0_iff_l L).mp hq₂_r).2.2.2.2 hrp)
        obtain ⟨k', kc', kf', ki'⟩ := check_map_l L hN gen' hpG''
        obtain ⟨qg', hqg'⟩ := name_value_l (R := η.bound 1) (z := η.bound 2) (U := G') q_nm
        let E' := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) G'
        let ξ_s' : Env E' 2 := ⟨![k' u, qg'], fun _ => k' (η.bound 0)⟩
        have hv_s' : Env_val_d hN ρ_s ξ_s' := fun t => by
          cases t with
          | free _ => exact kc' _ _ hck0
          | bound j => exact Fin.cases (kc' _ _ hck_cu) (Fin.cases hqg' fun m => Fin.elim0 m) j
        have hsub' : E'.MemberSubset (k' u) qg' :=
          (forcing_truth_l L hN gen' sub2_m sub2_cl ρ_s ξ_s' hv_s').mp ⟨q₂, hq₂G', hq₂_f⟩
        have e0 : ξ'.bound 0 = k' w_iy := qval_unique_l (hval' 0) (kc' _ _ hck_iy)
        have e1 : ξ'.bound 1 = qg' := qval_unique_l (hval' 1) hqg'
        change E'.mem (ξ'.bound 0) (ξ'.bound 1)
        rw [e0, e1]
        exact hsub' (k' w_iy) ((image_member_l k' ki' kf').mpr hw_iyu)
      have hub_iy : Ub_rel_entry0_d i y q₂ τ :=
        (((hτ_entry i y q₂).mp ⟨hw'.transitive hKPN l hl i hi, hy, hq₂_r, w_iy, s_iy, hw_iy, hck_iy, hmem_f⟩)).2.2.2
      exact ⟨q₂, hq₂P.1, hq₂_r,
        (below0_iff_l L).mpr ⟨hq₂P.1, hq₂P.2, hq₂P.1, hq₂P.2, L.refl q₂ hq₂P.1⟩, hub_iy⟩
  have houtN : Formula.satisfies η ub_fwd_out_m := by
    apply (ub_fwd_out_read_l hN η).mpr
    rcases cov₀ x_gen₀ fx_gen₀ with hpos₀ | hneg₀
    · obtain ⟨r, hrC, hrb, τ, hτ, hfb⟩ := build_tau tpos' hc_pos' hpos₀
      exact ⟨r, hrC, hrb, Or.inl ⟨τ, hτ, hfb⟩⟩
    · obtain ⟨r, hrC, hrb, τ, hτ, hfb⟩ := build_tau tneg' hc_neg' hneg₀
      exact ⟨r, hrC, hrb, Or.inr ⟨τ, hτ, hfb⟩⟩
  exact (ub_fwd_out_read_l hZF ρ).mp ((tr ub_fwd_out_m ub_fwd_out_m_freeClosed).mpr houtN)

/-- 反向桥（纯 ZF，零 AC）：在 `p₁^\perp` 上填常值 `e₀ ∈ ω` 构造全局 `Ub_nice_rel0_d`，由稠密分支见证恢复 `Ub_force_cover_d`。 -/
theoremₛ ub_dense_to_force_cover_l (hZF : M.Models ZF)
    {C Q z ω Γ Y F U_pos U_neg D_re P_re W_pos W_neg : M.Domain}
    (O : Cond_order_d M C Q z) (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y ω Γ)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y F)
    (tree_pos : Tree_d F U_pos) (tree_neg : Tree_d F U_neg)
    (hD_re : ∀ w, M.mem w D_re ↔ ∃ u, ∃ r, M.mem r C ∧ ∃ n, M.mem n ω ∧ ∃ m, M.mem m ω ∧
      KPair_d M u n m ∧ KPair_d M w u r)
    (hP_re : M.IsPowerSetOf P_re D_re)
    (hdense : ∀ σ, M.mem σ P_re → Ub_nice_rel0_d C Q z ω σ →
      ∀ p, M.mem p C → p ≠ z → ∃ r, M.mem r C ∧ Below0_d C Q z r p ∧
        ((∃ τ, M.mem τ W_pos ∧ Forced_branch0_d C Q z ω Y U_pos σ τ r) ∨
         (∃ τ, M.mem τ W_neg ∧ Forced_branch0_d C Q z ω Y U_neg σ τ r))) :
    Ub_force_cover_d C Q z ω Y F U_pos U_neg := by
  intro p₀ hp₀ hp₀_nz η hchk
  have names_η (i : Fin 8) : Name_d M C (η.bound i) :=
    check_name_l M (check_range_l M hZF) hp₀ (hchk i)
  let ρ : Env M 22 := ⟨[C, Q, z, p₀, ω, Γ, Y, F, U_pos, U_neg, D_re, P_re, W_pos, W_neg,
    η.bound 0, η.bound 1, η.bound 2, η.bound 3, η.bound 4, η.bound 5, η.bound 6, η.bound 7].get, fun _ => C⟩
  have hctx : Formula.satisfies ρ ub_rev_ctx_m :=
    (ub_rev_ctx_read_l hZF ρ).mpr
      ⟨hw, pair, space, tree_pos, tree_neg, hD_re, hP_re, hdense, by intro i; fin_cases i <;> exact hchk _⟩
  have hf := forces_of_countable_generics_l (Γ := ZF)
    td_cover0_m td_cover0_closed_l ub_rev_ctx_m ub_rev_ctx_m_freeClosed
    (fun i : Fin 8 => .bound ⟨i.val + 14, by omega⟩) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N hN _ ⟨f_cnt, hf_cnt⟩ ν L _ hp₀' hp₀_nz' hctxN G gen hp₀G ξ hval_ξ => by
      let hKPN := ZF.modelsKP hN
      let IN := kp_pair_l hKPN
      obtain ⟨hw', pair', space', tpos', tneg', hD_re', hP_re', hdense', hchk'⟩ :=
        (ub_rev_ctx_read_l hN ν).mp hctxN
      let E := extension_l N hN (ν.bound 0) (ν.bound 1) (ν.bound 2) G
      have hE : E.Models ZF := preserves_zf_l L hN gen
      let IE := kp_pair_l (ZF.modelsKP hE)
      obtain ⟨k, kc, kf, ki⟩ := check_map_l L hN gen hp₀G
      have eq_ξ : ∀ i : Fin 8,
          ξ.bound i = k ([ν.bound 4, ν.bound 4, ν.bound 6, ν.bound 7, ν.bound 8,
            ν.bound 6, ν.bound 7, ν.bound 9].get i) := fun i => by
        let a_i := [ν.bound 4, ν.bound 4, ν.bound 6, ν.bound 7, ν.bound 8,
          ν.bound 6, ν.bound 7, ν.bound 9].get i
        exact (⟨ν.bound 3, ν.bound ⟨i.val + 14, by omega⟩, hp₀G, hchk' i, hval_ξ i⟩ :
          Gval_d N _ _ _ G a_i (ξ.bound i)).unique_l L hN gen
          ((gval_check_map_l L hN gen hp₀G k kc a_i (k a_i)).mpr rfl)
      have covE : Td_cover_d IE (k (ν.bound 4)) (k (ν.bound 4))
          (k (ν.bound 6)) (k (ν.bound 7)) (k (ν.bound 8))
          (k (ν.bound 6)) (k (ν.bound 7)) (k (ν.bound 9)) := by
        intro x fx
        obtain ⟨x_nm, hx_nm, hx_val⟩ := value_name_l x
        obtain ⟨c0, hck0, _, _⟩ := zf_check_l N hN hp₀' (ν.bound 0)
        let fn2_m : Formula 1 2 := Formula.isFunctionFromTo kpair_convention_l (.bound 1) (.bound 0) (.bound 0)
        have fn2_cl : fn2_m.FreeClosed := by closedₛ [fn2_m, Formula.isFunctionFromTo]
        let ρ_fn : Env N 2 := ⟨![ν.bound 14, x_nm], fun _ => c0⟩
        let ξ_fn : Env E 2 := ⟨![k (ν.bound 4), x], fun _ => k (ν.bound 0)⟩
        have hv_fn : Env_val_d hN ρ_fn ξ_fn := fun t => by
          cases t with
          | free _ => exact kc _ _ hck0
          | bound j => exact Fin.cases (kc _ _ (hchk' 0)) (Fin.cases hx_val fun l => Fin.elim0 l) j
        obtain ⟨p₁₀, hp₁₀G, hp₁₀_f⟩ := (forcing_truth_l L hN gen fn2_m fn2_cl ρ_fn ξ_fn hv_fn).mpr
          ((Formula.satisfies_isFunctionFromTo_iff IE hE.1 ξ_fn (.bound 1) (.bound 0) (.bound 0)).mpr fx)
        obtain ⟨p₁, hp₁G, hp₁_₀, hp₁_p₀⟩ := gen.directed p₁₀ (ν.bound 3) hp₁₀G hp₀G
        have hp₁P := gen.proper p₁ hp₁G
        have hp₁_f : Forces_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) fn2_m ρ_fn p₁ :=
          (forces_regular_l L hN fn2_m ρ_fn (env_val_name_l hN hv_fn)).1
            p₁₀ p₁ (gen.proper p₁₀ hp₁₀G).1 ⟨hp₁P.1, hp₁P.2, hp₁_₀⟩ hp₁₀_f
        -- 零 AC 分离构造全局好实数关系 σ ∈ P_re'
        obtain ⟨e₀, _, he₀_ω⟩ := hw'.1.1
        let mem2_m : Formula 1 2 := .mem (.bound 0) (.bound 1)
        have mem2_cl : mem2_m.FreeClosed := ⟨rfl, rfl⟩
        let ρσ : Env N 8 := ⟨[ν.bound 0, ν.bound 1, ν.bound 2, ν.bound 3, ν.bound 4, p₁, e₀, x_nm].get,
          fun _ => ν.bound 0⟩
        let φσ : UnarySchema 8 := {
          code := closedₛ[by simp [mem2_cl, Definitional.Formula.FreeClosed]]
            set! (w C' Q' z' p₀' ω' p₁ e₀ x_nm)
            ⟪∃ u, ∃ q ∈ C', q ≠ z' ∧ ∃ n ∈ ω', ∃ m ∈ ω',
              kpair_sat_l(u, n, m) ∧ kpair_sat_l(w, u, q) ∧
              ((Below0_d(C', Q', z', q, p₁) ∧
                ∃ s_u, check_sat_l(p₀', u, s_u) ∧
                  force_at_anchor_sat_l[mem2_m] (rowₛ[s_u, x_nm], C', Q', z', q, C')) ∨
               ((∀ s ∈ C', ¬ (Below0_d(C', Q', z', s, q) ∧ Below0_d(C', Q', z', s, p₁))) ∧ m = e₀))⟫ }
        obtain ⟨σ, hσ_sep⟩ := ZF.separation_exists_d hN φσ ρσ (ν.bound 10)
        have hσ_Pre : N.mem σ (ν.bound 11) := (hP_re' σ).mpr fun w hw => ((hσ_sep w).mp hw).1
        have hσ_iff (n m q : N.Domain) (hn : N.mem n (ν.bound 4)) (hm : N.mem m (ν.bound 4))
            (hqC : N.mem q (ν.bound 0)) (hq_nz : q ≠ ν.bound 2) :
            Ub_rel_entry0_d n m q σ ↔
              (Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q p₁ ∧
                ∃ u s_u, KPair_d N u n m ∧ Check_d N (ν.bound 3) u s_u ∧
                  Forces_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) mem2_m ⟨![s_u, x_nm], fun _ => c0⟩ q) ∨
              ((∀ s, N.mem s (ν.bound 0) → ¬ (Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) s q ∧
                Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) s p₁)) ∧ m = e₀) := by
          constructor
          · intro hub
            obtain ⟨u, w, hu, hw, hwσ⟩ := ub_rel_entry0_iff_l.mp hub
            have raw := ((hσ_sep w).mp hw).2
            simp only [schema_read, φσ, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
              Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_forallMem_iff,
              Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hN.1,
              kpair_sat_l N hN.1, below0_sat_l hN.1, check_sat_l N hN.1,
              force_at_anchor_sat_l hN.1 mem2_m mem2_cl,
              Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at raw
            obtain ⟨u', q', _, _, n', _, m', _, hu', hw', hbr⟩ := raw
            obtain ⟨rfl, rfl⟩ := kpair_injective_l N hw' hw
            obtain ⟨rfl, rfl⟩ := kpair_injective_l N hu' hu
            exact hbr.imp
              (fun ⟨hqp₁, s_u, hck, hfq⟩ => ⟨hqp₁, u', s_u, hu', hck,
                (forces_env_l hN.1 mem2_m mem2_cl _ _ (by intro j; fin_cases j <;> rfl) q').mp hfq⟩)
              id
          · intro hbr
            obtain ⟨u, hu⟩ := IN.total n m
            obtain ⟨w, hw⟩ := IN.total u q
            have hwD : N.mem w (ν.bound 10) := (hD_re' w).mpr ⟨u, q, hqC, n, hn, m, hm, hu, hw⟩
            have hwσ : N.mem w σ := by
              rw [hσ_sep w]
              refine ⟨hwD, ?_⟩
              simp only [schema_read, φσ, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
                Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_forallMem_iff,
                Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hN.1,
                kpair_sat_l N hN.1, below0_sat_l hN.1, check_sat_l N hN.1,
                force_at_anchor_sat_l hN.1 mem2_m mem2_cl,
                Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
              refine ⟨u, q, hqC, hq_nz, n, hn, m, hm, hu, hw, ?_⟩
              rcases hbr with ⟨hqp₁, u', s_u, hu', hck, hfq⟩ | hperp
              · have eu : u' = u := kpair_unique_l N hN.1 hu' hu; subst eu
                exact Or.inl ⟨hqp₁, s_u, hck,
                  (forces_env_l hN.1 mem2_m mem2_cl _ _ (by intro j; fin_cases j <;> rfl) q).mp hfq⟩
              · exact Or.inr hperp
            exact ub_rel_entry0_iff_l.mpr ⟨u, w, hu, hw, hwσ⟩
        have hnice_σ : Ub_nice_rel0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) (ν.bound 4) σ := by
          refine ⟨?_, ?_⟩
          · intro q hqC hq_nz n hn m₁ hm₁ m₂ hm₂ r₁ hr₁C r₂ hr₂C hqr₁ hqr₂ hub₁ hub₂
            have hr₁_nz := ((below0_iff_l L).mp hqr₁).2.1
            have hr₂_nz := ((below0_iff_l L).mp hqr₂).2.1
            rcases (hσ_iff n m₁ r₁ hn hm₁ hr₁C hr₁_nz).mp hub₁ with
                ⟨hr₁p₁, u₁, s₁, hu₁, hck₁, hf₁⟩ | ⟨hperp₁, rfl⟩ <;>
              rcases (hσ_iff n m₂ r₂ hn hm₂ hr₂C hr₂_nz).mp hub₂ with
                ⟨hr₂p₁, u₂, s₂, hu₂, hck₂, hf₂⟩ | ⟨hperp₂, rfl⟩
            · obtain ⟨G', gen', hqG'⟩ := internal_generic_l L f_cnt hf_cnt hqC hq_nz
              have hr₁G' : G' r₁ := gen'.upward q r₁ hqG' hr₁C ((below0_iff_l L).mp hqr₁).2.2.2.2
              have hr₂G' : G' r₂ := gen'.upward q r₂ hqG' hr₂C ((below0_iff_l L).mp hqr₂).2.2.2.2
              have hp₁G' : G' p₁ := gen'.upward r₁ p₁ hr₁G' hp₁P.1 ((below0_iff_l L).mp hr₁p₁).2.2.2.2
              have hp₀G' : G' (ν.bound 3) := gen'.upward p₁ (ν.bound 3) hp₁G' hp₀' hp₁_p₀
              let E' := extension_l N hN (ν.bound 0) (ν.bound 1) (ν.bound 2) G'
              have hE' := preserves_zf_l L hN gen'
              let IE' := kp_pair_l (ZF.modelsKP hE')
              obtain ⟨k', kc', kf', ki'⟩ := check_map_l L hN gen' hp₀G'
              obtain ⟨x', hx'_v⟩ := name_value_l (R := ν.bound 1) (z := ν.bound 2) (U := G') x_nm
              let ξ_fn' : Env E' 2 := ⟨![k' (ν.bound 4), x'], fun _ => k' (ν.bound 0)⟩
              have hv_fn' : Env_val_d hN ρ_fn ξ_fn' := fun t => by
                cases t with
                | free _ => exact kc' _ _ hck0
                | bound j => exact Fin.cases (kc' _ _ (hchk' 0)) (Fin.cases hx'_v fun l => Fin.elim0 l) j
              have fx' := (Formula.satisfies_isFunctionFromTo_iff IE' hE'.1 ξ_fn' (.bound 1) (.bound 0) (.bound 0)).mp
                ((forcing_truth_l L hN gen' fn2_m fn2_cl ρ_fn ξ_fn' hv_fn').mp ⟨p₁, hp₁G', hp₁_f⟩)
              have mem_u {u_i s_i r_i : N.Domain} (hck_i : Check_d N (ν.bound 3) u_i s_i)
                  (hfi : Forces_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) mem2_m ⟨![s_i, x_nm], fun _ => c0⟩ r_i)
                  (hriG : G' r_i) : E'.mem (k' u_i) x' :=
                (forcing_truth_l L hN gen' mem2_m mem2_cl ⟨![s_i, x_nm], fun _ => c0⟩
                  ⟨![k' u_i, x'], fun _ => k' (ν.bound 0)⟩ (fun t => by
                    cases t with
                    | free _ => exact kc' _ _ hck0
                    | bound j => exact Fin.cases (kc' _ _ hck_i) (Fin.cases hx'_v fun l => Fin.elim0 l) j)).mp
                  ⟨r_i, hriG, hfi⟩
              exact ki' (fx'.1.2 (k' n) (k' m₁) (k' m₂)
                ⟨k' u₁, image_kpair_l k' kf' hu₁, mem_u hck₁ hf₁ hr₁G'⟩
                ⟨k' u₂, image_kpair_l k' kf' hu₂, mem_u hck₂ hf₂ hr₂G'⟩)
            · exact (hperp₂ q hqC ⟨hqr₂, (below0_iff_l L).mpr ⟨hp₁P.1, hp₁P.2, hqC, hq_nz,
                L.trans _ _ _ hqC hr₁C hp₁P.1 ((below0_iff_l L).mp hqr₁).2.2.2.2 ((below0_iff_l L).mp hr₁p₁).2.2.2.2⟩⟩).elim
            · exact (hperp₁ q hqC ⟨hqr₁, (below0_iff_l L).mpr ⟨hp₁P.1, hp₁P.2, hqC, hq_nz,
                L.trans _ _ _ hqC hr₂C hp₁P.1 ((below0_iff_l L).mp hqr₂).2.2.2.2 ((below0_iff_l L).mp hr₂p₁).2.2.2.2⟩⟩).elim
            · rfl
          · intro n hn p hpC hp_nz
            classical
            by_cases hcmp : ∃ s, N.mem s (ν.bound 0) ∧
                Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) s p ∧
                Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) s p₁
            · obtain ⟨s, hsC, hsp, hsp₁⟩ := hcmp
              have hs_nz := ((below0_iff_l L).mp hsp).2.2.2.1
              obtain ⟨G', gen', hsG'⟩ := internal_generic_l L f_cnt hf_cnt hsC hs_nz
              have hp₁G' : G' p₁ := gen'.upward s p₁ hsG' hp₁P.1 ((below0_iff_l L).mp hsp₁).2.2.2.2
              have hp₀G' : G' (ν.bound 3) := gen'.upward p₁ (ν.bound 3) hp₁G' hp₀' hp₁_p₀
              let E' := extension_l N hN (ν.bound 0) (ν.bound 1) (ν.bound 2) G'
              have hE' := preserves_zf_l L hN gen'
              let IE' := kp_pair_l (ZF.modelsKP hE')
              obtain ⟨k', kc', kf', ki'⟩ := check_map_l L hN gen' hp₀G'
              obtain ⟨x', hx'_v⟩ := name_value_l (R := ν.bound 1) (z := ν.bound 2) (U := G') x_nm
              let ξ_fn' : Env E' 2 := ⟨![k' (ν.bound 4), x'], fun _ => k' (ν.bound 0)⟩
              have hv_fn' : Env_val_d hN ρ_fn ξ_fn' := fun t => by
                cases t with
                | free _ => exact kc' _ _ hck0
                | bound j => exact Fin.cases (kc' _ _ (hchk' 0)) (Fin.cases hx'_v fun l => Fin.elim0 l) j
              have fx' := (Formula.satisfies_isFunctionFromTo_iff IE' hE'.1 ξ_fn' (.bound 1) (.bound 0) (.bound 0)).mp
                ((forcing_truth_l L hN gen' fn2_m fn2_cl ρ_fn ξ_fn' hv_fn').mp ⟨p₁, hp₁G', hp₁_f⟩)
              obtain ⟨b_m, hbm, hnbm⟩ := fx'.2.2 (k' n) ((image_member_l k' ki' kf').mpr hn)
              obtain ⟨m, hm, rfl⟩ := (kf' (ν.bound 4) b_m).mp hbm
              obtain ⟨u, hu⟩ := IN.total n m
              obtain ⟨s_u, hck_u, _, _⟩ := zf_check_l N hN hp₀' u
              have hku : E'.mem (k' u) x' := by
                obtain ⟨p_e, hp_e, hpex⟩ := hnbm
                exact kpair_unique_l E' hE'.1 hp_e (image_kpair_l k' kf' hu) ▸ hpex
              let ρ₂ : Env N 2 := ⟨![s_u, x_nm], fun _ => c0⟩
              let ξ₂ : Env E' 2 := ⟨![k' u, x'], fun _ => k' (ν.bound 0)⟩
              have hv₂ : Env_val_d hN ρ₂ ξ₂ := fun t => by
                cases t with
                | free _ => exact kc' _ _ hck0
                | bound j => exact Fin.cases (kc' _ _ hck_u) (Fin.cases hx'_v fun l => Fin.elim0 l) j
              obtain ⟨q_f, hqfG', hqf_f⟩ := (forcing_truth_l L hN gen' mem2_m mem2_cl ρ₂ ξ₂ hv₂).mpr hku
              obtain ⟨q, hqG', hq_s, hq_f⟩ := gen'.directed s q_f hsG' hqfG'
              have hqP := gen'.proper q hqG'
              have hq_force := (forces_regular_l L hN mem2_m ρ₂ (env_val_name_l hN hv₂)).1
                q_f q (gen'.proper q_f hqfG').1 ⟨hqP.1, hqP.2, hq_f⟩ hqf_f
              have hq_p : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q p :=
                (below0_iff_l L).mpr ⟨hpC, hp_nz, hqP.1, hqP.2,
                  L.trans _ _ _ hqP.1 hsC hpC hq_s ((below0_iff_l L).mp hsp).2.2.2.2⟩
              have hq_p₁ : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q p₁ :=
                (below0_iff_l L).mpr ⟨hp₁P.1, hp₁P.2, hqP.1, hqP.2,
                  L.trans _ _ _ hqP.1 hsC hp₁P.1 hq_s ((below0_iff_l L).mp hsp₁).2.2.2.2⟩
              have hq_q : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q q :=
                (below0_iff_l L).mpr ⟨hqP.1, hqP.2, hqP.1, hqP.2, L.refl q hqP.1⟩
              exact ⟨q, hqP.1, m, hm, q, hqP.1, hq_p, hq_q,
                (hσ_iff n m q hn hm hqP.1 hqP.2).mpr (Or.inl ⟨hq_p₁, u, s_u, hu, hck_u, hq_force⟩)⟩
            · have hp_b : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) p p :=
                (below0_iff_l L).mpr ⟨hpC, hp_nz, hpC, hp_nz, L.refl p hpC⟩
              exact ⟨p, hpC, e₀, he₀_ω, p, hpC, hp_b, hp_b,
                (hσ_iff n e₀ p hn he₀_ω hpC hp_nz).mpr (Or.inr ⟨fun s hs h => hcmp ⟨s, hs, h⟩, rfl⟩)⟩
        -- G 在 p₁ 下命中稠密分支见证 r ∈ G！
        let ρD : Env N 12 := ⟨[ν.bound 0, ν.bound 1, ν.bound 2, ν.bound 4, ν.bound 6,
          ν.bound 8, ν.bound 9, ν.bound 12, ν.bound 13, p₁, σ, e₀].get, fun _ => ν.bound 0⟩
        let φD : UnarySchema 12 := {
          code := closedₛ set! (r C' Q' z' ω' Y' Up' Un' Wp' Wn' p₁ σ _)
            ⟪Below0_d(C', Q', z', r, p₁) ∧
              ((∃ τ ∈ Wp', Forced_branch0_d(C', Q', z', ω', Y', Up', σ, τ, r)) ∨
               (∃ τ ∈ Wn', Forced_branch0_d(C', Q', z', ω', Y', Un', σ, τ, r)))⟫ }
        obtain ⟨D_br, hD_br⟩ := ZF.separation_exists_d hN φD ρD (ν.bound 0)
        have hD_iff r : N.mem r D_br ↔ Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) r p₁ ∧
            ((∃ τ, N.mem τ (ν.bound 12) ∧ Forced_branch0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) (ν.bound 4) (ν.bound 6) (ν.bound 8) σ τ r) ∨
             (∃ τ, N.mem τ (ν.bound 13) ∧ Forced_branch0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) (ν.bound 4) (ν.bound 6) (ν.bound 9) σ τ r)) := by
          rw [hD_br r]
          simp only [schema_read, φD, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
            Formula.satisfies_existsMem_iff, below0_sat_l hN.1, forced_branch0_sat_l hN.1,
            Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
          exact ⟨And.right, fun h => ⟨h.1.1, h⟩⟩
        have hdense_br : Dense_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) (fun r => N.mem r D_br) p₁ := by
          intro q hq
          obtain ⟨r, hrC, hrq, hside⟩ := hdense' σ hσ_Pre hnice_σ q hq.1 hq.2.1
          have hrB := ((below0_iff_l L).mp hrq).2.2
          have hrp₁ : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) r p₁ :=
            (below0_iff_l L).mpr ⟨hp₁P.1, hp₁P.2, hrC, hrB.2.1, L.trans _ _ _ hrC hq.1 hp₁P.1 hrB.2.2 hq.2.2⟩
          exact ⟨r, hrB, (hD_iff r).mpr ⟨hrp₁, hside⟩⟩
        obtain ⟨r, hrG, hrD⟩ := gen.meets p₁ hp₁G D_br hdense_br
        obtain ⟨hrp₁, hside⟩ := (hD_iff r).mp hrD
        -- 在 E = N[G] 中将 τ 解码为真实树分支 q_br : k(ω') → k(Y')
        have decode_branch {U_sd τ : N.Domain}
            (hfb : Forced_branch0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) (ν.bound 4) (ν.bound 6) U_sd σ τ r) :
            Tp_projection_d IE (k (ν.bound 4)) (k (ν.bound 4)) (k (ν.bound 6)) (k (ν.bound 7)) (k U_sd) x := by
          let φP : UnarySchema 4 := {
            code := closedₛ set! (q C' Q' z' r) ⟪Below0_d(C', Q', z', q, r)⟫ }
          obtain ⟨τ_nm, hτ_nm, hτ_iff⟩ := ub_nice_name_exists_l hN (ω := ν.bound 4) (p := ν.bound 3)
            (D := ν.bound 6) (σ := τ) hp₀'
            (fun q => Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q r)
            ⟨4, φP, envₛ[ν.bound 0, ν.bound 1, ν.bound 2, r], fun q => by
              simp only [schema_read, φP, below0_sat_l hN.1]; rfl⟩
            (fun q hq => ⟨hq.1, ((below0_iff_l L).mp hq).2.2.2.1⟩)
          obtain ⟨q_br, hq_val⟩ := name_value_l (R := ν.bound 1) (z := ν.bound 2) (U := G) hτ_nm
          have mem_q w : E.mem w q_br ↔ ∃ n y u r₂, N.mem n (ν.bound 4) ∧ N.mem y (ν.bound 6) ∧
              KPair_d N u n y ∧ w = k u ∧ G r₂ ∧
              Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) r₂ r ∧ Ub_rel_entry0_d n y r₂ τ := by
            refine (qval_mem_l L hN gen hq_val).trans ⟨?_, ?_⟩
            · rintro ⟨s, r₂, ⟨v, hv, hvτ⟩, hr₂G, hsv⟩
              obtain ⟨s', r₂', u, n, y, hr₂_r, hn, hy, hu, hck, hv', hub⟩ := (hτ_iff v).mp hvτ
              obtain ⟨rfl, rfl⟩ := kpair_injective_l N hv hv'
              exact ⟨n, y, u, r₂, hn, hy, hu, qval_unique_l hsv (kc u s hck), hr₂G, hr₂_r, hub⟩
            · rintro ⟨n, y, u, r₂, hn, hy, hu, rfl, hr₂G, hr₂_r, hub⟩
              obtain ⟨s, hck, _, _⟩ := zf_check_l N hN hp₀' u
              obtain ⟨v, hv⟩ := IN.total s r₂
              exact ⟨s, r₂, ⟨v, hv, (hτ_iff v).mpr ⟨s, r₂, u, n, y, hr₂_r, hn, hy, hu, hck, hv, hub⟩⟩,
                hr₂G, kc u s hck⟩
          have pair_q n y (hn : N.mem n (ν.bound 4)) (hy : N.mem y (ν.bound 6)) :
              E.PairMember IE (k n) (k y) q_br ↔
                ∃ r₂, G r₂ ∧ Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) r₂ r ∧ Ub_rel_entry0_d n y r₂ τ := by
            constructor
            · rintro ⟨w, hwny, hwq⟩
              obtain ⟨n', y', u, r₂, _, _, hu, rfl, hr₂G, hr₂_r, hub⟩ := (mem_q w).mp hwq
              obtain ⟨en, ey⟩ := kpair_injective_l E (image_kpair_l k kf hu) hwny
              exact ⟨r₂, hr₂G, hr₂_r, ki en ▸ ki ey ▸ hub⟩
            · rintro ⟨r₂, hr₂G, hr₂_r, hub⟩
              obtain ⟨u, hu⟩ := IN.total n y
              exact ⟨k u, image_kpair_l k kf hu,
                (mem_q (k u)).mpr ⟨n, y, u, r₂, hn, hy, hu, rfl, hr₂G, hr₂_r, hub⟩⟩
          have hit_n (n : N.Domain) (hn : N.mem n (ν.bound 4)) :
              ∃ m y g, N.mem m (ν.bound 4) ∧ N.mem y (ν.bound 6) ∧ KPair_d N y m g ∧
                E.PairMember IE (k n) (k m) x ∧ E.PairMember IE (k n) (k y) q_br := by
            let ρM : Env N 9 := ⟨[ν.bound 0, ν.bound 1, ν.bound 2, ν.bound 4, ν.bound 6, r, σ, τ, n].get,
              fun _ => ν.bound 0⟩
            let φM : UnarySchema 9 := {
              code := closedₛ set! (q₂ C' Q' z' ω' Y' r σ τ n)
                ⟪Below0_d(C', Q', z', q₂, r) ∧ ∃ m ∈ ω', ∃ y ∈ Y', ∃ r₁ ∈ C', ∃ r₂ ∈ C',
                  Below0_d(C', Q', z', q₂, r₁) ∧ Below0_d(C', Q', z', r₂, r) ∧ Below0_d(C', Q', z', q₂, r₂) ∧
                  (∃ s ∈ y, ∃ g ∈ s, kpair0_sat_l(y, m, g)) ∧
                  Ub_rel_entry0_d(n, m, r₁, σ) ∧ Ub_rel_entry0_d(n, y, r₂, τ)⟫ }
            obtain ⟨D_m, hD_m⟩ := ZF.separation_exists_d hN φM ρM (ν.bound 0)
            have hDm_iff q₂ : N.mem q₂ D_m ↔ Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r ∧
                ∃ m, N.mem m (ν.bound 4) ∧ ∃ y, N.mem y (ν.bound 6) ∧
                ∃ r₁, N.mem r₁ (ν.bound 0) ∧ ∃ r₂, N.mem r₂ (ν.bound 0) ∧
                Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r₁ ∧
                Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) r₂ r ∧
                Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r₂ ∧
                (∃ s, N.mem s y ∧ ∃ g, N.mem g s ∧ KPair_d N y m g) ∧
                Ub_rel_entry0_d n m r₁ σ ∧ Ub_rel_entry0_d n y r₂ τ := by
              rw [hD_m q₂]
              simp only [schema_read, φM, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
                below0_sat_l hN.1, kpair0_sat_l hN.1, ub_rel_entry0_sat_l,
                Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
              exact ⟨And.right, fun h => ⟨h.1.1, h⟩⟩
            have hdense_m : Dense_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) (fun q₂ => N.mem q₂ D_m) r := by
              intro q₁ hq₁
              have hrP := gen.proper r hrG
              obtain ⟨q₂, _, m, hm, y, hy, r₁, hr₁, r₂, hr₂, hq₂₁, hq₂r₁, hr₂r, hq₂r₂, hy_mg, hubσ, hubτ⟩ :=
                hfb.2.1 n hn q₁ hq₁.1 ((below0_iff_l L).mpr ⟨hrP.1, hrP.2, hq₁⟩)
              have hq₂B := ((below0_iff_l L).mp hq₂₁).2.2
              have hq₂r : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r :=
                (below0_iff_l L).mpr ⟨hrP.1, hrP.2, hq₂B.1, hq₂B.2.1,
                  L.trans _ _ _ hq₂B.1 hq₁.1 hrP.1 hq₂B.2.2 hq₁.2.2⟩
              exact ⟨q₂, hq₂B, (hDm_iff q₂).mpr
                ⟨hq₂r, m, hm, y, hy, r₁, hr₁, r₂, hr₂, hq₂r₁, hr₂r, hq₂r₂, hy_mg, hubσ, hubτ⟩⟩
            obtain ⟨q₂, hq₂G, hq₂D⟩ := gen.meets r hrG D_m hdense_m
            obtain ⟨hq₂r, m, hm, y, hy, r₁, hr₁C, r₂, hr₂C, hq₂r₁, hr₂r, hq₂r₂, ⟨_, _, g, _, hymg⟩, hubσ, hubτ⟩ :=
              (hDm_iff q₂).mp hq₂D
            have hr₁G : G r₁ := gen.upward q₂ r₁ hq₂G hr₁C ((below0_iff_l L).mp hq₂r₁).2.2.2.2
            have hr₂G : G r₂ := gen.upward q₂ r₂ hq₂G hr₂C ((below0_iff_l L).mp hq₂r₂).2.2.2.2
            have hr₁_nz := (gen.proper r₁ hr₁G).2
            have hq₂_p₁ : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ p₁ :=
              (below0_iff_l L).mpr ⟨hp₁P.1, hp₁P.2, (gen.proper q₂ hq₂G).1, (gen.proper q₂ hq₂G).2,
                L.trans _ _ _ (gen.proper q₂ hq₂G).1 (gen.proper r hrG).1 hp₁P.1
                  ((below0_iff_l L).mp hq₂r).2.2.2.2 ((below0_iff_l L).mp hrp₁).2.2.2.2⟩
            rcases (hσ_iff n m r₁ hn hm hr₁C hr₁_nz).mp hubσ with ⟨_, u, s_u, hu, hck_u, hfr₁⟩ | ⟨hperp, _⟩
            · have hku_x : E.mem (k u) x :=
                (forcing_truth_l L hN gen mem2_m mem2_cl ⟨![s_u, x_nm], fun _ => c0⟩
                  ⟨![k u, x], fun _ => k (ν.bound 0)⟩ (fun t => by
                    cases t with
                    | free _ => exact kc _ _ hck0
                    | bound j => exact Fin.cases (kc _ _ hck_u) (Fin.cases hx_val fun l => Fin.elim0 l) j)).mp
                  ⟨r₁, hr₁G, hfr₁⟩
              exact ⟨m, y, g, hm, hy, hymg, ⟨k u, image_kpair_l k kf hu, hku_x⟩,
                (pair_q n y hn hy).mpr ⟨r₂, hr₂G, hr₂r, hubτ⟩⟩
            · exact (hperp q₂ (gen.proper q₂ hq₂G).1 ⟨hq₂r₁, hq₂_p₁⟩).elim
          have fq_br : E.IsSetFunctionFromTo IE q_br (k (ν.bound 4)) (k (ν.bound 6)) := by
            have hrel : ∀ w, E.mem w q_br → ∃ a b, KPair_d E w a b := fun w hwq => by
              obtain ⟨n, y, u, _, _, _, hu, rfl, _⟩ := (mem_q w).mp hwq
              exact ⟨k n, k y, image_kpair_l k kf hu⟩
            have hsingle : ∀ a b₁ b₂, E.PairMember IE a b₁ q_br → E.PairMember IE a b₂ q_br → b₁ = b₂ := by
              rintro a b₁ b₂ ⟨w₁, hw₁, hq₁⟩ ⟨w₂, hw₂, hq₂⟩
              obtain ⟨n₁, y₁, u₁, r₁, hn₁, hy₁, hu₁, rfl, hr₁G, hr₁r, hub₁⟩ := (mem_q w₁).mp hq₁
              obtain ⟨n₂, y₂, u₂, r₂, _, hy₂, hu₂, rfl, hr₂G, hr₂r, hub₂⟩ := (mem_q w₂).mp hq₂
              obtain ⟨rfl, rfl⟩ := kpair_injective_l E (image_kpair_l k kf hu₁) hw₁
              obtain ⟨en, rfl⟩ := kpair_injective_l E (image_kpair_l k kf hu₂) hw₂
              have rfl_n : n₁ = n₂ := ki en; subst rfl_n
              obtain ⟨q_c, hqcG, hqcr₁, hqcr₂⟩ := gen.directed r₁ r₂ hr₁G hr₂G
              have hqcP := gen.proper q_c hqcG; have hr₁P := gen.proper r₁ hr₁G; have hr₂P := gen.proper r₂ hr₂G
              have hrP := gen.proper r hrG
              exact congrArg k (hfb.1 q_c hqcP.1
                ((below0_iff_l L).mpr ⟨hrP.1, hrP.2, hqcP.1, hqcP.2,
                  L.trans _ _ _ hqcP.1 hr₁P.1 hrP.1 hqcr₁ ((below0_iff_l L).mp hr₁r).2.2.2.2⟩)
                n₁ hn₁ y₁ hy₁ y₂ hy₂ r₁ hr₁P.1 r₂ hr₂P.1
                ((below0_iff_l L).mpr ⟨hr₁P.1, hr₁P.2, hqcP.1, hqcP.2, hqcr₁⟩)
                ((below0_iff_l L).mpr ⟨hr₂P.1, hr₂P.2, hqcP.1, hqcP.2, hqcr₂⟩) hub₁ hub₂)
            have htot : ∀ a, E.mem a (k (ν.bound 4)) →
                ∃ b, E.mem b (k (ν.bound 6)) ∧ E.PairMember IE a b q_br := fun a ha => by
              obtain ⟨n, hn, rfl⟩ := (kf (ν.bound 4) a).mp ha
              obtain ⟨_, y, _, _, hy, _, _, hny⟩ := hit_n n hn
              exact ⟨k y, (image_member_l k ki kf).mpr hy, hny⟩
            refine ⟨⟨hrel, hsingle⟩, fun a => ⟨fun ha => (htot a ha).elim fun b hb => ⟨b, hb.2⟩, ?_⟩, htot⟩
            rintro ⟨b, w, hw', hwq⟩
            obtain ⟨n, _, u, _, hn, _, hu, rfl, _⟩ := (mem_q w).mp hwq
            obtain ⟨rfl, _⟩ := kpair_injective_l E (image_kpair_l k kf hu) hw'
            exact (image_member_l k ki kf).mpr hn
          have hwE : E.IsOmega (k (ν.bound 4)) := image_omega_kp_l k ki kf hN (ZF.modelsKP hE) hw'
          have spaceE := image_fseq_l hN hE k ki kf hw' hwE space'
          have br_q : Branch_d (k (ν.bound 7)) (k U_sd) q_br :=
            (tree_branch_l IE hE hwE spaceE fq_br).mpr fun l' hl' => by
              obtain ⟨l, hl, rfl⟩ := (kf (ν.bound 4) l').mp hl'
              let ρL : Env N 8 := ⟨[ν.bound 0, ν.bound 1, ν.bound 2, ν.bound 6, U_sd, r, τ, l].get,
                fun _ => ν.bound 0⟩
              let φL : UnarySchema 8 := {
                code := closedₛ set! (q₂ C' Q' z' Y' U_sd r τ l)
                  ⟪Below0_d(C', Q', z', q₂, r) ∧ ∃ u ∈ U_sd, Fn0_d(l, Y', u) ∧
                    ∀ i ∈ l, ∀ y ∈ Y', rd_entry0_sat_l(i, y, u) →
                      ∃ r₂ ∈ C', Below0_d(C', Q', z', r₂, r) ∧ Below0_d(C', Q', z', q₂, r₂) ∧
                        Ub_rel_entry0_d(i, y, r₂, τ)⟫ }
              obtain ⟨D_l, hD_l⟩ := ZF.separation_exists_d hN φL ρL (ν.bound 0)
              have hDl_iff q₂ : N.mem q₂ D_l ↔ Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r ∧
                  ∃ u, N.mem u U_sd ∧ Fn0_d l (ν.bound 6) u ∧
                  ∀ i, N.mem i l → ∀ y, N.mem y (ν.bound 6) → Rd_entry_d i y u →
                    ∃ r₂, N.mem r₂ (ν.bound 0) ∧ Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) r₂ r ∧
                      Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r₂ ∧ Ub_rel_entry0_d i y r₂ τ := by
                rw [hD_l q₂]
                simp only [schema_read, φL, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
                  Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
                  below0_sat_l hN.1, fn0_sat_l hN.1, rd_entry0_sat_l hN.1, ub_rel_entry0_sat_l,
                  Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
                exact ⟨And.right, fun h => ⟨h.1.1, h⟩⟩
              have hdense_l : Dense_d N (ν.bound 0) (ν.bound 1) (ν.bound 2) (fun q₂ => N.mem q₂ D_l) r := by
                intro q₁ hq₁
                have hrP := gen.proper r hrG
                obtain ⟨q₂, _, u, huU, hq₂₁, hfu, hrul⟩ :=
                  hfb.2.2 l hl q₁ hq₁.1 ((below0_iff_l L).mpr ⟨hrP.1, hrP.2, hq₁⟩)
                have hq₂B := ((below0_iff_l L).mp hq₂₁).2.2
                have hq₂r : Below0_d (ν.bound 0) (ν.bound 1) (ν.bound 2) q₂ r :=
                  (below0_iff_l L).mpr ⟨hrP.1, hrP.2, hq₂B.1, hq₂B.2.1,
                    L.trans _ _ _ hq₂B.1 hq₁.1 hrP.1 hq₂B.2.2 hq₁.2.2⟩
                exact ⟨q₂, hq₂B, (hDl_iff q₂).mpr ⟨hq₂r, u, huU, hfu, hrul⟩⟩
              obtain ⟨q₂, hq₂G, hq₂D⟩ := gen.meets r hrG D_l hdense_l
              obtain ⟨_, u, huU, hfu, hrul⟩ := (hDl_iff q₂).mp hq₂D
              have fuE := image_function_l (hEM := hN.1) (hPM := KP.exists_pair hKPN)
                (hEN := hE.1) (hPN := KP.exists_pair (ZF.modelsKP hE)) k ki kf (fn0_function_l hKPN hfu)
              have hku_sub : E.MemberSubset (k u) q_br := fun w' hw' => by
                obtain ⟨w, hwu, rfl⟩ := (kf u w').mp hw'
                obtain ⟨i, hi, y, hy, hwiy⟩ := hfu.1 w hwu
                obtain ⟨r₂, hr₂C, hr₂r, hq₂r₂, hubτ⟩ := hrul i hi y hy ⟨w, hwiy, hwu⟩
                have hr₂G : G r₂ := gen.upward q₂ r₂ hq₂G hr₂C ((below0_iff_l L).mp hq₂r₂).2.2.2.2
                exact (mem_q (k w)).mpr ⟨i, y, w, r₂, hw'.transitive hKPN l hl i hi, hy, hwiy, rfl, hr₂G, hr₂r, hubτ⟩
              exact ⟨k u, (image_member_l k ki kf).mpr huU, (ds_restrict_iff_l IE fuE fq_br.1).mpr hku_sub⟩
          have lft_q : E.IsLeftFunctionProjection IE x q_br (k (ν.bound 4)) (k (ν.bound 4)) := ⟨fx, fun a b => by
            constructor
            · intro hab
              obtain ⟨n, hn, rfl⟩ := (kf (ν.bound 4) a).mp (fx.input_mem_of_pairMember hab)
              obtain ⟨m, y, g, _, _, hymg, hnmx, hnyq⟩ := hit_n n hn
              have eb : k m = b := fx.1.2 (k n) (k m) b hnmx hab
              exact eb ▸ ⟨k y, k g, hnyq, image_kpair_l k kf hymg⟩
            · rintro ⟨y', g', hay', hy'bg'⟩
              obtain ⟨n, hn, rfl⟩ := (kf (ν.bound 4) a).mp (fq_br.input_mem_of_pairMember hay')
              obtain ⟨m, y, g, _, _, hymg, hnmx, hnyq⟩ := hit_n n hn
              have ey' : k y = y' := fq_br.1.2 (k n) (k y) y' hnyq hay'
              subst ey'
              obtain ⟨eb, _⟩ := kpair_injective_l E (image_kpair_l k kf hymg) hy'bg'
              exact eb ▸ hnmx⟩
          exact ⟨q_br, fq_br, br_q, lft_q⟩
        rcases hside with ⟨τ, _, hfb⟩ | ⟨τ, _, hfb⟩
        · exact Or.inl (decode_branch hfb)
        · exact Or.inr (decode_branch hfb)
      exact (td_cover_sat_l IE hE.1 ξ
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr
        (by simpa only [Definitional.Term.eval, eq_ξ] using covE))
    hZF hZF ρ O names_η hp₀ hp₀_nz hctx
  exact (forces_env_l hZF.1 td_cover0_m td_cover0_closed_l _ η (by intro i; fin_cases i <;> rfl) p₀).mp hf

/-- `Ub_force_cover_d` 与纯 `IsDelta0` 稠密覆盖句的完整双向等价定理（纯 ZF）。 -/
theoremₛ ub_force_cover_iff_dense0_l (hZF : M.Models ZF)
    {C Q z ω Γ Y F U_pos U_neg D_re P_re D_ωYC P_Y : M.Domain}
    (O : Cond_order_d M C Q z) (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZF)) Y ω Γ)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω Y F)
    (tree_pos : Tree_d F U_pos) (tree_neg : Tree_d F U_neg)
    (hD_re : ∀ w, M.mem w D_re ↔ ∃ u, ∃ r, M.mem r C ∧ ∃ n, M.mem n ω ∧ ∃ m, M.mem m ω ∧
      KPair_d M u n m ∧ KPair_d M w u r)
    (hP_re : M.IsPowerSetOf P_re D_re)
    (hD_ωYC : ∀ w, M.mem w D_ωYC ↔ ∃ u, ∃ r, M.mem r C ∧ ∃ n, M.mem n ω ∧ ∃ y, M.mem y Y ∧
      KPair_d M u n y ∧ KPair_d M w u r)
    (hP_Y : M.IsPowerSetOf P_Y D_ωYC) :
    Ub_force_cover_d C Q z ω Y F U_pos U_neg ↔
      (∀ σ, M.mem σ P_re → Ub_nice_rel0_d C Q z ω σ →
        ∀ p, M.mem p C → p ≠ z → ∃ r, M.mem r C ∧ Below0_d C Q z r p ∧
          ((∃ τ, M.mem τ P_Y ∧ Forced_branch0_d C Q z ω Y U_pos σ τ r) ∨
           (∃ τ, M.mem τ P_Y ∧ Forced_branch0_d C Q z ω Y U_neg σ τ r))) :=
  ⟨fun fcov _ _ hnice p hp hp_nz =>
    ub_force_cover_to_dense_l hZF O hw pair space tree_pos tree_neg fcov hD_ωYC hP_Y hnice hp hp_nz,
   ub_dense_to_force_cover_l hZF O hw pair space tree_pos tree_neg hD_re hP_re⟩

/-! ## 三、`Ub_tree_pair_d` 向极限秩层 `(V_θ, ∈)` 的下传与互补树秩压缩主定理 `ub_tree_compress_l` -/

/-- 将已属于极限秩层 `Y = V_θ` 的 `Ub_tree_pair_d` 沿 `IsDelta0` 稠密刻画下传至集合模型 `(Y, ∈) ⊨ ZF`
（同时闭合本文件 `(V_κ, ∈)` 内部输出与任务 2 `dw_cert0_height_top_force_l` 的 `pull_smem_l`！）。 -/
theoremₛ Ub_tree_pair_d.pull_limit_smem_l (hZF : M.Models ZF)
    {θ Y c S : M.Domain} (rY : V_d (kp_pair_l (ZF.modelsKP hZF)) θ Y) (lim : M.IsLimitOrdinal θ)
    (srcY : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c Y S)
    (hNY : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := S) srcY.1.2.1).Models ZF)
    {C R_C z_C ω Γ Y_al F U_pos U_neg :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := S) srcY.1.2.1).Domain}
    (tp : Ub_tree_pair_d hZF C.val R_C.val z_C.val ω.val Γ.val Y_al.val F.val U_pos.val U_neg.val) :
    Ub_tree_pair_d hNY C R_C z_C ω Γ Y_al F U_pos U_neg := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let NY := smdl_structure_l I (R := S) srcY.1.2.1
  let INY := kp_pair_l (ZF.modelsKP hNY)
  have trY := v_transitive_l I rY
  have ni : Function.Injective (Subtype.val : NY.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have nf := smem_full_l I srcY trY
  have hwNY : NY.IsOmega ω := by
    obtainₛ w, hwn := ⟪ωₛ[NY]⟫
    have moved : M.IsOmega w.val := image_omega_kp_l Subtype.val ni nf hNY hKP hwn
    exact (ni (moved.eq_l hZF.1 tp.omega)) ▸ hwn
  have ONY : Cond_order_d NY C R_C z_C := by
    have entry_iff (p q : NY.Domain) : Entry_d NY p q R_C ↔ Entry_d M p.val q.val R_C.val :=
      (image_entry_iff_l Subtype.val ni nf (KP.exists_pair (ZF.modelsKP hNY)) hZF.1 p q R_C).symm
    exact ⟨fun p hp => (entry_iff p p).mpr (tp.order.refl p.val ((image_member_l Subtype.val ni nf).mp hp)),
      fun p q r hp hq hr pq qr => (entry_iff p r).mpr (tp.order.trans p.val q.val r.val
        ((image_member_l Subtype.val ni nf).mp hp) ((image_member_l Subtype.val ni nf).mp hq)
        ((image_member_l Subtype.val ni nf).mp hr) ((entry_iff p q).mp pq) ((entry_iff q r).mp qr)),
      fun p hp pz => ni (tp.order.zero p.val ((image_member_l Subtype.val ni nf).mp hp) ((entry_iff p z_C).mp pz))⟩
  have pairNY : NY.IsCartesianProduct INY Y_al ω Γ := (prod0_iff_l (ZF.modelsKP hNY)).mp (by
    let ρ : Env NY 3 := ⟨![ω, Γ, Y_al], fun _ => ω⟩
    apply (prod0_sat_l hNY.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    apply (delta0_image_l Subtype.val ni nf (prod0_delta_l ..) ρ).mpr
    exact (prod0_sat_l hZF.1 (image_env_l Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
      ((prod0_iff_l hKP).mpr tp.pair))
  have spaceNY : Fseq_space_d INY ω Y_al F := by
    obtain ⟨F', space'⟩ := ZF.fseq_space_exists_l INY hNY hwNY Y_al
    have space'M := image_fseq_l hNY hZF Subtype.val ni nf hwNY tp.omega space'
    have eqF : F' = F := ni (hZF.1.eq_of_same_members F'.val F.val fun s => (space'M s).trans (tp.space s).symm)
    exact eqF ▸ space'
  have pull_tree {U_t : NY.Domain} (htr : Tree_d F.val U_t.val) : Tree_d F U_t :=
    (tree0_iff_l hNY hwNY spaceNY).mp (by
      let ρ : Env NY 3 := ⟨![ω, Y_al, U_t], fun _ => ω⟩
      apply (tree0_sat_l hNY.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      apply (delta0_image_l Subtype.val ni nf (tree0_delta_l ..) ρ).mpr
      exact (tree0_sat_l hZF.1 (image_env_l Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
        ((tree0_iff_l hZF tp.omega tp.space).mpr htr))
  have tposNY := pull_tree tp.tree_pos
  have tnegNY := pull_tree tp.tree_neg
  -- 在 V_θ 内构造原始关系幂集 P_re, P_Y ∈ V_θ，用纯 Δ₀ 稠密等价一行下传力迫覆盖！
  obtain ⟨D_ω, hD_ω⟩ := KP.kprod_exists_l hKP ω.val ω.val
  have hDω_Y := ZF.v_product_mem_l I hZF rY lim ω.property ω.property hD_ω
  obtain ⟨D_re, hD_re0⟩ := KP.kprod_exists_l hKP D_ω C.val
  have hDre_Y := ZF.v_product_mem_l I hZF rY lim hDω_Y C.property hD_re0
  obtain ⟨P_re, hP_re⟩ := v_power_exists_l I hKP rY hDre_Y
  have hPre_Y := v_power_mem_l I rY lim hDre_Y hP_re
  obtain ⟨D_ωY, hD_ωY⟩ := KP.kprod_exists_l hKP ω.val Y_al.val
  have hDωY_Y := ZF.v_product_mem_l I hZF rY lim ω.property Y_al.property hD_ωY
  obtain ⟨D_ωYC, hD_ωYC0⟩ := KP.kprod_exists_l hKP D_ωY C.val
  have hDωYC_Y := ZF.v_product_mem_l I hZF rY lim hDωY_Y C.property hD_ωYC0
  obtain ⟨P_Y, hP_Y⟩ := v_power_exists_l I hKP rY hDωYC_Y
  have hPY_Y := v_power_mem_l I rY lim hDωYC_Y hP_Y
  have hD_re_char w : M.mem w D_re ↔ ∃ u, ∃ r, M.mem r C.val ∧ ∃ n, M.mem n ω.val ∧ ∃ m, M.mem m ω.val ∧
      KPair_d M u n m ∧ KPair_d M w u r :=
    (hD_re0 w).trans ⟨fun ⟨u, hu, r, hr, hw⟩ =>
      let ⟨n, hn, m, hm, hunm⟩ := (hD_ω u).mp hu; ⟨u, r, hr, n, hn, m, hm, hunm, hw⟩,
     fun ⟨u, r, hr, n, hn, m, hm, hunm, hw⟩ => ⟨u, (hD_ω u).mpr ⟨n, hn, m, hm, hunm⟩, r, hr, hw⟩⟩
  have hD_ωYC_char w : M.mem w D_ωYC ↔ ∃ u, ∃ r, M.mem r C.val ∧ ∃ n, M.mem n ω.val ∧ ∃ y, M.mem y Y_al.val ∧
      KPair_d M u n y ∧ KPair_d M w u r :=
    (hD_ωYC0 w).trans ⟨fun ⟨u, hu, r, hr, hw⟩ =>
      let ⟨n, hn, y, hy, huny⟩ := (hD_ωY u).mp hu; ⟨u, r, hr, n, hn, y, hy, huny, hw⟩,
     fun ⟨u, r, hr, n, hn, y, hy, huny, hw⟩ => ⟨u, (hD_ωY u).mpr ⟨n, hn, y, hy, huny⟩, r, hr, hw⟩⟩
  have hdenseM := (ub_force_cover_iff_dense0_l hZF tp.order tp.omega tp.pair tp.space tp.tree_pos tp.tree_neg
    hD_re_char hP_re hD_ωYC_char hP_Y).mp tp.force_cover
  let D_re' : NY.Domain := ⟨D_re, hDre_Y⟩
  let P_re' : NY.Domain := ⟨P_re, hPre_Y⟩
  let P_Y' : NY.Domain := ⟨P_Y, hPY_Y⟩
  have hD_re_NY (w : NY.Domain) : NY.mem w D_re' ↔
      ∃ u, ∃ r, NY.mem r C ∧ ∃ n, NY.mem n ω ∧ ∃ m, NY.mem m ω ∧ KPair_d NY u n m ∧ KPair_d NY w u r := by
    refine ((image_member_l Subtype.val ni nf).trans (hD_re_char w.val)).trans ⟨?_, ?_⟩
    · rintro ⟨u, r, hr, n, hn, m, hm, hunm, hwur⟩
      have huY : M.mem u Y := trY D_ω hDω_Y u ((hD_ω u).mpr ⟨n, hn, m, hm, hunm⟩)
      exact ⟨⟨u, huY⟩, ⟨r, trY C.val C.property r hr⟩, (image_member_l Subtype.val ni nf).mpr hr,
        ⟨n, trY ω.val ω.property n hn⟩, (image_member_l Subtype.val ni nf).mpr hn,
        ⟨m, trY ω.val ω.property m hm⟩, (image_member_l Subtype.val ni nf).mpr hm,
        (image_kpair_iff_l (ZF.modelsKP hNY) hZF.1 Subtype.val ni nf).mpr hunm,
        (image_kpair_iff_l (ZF.modelsKP hNY) hZF.1 Subtype.val ni nf).mpr hwur⟩
    · rintro ⟨u, r, hr, n, hn, m, hm, hunm, hwur⟩
      exact ⟨u.val, r.val, (image_member_l Subtype.val ni nf).mp hr,
        n.val, (image_member_l Subtype.val ni nf).mp hn, m.val, (image_member_l Subtype.val ni nf).mp hm,
        image_kpair_l Subtype.val nf hunm, image_kpair_l Subtype.val nf hwur⟩
  have hP_re_NY : NY.IsPowerSetOf P_re' D_re' := fun σ =>
    (image_member_l Subtype.val ni nf).trans ((hP_re σ.val).trans (image_subset_iff_l Subtype.val ni nf).symm)
  let δ_m : Formula 1 9 :=
    Formula.forallMem (.bound 7) (.imp (ub_nice_rel0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) .newest)
      (Formula.forallMem (.bound 0).weaken (.imp (.neg (Formula.extensionalEq .newest (.bound 2).weaken.weaken))
        (Formula.existsMem (.bound 0).weaken.weaken
          (.conj (below0_m (.bound 0).weaken.weaken.weaken (.bound 1).weaken.weaken.weaken
              (.bound 2).weaken.weaken.weaken .newest (.bound 1))
            (.disj
              (Formula.existsMem (.bound 8).weaken.weaken.weaken
                (forced_branch0_m (.bound 0).weaken.weaken.weaken.weaken (.bound 1).weaken.weaken.weaken.weaken
                  (.bound 2).weaken.weaken.weaken.weaken (.bound 3).weaken.weaken.weaken.weaken
                  (.bound 4).weaken.weaken.weaken.weaken (.bound 5).weaken.weaken.weaken.weaken
                  (.bound 3) .newest (.bound 1)))
              (Formula.existsMem (.bound 8).weaken.weaken.weaken
                (forced_branch0_m (.bound 0).weaken.weaken.weaken.weaken (.bound 1).weaken.weaken.weaken.weaken
                  (.bound 2).weaken.weaken.weaken.weaken (.bound 3).weaken.weaken.weaken.weaken
                  (.bound 4).weaken.weaken.weaken.weaken (.bound 6).weaken.weaken.weaken.weaken
                  (.bound 3) .newest (.bound 1)))))))))
  have hδ_delta : δ_m.IsDelta0 :=
    .forallMem _ (.imp (ub_nice_rel0_delta_l ..) (.forallMem _ (.imp (.neg (.atom _ _ _))
      (.existsMem _ (.conj (below0_delta_l ..)
        (.disj (.existsMem _ (forced_branch0_delta_l ..)) (.existsMem _ (forced_branch0_delta_l ..))))))))
  let ρ_NY : Env NY 9 := ⟨[C, R_C, z_C, ω, Y_al, U_pos, U_neg, P_re', P_Y'].get, fun _ => ω⟩
  have hsat_M : Formula.satisfies (image_env_l Subtype.val ρ_NY) δ_m := by
    simp only [δ_m, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      ub_nice_rel0_sat_l hZF.1, below0_sat_l hZF.1, forced_branch0_sat_l hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    exact hdenseM
  have hsat_NY : Formula.satisfies ρ_NY δ_m := (delta0_image_l Subtype.val ni nf hδ_delta ρ_NY).mpr hsat_M
  simp only [δ_m, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hNY.1,
    ub_nice_rel0_sat_l hNY.1, below0_sat_l hNY.1, forced_branch0_sat_l hNY.1,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at hsat_NY
  exact ⟨hwNY, ONY, pairNY, spaceNY, tposNY, tnegNY,
    ub_dense_to_force_cover_l hNY ONY hwNY pairNY spaceNY tposNY tnegNY hD_re_NY hP_re_NY hsat_NY⟩

/-- 定理 2.1（互补树向 `V_κ` 的秩压缩主定理 `ub_tree_compress_l`）：
    纯 `ZFC` + `κ` 强不可达 + 单一秩前提 `sizeP : M.mem P Vκ`（零 `Measurable_d`、零 `Acc`、零 `ZF.lr_finite_l`），
    将任意高秩互补树压入 `V_κ`，同时输出地面 `Ub_poset_trees_d` 与 `(V_κ, ∈)` 内部的 `Ub_tree_pair_d`！ -/
theoremₛ ub_tree_compress_l (hZFC : M.Models ZFC)
    {ω κ Vκ P R z B A Γ Y F U_pos U_neg : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (regκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ)
    (strκ : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ)
    (rκ : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ Vκ)
    (sizeP : M.mem P Vκ)
    (trees : Ub_poset_trees_d (ZFC.models_zf_l hZFC) P R z ω B A Γ Y F U_pos U_neg) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ Γ̃ Ỹ F̃ Ũ_pos Ũ_neg,
      M.mem Γ̃ Vκ ∧ M.mem Ỹ Vκ ∧ M.mem F̃ Vκ ∧ M.mem Ũ_pos Vκ ∧ M.mem Ũ_neg Vκ ∧
      Ub_poset_trees_d hZF P R z ω B A Γ̃ Ỹ F̃ Ũ_pos Ũ_neg ∧
      ∀ {c_κ S_κ R₀ z₀ : M.Domain} (srcκ : Smem_d I c_κ Vκ S_κ)
        (hNκ : (smdl_structure_l I (R := S_κ) srcκ.1.2.1).Models ZF)
        (hR₀ : M.mem R₀ Vκ) (hz₀ : M.mem z₀ Vκ),
        Cond_order_d M P R₀ z₀ →
        (∀ p, M.mem p P → (p ≠ z ↔ p ≠ z₀)) →
        (∀ p q, M.mem p P → M.mem q P → (Entry_d M p q R ↔ Entry_d M p q R₀)) →
        Ub_tree_pair_d hNκ ⟨P, sizeP⟩ ⟨R₀, hR₀⟩ ⟨z₀, hz₀⟩
          ⟨ω, ZF.v_ordinal_mem_l I hZF rκ wκ⟩
          ⟨Γ̃, ‹M.mem Γ̃ Vκ›⟩ ⟨Ỹ, ‹M.mem Ỹ Vκ›⟩ ⟨F̃, ‹M.mem F̃ Vκ›⟩
          ⟨Ũ_pos, ‹M.mem Ũ_pos Vκ›⟩ ⟨Ũ_neg, ‹M.mem Ũ_neg Vκ›⟩ := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have limκ := regκ.isLimitOrdinal
  have trκ := v_transitive_l I rκ
  -- 0. 将偏序规范截断为属于 V_κ 的纯关系图 R₀ ⊆ P × P 与规范零元 z₀ ∈ V_κ
  obtainₛ R₀, _, hR₀_ord := ⟪p, q ∈ P | Entry_d(p, q, R)⟫ using I
  obtain ⟨P_sq, hP_sq⟩ := KP.kprod_exists_l hKP P P
  have hR₀_Vκ : M.mem R₀ Vκ := v_subset_mem_l I rκ
    (ZF.v_product_mem_l I hZF rκ limκ sizeP sizeP hP_sq) fun w hw' => by
      obtain ⟨p, q, hpq⟩ := ‹M.IsSetRelation I R₀› w hw'
      have ⟨hpP, hqP, _⟩ := (hR₀_ord p q).mp ⟨w, hpq, hw'⟩
      exact (hP_sq w).mpr ⟨p, hpP, q, hqP, hpq⟩
  let z₀ : M.Domain := if M.mem z P then z else P
  have hz₀_Vκ : M.mem z₀ Vκ := by
    dsimp only [z₀]; split_ifs with hzP
    · exact trκ P sizeP z hzP
    · exact sizeP
  have same_nz (p : M.Domain) (hp : M.mem p P) : p ≠ z ↔ p ≠ z₀ := by
    dsimp only [z₀]; split_ifs with hzP
    · exact Iff.rfl
    · exact ⟨fun _ eq => KP.mem_irrefl_d hKP P (eq ▸ hp), fun _ eq => hzP (eq ▸ hp)⟩
  have same_ord (p q : M.Domain) (hp : M.mem p P) (hq : M.mem q P) :
      Entry_d M p q R ↔ Entry_d M p q R₀ :=
    ⟨fun h => (hR₀_ord p q).mpr ⟨hp, hq, h⟩, fun h => ((hR₀_ord p q).mp h).2.2⟩
  have O₀ : Cond_order_d M P R₀ z₀ :=
    ⟨fun p hp => (same_ord p p hp hp).mp (trees.order.refl p hp),
     fun p q r hp hq hr pq qr => (same_ord p r hp hr).mp
       (trees.order.trans p q r hp hq hr ((same_ord p q hp hq).mpr pq) ((same_ord q r hq hr).mpr qr)),
     fun p hp pz₀ => by
       dsimp only [z₀] at pz₀; split_ifs at pz₀ with hzP
       · exact trees.order.zero p hp ((same_ord p z hp hzP).mpr pz₀)
       · exact (KP.mem_irrefl_d hKP P ((hR₀_ord p P).mp pz₀).2.1).elim⟩
  have fcov₀ : Ub_force_cover_d P R₀ z₀ ω Y F U_pos U_neg :=
    (ub_force_cover_order_congr_l hZF trees.pair trees.order O₀ same_nz same_ord).mp trees.force_cover
  -- 1. 锁定不动核 T₀ ∈ V_κ 与内部无穷基数 λ ∈ κ
  have hω_Vκ := ZF.v_ordinal_mem_l I hZF rκ wκ
  have hB_Vκ := ZF.v_function_space_mem_l I hZF rκ limκ hω_Vκ (fun _ h => h) trees.baire.2
  have hA_Vκ := v_subset_mem_l I rκ hB_Vκ trees.sub
  obtain ⟨D_ω, hD_ω⟩ := KP.kprod_exists_l hKP ω ω
  have hDω_Vκ := ZF.v_product_mem_l I hZF rκ limκ hω_Vκ hω_Vκ hD_ω
  obtain ⟨D_re, hD_re0⟩ := KP.kprod_exists_l hKP D_ω P
  have hDre_Vκ := ZF.v_product_mem_l I hZF rκ limκ hDω_Vκ sizeP hD_re0
  obtain ⟨P_re, hP_re⟩ := v_power_exists_l I hKP rκ hDre_Vκ
  have hPre_Vκ := v_power_mem_l I rκ limκ hDre_Vκ hP_re
  have hHκ : H_d I κ Vκ := ZFC.inaccessible_hereditary_l I hZFC hw wκ regκ strκ rκ
  let v_fix : Fin 7 → M.Domain := ![ω, A, B, P, R₀, z₀, P_re]
  obtain ⟨F_fix, fin_fix, mem_fix⟩ := ZF.finite_params_l I hZF hw v_fix
  have hFfix_sub : M.MemberSubset F_fix Vκ := fun x hx => by
    obtain ⟨i, rfl⟩ := (mem_fix x).mp hx
    fin_cases i
    · exact hω_Vκ
    · exact hA_Vκ
    · exact hB_Vκ
    · exact sizeP
    · exact hR₀_Vκ
    · exact hz₀_Vκ
    · exact hPre_Vκ
  have hFfix_Vκ : M.mem F_fix Vκ :=
    ZFC.h_small_closed_l I hZFC hw regκ wκ hHκ hFfix_sub wκ (ZF.finite_countable_l I hZF hw fin_fix)
  obtain ⟨T₀, μ, tc₀, hμ_κ, size_T₀μ⟩ := (hHκ F_fix).mp hFfix_Vκ
  obtain ⟨λ, hλ_κ, hλ, le_μλ, le_ωλ⟩ := ZF.common_cardinal_l I hZF regκ.isCardinal.1 wκ hμ_κ wκ
  have size_T₀λ : M.CardinalLessOrEqual I T₀ λ :=
    ZF.exists_compositionInjection hZF I size_T₀μ.choose_spec le_μλ.choose_spec
  -- 2. 装配 20 参纯 `IsDelta0` 证书 `Ub_dense0_d`
  obtain ⟨D_ωY, hD_ωY⟩ := KP.kprod_exists_l hKP ω Y
  obtain ⟨D_ωYP, hD_ωYP0⟩ := KP.kprod_exists_l hKP D_ωY P
  obtainₛ P_Y, hP_Y := ⟪𝒫(D_ωYP)⟫
  obtainₛ Q_Y, hQ_Y := ⟪𝒫(D_ωY)⟫
  obtain ⟨W_rk, ρ_rk, rk, cert_rk⟩ :=
    ub_disjoint_rk0_exists_l hZFC hw trees.pair trees.space trees.tree_pos trees.tree_neg trees.disjoint_l
  have hD_re_char w : M.mem w D_re ↔ ∃ u, ∃ r, M.mem r P ∧ ∃ n, M.mem n ω ∧ ∃ m, M.mem m ω ∧
      KPair_d M u n m ∧ KPair_d M w u r :=
    (hD_re0 w).trans ⟨fun ⟨u, hu, r, hr, hw'⟩ =>
      let ⟨n, hn, m, hm, hunm⟩ := (hD_ω u).mp hu; ⟨u, r, hr, n, hn, m, hm, hunm, hw'⟩,
     fun ⟨u, r, hr, n, hn, m, hm, hunm, hw'⟩ => ⟨u, (hD_ω u).mpr ⟨n, hn, m, hm, hunm⟩, r, hr, hw'⟩⟩
  have hD_ωYP_char w : M.mem w D_ωYP ↔ ∃ u, ∃ r, M.mem r P ∧ ∃ n, M.mem n ω ∧ ∃ y, M.mem y Y ∧
      KPair_d M u n y ∧ KPair_d M w u r :=
    (hD_ωYP0 w).trans ⟨fun ⟨u, hu, r, hr, hw'⟩ =>
      let ⟨n, hn, y, hy, huny⟩ := (hD_ωY u).mp hu; ⟨u, r, hr, n, hn, y, hy, huny, hw'⟩,
     fun ⟨u, r, hr, n, hn, y, hy, huny, hw'⟩ => ⟨u, (hD_ωY u).mpr ⟨n, hn, y, hy, huny⟩, r, hr, hw'⟩⟩
  have dense_orig : Ub_dense0_d ω A B P R₀ z₀ P_re Γ Y U_pos P_Y Q_Y Γ Y U_neg P_Y Q_Y W_rk ρ_rk rk := by
    refine ⟨(prod0_iff_l hKP).mpr trees.pair, (tree0_iff_l hZF hw trees.space).mpr trees.tree_pos,
      (prod0_iff_l hKP).mpr trees.pair, (tree0_iff_l hZF hw trees.space).mpr trees.tree_neg,
      cert_rk, fun x hxB => ⟨fun hxA => ?_, fun hnxA => ?_⟩,
      (ub_force_cover_iff_dense0_l hZF O₀ hw trees.pair trees.space trees.tree_pos trees.tree_neg
        hD_re_char hP_re hD_ωYP_char hP_Y).mp fcov₀⟩
    · obtain ⟨q, fq, br, lft⟩ := (trees.proj_pos x).mpr hxA
      have hqQ : M.mem q Q_Y := (hQ_Y q).mpr fun p hp => by
        obtain ⟨i, y, hpiy⟩ := fq.1.1 p hp
        exact (hD_ωY p).mpr ⟨i, fq.input_mem_of_pairMember ⟨p, hpiy, hp⟩,
          y, fq.output_mem_of_pairMember ⟨p, hpiy, hp⟩, hpiy⟩
      exact ⟨q, hqQ, (branch0_iff_l hZF hw trees.pair trees.space ((trees.baire.2 x).mp hxB)).mpr ⟨fq, br, lft⟩⟩
    · obtain ⟨q, fq, br, lft⟩ := (trees.proj_neg x).mpr ⟨hxB, hnxA⟩
      have hqQ : M.mem q Q_Y := (hQ_Y q).mpr fun p hp => by
        obtain ⟨i, y, hpiy⟩ := fq.1.1 p hp
        exact (hD_ωY p).mpr ⟨i, fq.input_mem_of_pairMember ⟨p, hpiy, hp⟩,
          y, fq.output_mem_of_pairMember ⟨p, hpiy, hp⟩, hpiy⟩
      exact ⟨q, hqQ, (branch0_iff_l hZF hw trees.pair trees.space ((trees.baire.2 x).mp hxB)).mpr ⟨fq, br, lft⟩⟩
  -- 3. 在传递容器 U = TC(A_seed) 上作 λ-小初等壳与 Mostowski 坍缩压入 V_κ
  let v_var : Fin 9 → M.Domain := ![Γ, Y, U_pos, U_neg, P_Y, Q_Y, W_rk, ρ_rk, rk]
  obtain ⟨B₀, fin_B₀, mem_B₀⟩ := ZF.finite_params_l I hZF hw v_var
  have size_B₀λ : M.CardinalLessOrEqual I B₀ λ :=
    ZF.exists_compositionInjection hZF I (ZF.finite_countable_l I hZF hw fin_B₀).choose_spec le_ωλ.choose_spec
  obtainₛ A_seed, hA_seed := ⟪T₀ ∪ B₀⟫
  have size_Aλ : M.CardinalLessOrEqual I A_seed λ :=
    ZF.infinite_union_two_l I hZF hw hλ size_T₀λ size_B₀λ hA_seed
  obtain ⟨U_tc, tcU⟩ := ZF.tc_exists_l I hZF A_seed
  have hA_subU : M.MemberSubset A_seed U_tc := tcU.1 A_seed tcU.2.1
  obtain ⟨c_U, R_U, mdl_U, rel_U⟩ := smdl_membership_l I hZF ⟨A_seed, tcU.2.1⟩
  let src_U : Smem_d I c_U U_tc R_U := ⟨mdl_U, rel_U⟩
  obtain ⟨X_h, _, _, Mbar, F_col, π, c_bar, R_bar, _, hA_Xh, _, _,
    tr_bar, iso_col, size_bar, hp_inv, src_bar, map_π⟩ :=
    selem_hull_card_collapse_l hZFC hw hλ tcU.1 src_U hA_subU size_Aλ
  have hMbar_Vκ : M.mem Mbar Vκ :=
    (hHκ Mbar).mpr (ZF.hmem_of_subset_l I hZF limκ tr_bar (fun _ h => h) hλ_κ size_bar)
  have pre_A {x : M.Domain} (hx : M.mem x A_seed) : ∃ y, M.mem y Mbar ∧ Rd_entry_d y x π := by
    obtain ⟨y, hy, hxy⟩ := iso_col.function.2.1 x (hA_Xh x hx)
    exact ⟨y, hy, (hp_inv x y).mpr hxy⟩
  have ⟨_, fix_T₀⟩ := mem_embedding_fixed_l hZF tr_bar map_π.1
    (fun _ _ _ _ hx hy => map_π.member_l I hZF hw src_bar src_U hx hy) tc₀.1
    (fun x hx => (pre_A ((hA_seed x).mpr (Or.inl hx))).imp fun _ h => h.2)
  have fix_v (i : Fin 7) : Rd_entry_d (v_fix i) (v_fix i) π :=
    fix_T₀ (v_fix i) (tc₀.1 F_fix tc₀.2.1 (v_fix i) ((mem_fix (v_fix i)).mpr ⟨i, rfl⟩))
  obtain ⟨w_var, hw_var⟩ := Classical.axiomOfChoice fun j : Fin 9 =>
    pre_A ((hA_seed (v_var j)).mpr (Or.inr ((mem_B₀ (v_var j)).mpr ⟨j, rfl⟩)))
  let Γ̃ := w_var 0; let Ỹ := w_var 1; let Ũ_pos := w_var 2; let Ũ_neg := w_var 3
  let P̄_Y := w_var 4; let Q̄_Y := w_var 5; let W̄ := w_var 6; let ρ̄ := w_var 7; let r̄k := w_var 8
  have in_Vκ (j : Fin 9) : M.mem (w_var j) Vκ := trκ Mbar hMbar_Vκ (w_var j) (hw_var j).1
  let ρ_bar : Env M 20 := ⟨[ω, A, B, P, R₀, z₀, P_re,
    Γ̃, Ỹ, Ũ_pos, P̄_Y, Q̄_Y, Γ̃, Ỹ, Ũ_neg, P̄_Y, Q̄_Y, W̄, ρ̄, r̄k].get, fun _ => ω⟩
  let η_orig : Env M 20 := ⟨[ω, A, B, P, R₀, z₀, P_re,
    Γ, Y, U_pos, P_Y, Q_Y, Γ, Y, U_neg, P_Y, Q_Y, W_rk, ρ_rk, rk].get, fun _ => ω⟩
  have hmap_env (i : Fin 20) : Rd_entry_d (ρ_bar.bound i) (η_orig.bound i) π := by
    fin_cases i
    · exact fix_v 0
    · exact fix_v 1
    · exact fix_v 2
    · exact fix_v 3
    · exact fix_v 4
    · exact fix_v 5
    · exact fix_v 6
    · exact (hw_var 0).2
    · exact (hw_var 1).2
    · exact (hw_var 2).2
    · exact (hw_var 4).2
    · exact (hw_var 5).2
    · exact (hw_var 0).2
    · exact (hw_var 1).2
    · exact (hw_var 3).2
    · exact (hw_var 4).2
    · exact (hw_var 5).2
    · exact (hw_var 6).2
    · exact (hw_var 7).2
    · exact (hw_var 8).2
  let ub20_m : Formula 1 20 :=
    ub_dense0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
      (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17) (.bound 18) (.bound 19)
  have h20_cl : ub20_m.FreeClosed := by closedₛ [ub20_m]
  have dense_bar : Ub_dense0_d ω A B P R₀ z₀ P_re Γ̃ Ỹ Ũ_pos P̄_Y Q̄_Y Γ̃ Ỹ Ũ_neg P̄_Y Q̄_Y W̄ ρ̄ r̄k :=
    (ub_dense0_sat_l hZF.1 ρ_bar (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
      (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17) (.bound 18) (.bound 19)).mp
      ((smap_delta_l I hZF hw tr_bar tcU.1 src_bar src_U map_π ub20_m h20_cl (ub_dense0_delta_l ..)
        ρ_bar η_orig hmap_env).mpr
        ((ub_dense0_sat_l hZF.1 η_orig (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
          (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
          (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17) (.bound 18) (.bound 19)).mpr
          dense_orig))
  -- 4. 读回 M 与 (V_κ, ∈) 双输出证书
  obtain ⟨hprod_Ỹ, ht0_pos, _, ht0_neg, hrk_bar, hbr_bar, hdense_bar⟩ := dense_bar
  have pair_Ỹ : M.IsCartesianProduct I Ỹ ω Γ̃ := (prod0_iff_l hKP).mp hprod_Ỹ
  obtain ⟨F̃, space_F̃⟩ := ZF.fseq_space_exists_l I hZF hw Ỹ
  have hF̃_Vκ : M.mem F̃ Vκ := ZF.v_fseq_mem_l I hZF rκ limκ hw hω_Vκ (in_Vκ 1) space_F̃
  have tpos_Ũ : Tree_d F̃ Ũ_pos := (tree0_iff_l hZF hw space_F̃).mp ht0_pos
  have tneg_Ũ : Tree_d F̃ Ũ_neg := (tree0_iff_l hZF hw space_F̃).mp ht0_neg
  have disj_Ũ : ∀ x, Tp_projection_d I ω ω Ỹ F̃ Ũ_pos x → ¬ Tp_projection_d I ω ω Ỹ F̃ Ũ_neg x :=
    fun _ hp hn => ub_disjoint_rk0_sound_l hZF hw pair_Ỹ space_F̃ pair_Ỹ space_F̃ hrk_bar hp hn
  have proj_pos_Ũ (x : M.Domain) : Tp_projection_d I ω ω Ỹ F̃ Ũ_pos x ↔ M.mem x A := by
    refine ⟨fun hp => ?_, fun hxA => ?_⟩
    · obtain ⟨_, _, _, pr⟩ := hp
      have hxB := (trees.baire.2 x).mpr pr.1
      by_contra hnxA
      obtain ⟨q, _, hbrq⟩ := (hbr_bar x hxB).2 hnxA
      obtain ⟨fq, br, lft⟩ := (branch0_iff_l hZF hw pair_Ỹ space_F̃ pr.1).mp hbrq
      exact disj_Ũ x hp ⟨q, fq, br, lft⟩
    · have hxB := trees.sub x hxA
      obtain ⟨q, _, hbrq⟩ := (hbr_bar x hxB).1 hxA
      obtain ⟨fq, br, lft⟩ := (branch0_iff_l hZF hw pair_Ỹ space_F̃ ((trees.baire.2 x).mp hxB)).mp hbrq
      exact ⟨q, fq, br, lft⟩
  have proj_neg_Ũ (x : M.Domain) : Tp_projection_d I ω ω Ỹ F̃ Ũ_neg x ↔ M.mem x B ∧ ¬ M.mem x A := by
    refine ⟨fun hn => ?_, fun ⟨hxB, hnxA⟩ => ?_⟩
    · obtain ⟨_, _, _, pr⟩ := hn
      exact ⟨(trees.baire.2 x).mpr pr.1, fun hxA => disj_Ũ x ((proj_pos_Ũ x).mpr hxA) hn⟩
    · obtain ⟨q, _, hbrq⟩ := (hbr_bar x hxB).2 hnxA
      obtain ⟨fq, br, lft⟩ := (branch0_iff_l hZF hw pair_Ỹ space_F̃ ((trees.baire.2 x).mp hxB)).mp hbrq
      exact ⟨q, fq, br, lft⟩
  have fcov_Ũ₀ : Ub_force_cover_d P R₀ z₀ ω Ỹ F̃ Ũ_pos Ũ_neg :=
    ub_dense_to_force_cover_l hZF O₀ hw pair_Ỹ space_F̃ tpos_Ũ tneg_Ũ hD_re_char hP_re hdense_bar
  have fcov_Ũ : Ub_force_cover_d P R z ω Ỹ F̃ Ũ_pos Ũ_neg :=
    (ub_force_cover_order_congr_l hZF pair_Ỹ trees.order O₀ same_nz same_ord).mpr fcov_Ũ₀
  refine ⟨Γ̃, Ỹ, F̃, Ũ_pos, Ũ_neg, in_Vκ 0, in_Vκ 1, hF̃_Vκ, in_Vκ 2, in_Vκ 3,
    ⟨⟨hw, trees.order, pair_Ỹ, space_F̃, tpos_Ũ, tneg_Ũ, fcov_Ũ⟩,
      trees.baire, trees.sub, proj_pos_Ũ, proj_neg_Ũ⟩, ?_⟩
  intro c_κ S_κ R' z' srcκ hNκ hR' hz' O' snz' sord'
  have fcov' : Ub_force_cover_d P R' z' ω Ỹ F̃ Ũ_pos Ũ_neg :=
    (ub_force_cover_order_congr_l hZF pair_Ỹ trees.order O' snz' sord').mp fcov_Ũ
  have tp' : Ub_tree_pair_d hZF P R' z' ω Γ̃ Ỹ F̃ Ũ_pos Ũ_neg :=
    ⟨hw, O', pair_Ỹ, space_F̃, tpos_Ũ, tneg_Ũ, fcov'⟩
  exact tp'.pull_limit_smem_l hZF rκ limκ srcκ hNκ

end YesMetaZFC.SetTheory.LargeCardinal
```

### 4.2 Layer 6 [`Absorption/QueryHull.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean) — 非标准 $\omega$ 防伪对齐引理 `smap_tp_projection_l` & `ap_background_image_l`（零 `sorry`！）

*(见上文 `smap_tp_projection_l` 与 `ap_background_image_l`，直接消费 `Ub_force_cover_d.cover_extension_l`；并在 `Realization.lean` 的 `Ab_limit_d.lar_row_upload_l` 与 `QueryHull.lean` 的 `ab_lar_prefix_correct_l` 中：1) 以 3 行恒等函数 `id_ω ∈ B` 替代不存在的 `baire_nonempty_l`；2) 以显式 `α_nm` + `eα : e_leg α_nm = α_lim` 对接 `Fp_lar_truth_d.transfer_l`，消除依赖类型 `heq`！)*

### 4.3 Layer 7/8 [`Determinacy/QueryTreeTruth.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/QueryTreeTruth.lean) & [`Determinacy/TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean) — 多态 `qs_tree_truth_l`、80 槽 0 平移“一核三用”主引擎 `qs_signed_trees_l`、小偏序吸收 `ub_small_poset_absorb_l` 与全宇宙战略持久性 `ub_trees_strategy_persist_l`（全部零 `sorry`！）

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 原秩层 X = V_θ 上的泛 Baire 谓词互补树与有序对对称名 σ = Nkpair(P, ȧ*, r) 源证书包。 -/
structure Ap_lar_source_d (hZF : M.Models ZF) {c X R : M.Domain}
    (source : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c X R)
    (native : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1).Models ZF)
    (ω A₀ P V σ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1).Domain)
    (B_sp A_set : M.Domain)
    (ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1).Domain) : Prop where
  baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω.val B_sp
  in_rank : M.mem A_set X
  trees : Ub_poset_trees_d hZF P.val V.val P.val ω.val B_sp A_set Γ̃.val Ỹ.val F̃.val Ũ_pos.val Ũ_neg.val
  local_pair : Ub_tree_pair_d native P V P ω Γ̃ Ỹ F̃ Ũ_pos Ũ_neg
  rp_name : Rp_name_d native ω A₀ P r_nm
  ap_name : Ap_name_d ω P V r_nm Ỹ F̃ Ũ_pos ȧ_star
  pair : Nkpair_d (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1) P ȧ_star r_nm σ

theoremₛ Ap_lar_source_d.rp_pair_l {hZF : M.Models ZF} {c X R : M.Domain}
    {source : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c X R}
    {native : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1).Models ZF}
    {ω A₀ P V σ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1).Domain}
    {B_sp A_set : M.Domain}
    {ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) source.1.2.1).Domain}
    (ap_src : Ap_lar_source_d hZF source native ω A₀ P V σ B_sp A_set ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg) :
    Rp_lar_pair_d native ω A₀ P σ :=
  ⟨ȧ_star, r_nm, ap_src.ap_name.1, ap_src.rp_name, ap_src.pair⟩

/-- `QueryTreeTruth.lean` 核心定理：对任意闭见证公式 ψ : Formula 1 4 与一般实数参数 Fn0_d ω ω a₀ 通用！ -/
theoremₛ qs_tree_truth_l (hZFC : M.Models ZFC) {ψ : Formula 1 4} (hc : ψ.FreeClosed)
    {c X R θ B_sp A_set u S L T E K Wₛ D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag
      C Z W Y a b c' d' l r F A de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Aq x}
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X R)
    (trans : M.TransitiveSet X)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ X)
    (ω A₀ P V σ a₀ ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val)
    (certificate : Zc_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω.val c X R)
    (sequence : Wd_sequence_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)))) ω A₀)
    (product : Fp_product_d
      (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)) ω A₀ P V)
    (ap_src : Ap_lar_source_d (ZFC.models_zf_l hZFC) source
      (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw))
      ω A₀ P V σ B_sp A_set ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg)
    (fa : Fn0_d ω.val ω.val a₀.val)
    (sh : Sh_tree_d (ZFC.models_zf_l hZFC) ω.val c X R u S L T E K Wₛ D J Ys ds hs Fs As)
    (gn : Gn_tree_d (ZFC.models_zf_l hZFC) ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d (ZFC.models_zf_l hZFC) ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z W Y a b c' d' l r F A)
    (link : Nr_link_d (ZFC.models_zf_l hZFC) joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d (ZFC.models_zf_l hZFC) (dq_lar_pair_m ψ) link.tree σ.val a₀.val Aq)
    (params : Jt_params_d ω.val X P.val V.val C)
    (AC : ∃ i, Rd_entry_d i A₀.val C) (σC : ∃ i, Rd_entry_d i σ.val C) (aC : ∃ i, Rd_entry_d i a₀.val C)
    (extraC : ∀ j : Fin 7, ∃ i, Rd_entry_d i ([ȧ_star.val, r_nm.val, Γ̃.val, Ỹ.val, F̃.val, Ũ_pos.val, Ũ_neg.val].get j) C)
    (projected : Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω.val ω.val Yn Fn Aq x) :
    Relative.Lq_lar_d (ZFC.models_zf_l hZFC) ψ ω.val A_set a₀.val x := by
  let hZF := ZFC.models_zf_l hZFC; let I := kp_pair_l (ZF.modelsKP hZF)
  haveₛ⟨q', fq', branch', projection⟩ := projected
  have native := ZFC.models_zf_l (certificate.native_l I hZF hw)
  haveₛ⟨x', h', t', z', q, u', v', w', N, cN, RN, H, B, π, j, cB, RB, P', V', G, fx, cols, _, _, _, _, _,
      collapse, constants, hwB, σ', a', τ', b', p', imageσ, imagea, hb, hp, force, named⟩ :=
    tree.sound_l hZF (dq_lar_pair_closed_l hc) source trans ω P V σ a₀ hw certificate
      (product.order_l native) sh gn joint link params σC aC fq' branch'
  let U := smdl_structure_l I (R := RB) collapse.model.1.2.1
  have pull {y : M.Domain} (hy : ∃ i, Rd_entry_d i y C) : ∃ y' : U.Domain, Rd_entry_d y y'.val π := by
    obtain ⟨i, iy⟩ := hy
    obtain ⟨y', image, _⟩ := constants i y iy
    exact ⟨⟨y', (collapse.collapse.function.bound_l image).2⟩, image⟩
  obtain ⟨A', imageA⟩ := pull AC
  obtain ⟨ȧ', imageȧ⟩ := pull (extraC 0)
  obtain ⟨r', imager⟩ := pull (extraC 1)
  obtain ⟨Γ', imageΓ⟩ := pull (extraC 2)
  obtain ⟨Y', imageY⟩ := pull (extraC 3)
  obtain ⟨F', imageF⟩ := pull (extraC 4)
  obtain ⟨Up', imageUp⟩ := pull (extraC 5)
  obtain ⟨Un', imageUn⟩ := pull (extraC 6)
  have col : Fseq_recode_d I dx q' x := by
    refine ⟨projection.1.1.1, fun i v => ?_⟩
    constructor
    · intro iv
      haveₛ⟨z, t, iz, code⟩ := (projection.2 i v).mp iv
      exact ⟨z, iz, (link.tree.letters.read z v t (by chaseₛ) code).1⟩
    · rintro ⟨z, iz, zv⟩
      chaseₛ as hz : M.mem z Yn
      haveₛ⟨a, _, t, _, code⟩ := (link.tree.letters.product z).mp hz
      have za := (link.tree.letters.read z a t hz code).1
      have eq := link.tree.letters.query.1.2 z v a zv za
      subst a
      balance [projection.2]
  have eq := cols.query.unique_l I hZF.1 col
  subst x'
  exact gh_lar_query_upload_l hZFC hc source trans rank
    ω A₀ P V σ a₀ ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg hw certificate
    sequence product ap_src.in_rank ap_src.trees ap_src.local_pair ap_src.rp_name ap_src.ap_name ap_src.pair
    fa fx collapse hwB A' σ' a' ȧ' r' Γ' Y' F' Up' Un' τ' b' p'
    imageA imageσ imagea imageȧ imager imageΓ imageY imageF imageUp imageUn hb hp force named

/-- “一核三用”参数化双树主引擎（80 槽 0 平移，内部 q₀ := a₀, sq := sa 零虚空外部参数，一步输出 Ub_poset_trees_d！）：
同时驱动主定理 AD（qs_no_minimum_l）、第 2 级超投射 <δ₀-uB 与第 3 级零驻集塔 Δ²₁(A) <δ₀-uB！ -/
theoremₛ qs_signed_trees_l (hZFC : M.Models ZFC) {θ : Bool → Formula 1 4} (hc : ∀ s, (θ s).FreeClosed)
    {c X R θ_rk B_sp A_set : M.Domain}
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X R)
    (trans : M.TransitiveSet X)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ_rk X)
    (ω : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val)
    (certificate : Zc_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω.val c X R)
    {A₀ P V W₀ σ a₀ o κ sa ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1).Domain}
    (fa : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)))) A₀ ω W₀)
    (product : Fp_product_d
      (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)) ω A₀ P V)
    (ap_src : Ap_lar_source_d (ZFC.models_zf_l hZFC) source
      (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw))
      ω A₀ P V σ B_sp A_set ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg)
    (fn_a : Fn0_d ω ω a₀)
    (empty : ∀ x, ¬ (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1).mem x o)
    (alphabet : Entry_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1) o κ A₀)
    (hκ : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω.val κ.val)
    (ca : Check_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1) o a₀ sa)
    (covered : Forces_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1) P V P (dm_lar_pair_cov_m θ)
      (⟨fun i => [σ, sa].get i, fun _ => σ⟩ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R) source.1.2.1) 2) o)
    (sequence : Wd_sequence_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)))) ω A₀)
    (disjoint_lq : ∀ x, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) x ω.val ω.val →
      Relative.Lq_lar_d (ZFC.models_zf_l hZFC) (θ true) ω.val A_set a₀.val x →
      ¬ Relative.Lq_lar_d (ZFC.models_zf_l hZFC) (θ false) ω.val A_set a₀.val x)
    {α Vα : M.Domain}
    (hα : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) α)
    (rankα : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) α Vα)
    (inside : M.mem ω.val Vα) (bound : M.MemberSubset α κ.val) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ Q U D_pos Hn Yn Fn T_pos T_neg,
      Fseq_space_d I ω.val α Q ∧
      (∀ r s, Entry_d M r s U ↔ M.mem r Q ∧ M.mem s Q ∧ M.MemberSubset s r) ∧
      Ub_poset_trees_d hZF Q U Q ω.val B_sp D_pos Hn Yn Fn T_pos T_neg ∧
      (∀ x, M.mem x D_pos ↔ M.mem x B_sp ∧ Relative.Lq_lar_d hZF (θ true) ω.val A_set a₀.val x) ∧
      (∀ x, M.IsSetFunctionFromTo I x ω.val ω.val →
        (Tp_projection_d I ω.val ω.val Yn Fn T_pos x ↔ Relative.Lq_lar_d hZF (θ true) ω.val A_set a₀.val x) ∧
        (Tp_projection_d I ω.val ω.val Yn Fn T_neg x ↔ Relative.Lq_lar_d hZF (θ false) ω.val A_set a₀.val x)) ∧
      ∃ b H J B W σ_win, Td_winner_d hZF b ω.val ω.val Yn Fn T_pos Yn Fn T_neg H J B W σ_win := by
  let hZF := ZFC.models_zf_l hZFC; let I := kp_pair_l (ZF.modelsKP hZF)
  have name := ap_src.rp_pair_l
  haveₛ⟨e, he, _⟩ := hw.1.1
  haveₛ⟨u, S, L, T, E, K, Wₛ, D, J, Ys, ds, hs, Fs, As, sh, _⟩ := sh_tree_exists_l hZFC hw source.1
    (B := e) (fun x hx => (he x hx).elim)
    (ZF.finite_countable_l I hZF hw (ZF.finite_empty_l I hZF hw he))
  haveₛ⟨Zg, Yg, dg, hg, lg, rg, Fg, Ag, gn⟩ := gn_tree_exists_l hZF hw X P.val V.val
  obtainₛ base₀, fb₀, _ := ⟪ω.val ↦ ω.val⟫ using I via ω.property
  let extra : Fin 7 → M.Domain :=
    [ȧ_star.val, r_nm.val, Γ̃.val, Ỹ.val, F̃.val, Ũ_pos.val, Ũ_neg.val].get
  have extra_mem : ∀ j, M.mem (extra j) X :=
    Fin.cases ȧ_star.property (Fin.cases r_nm.property (Fin.cases Γ̃.property (Fin.cases Ỹ.property
      (Fin.cases F̃.property (Fin.cases Ũ_pos.property (Fin.cases Ũ_neg.property (fun j => Fin.elim0 j)))))))
  haveₛ⟨base, reg_base, pts_base, _⟩ := jt_params_finite_l hZF hw P.property V.property
    (fn0_of_function_l (ZF.modelsKP hZF) fb₀) extra extra_mem
  haveₛ⟨C, params, AC, σC, aC, coverB, Z, W, Y, a, b, c', d', l, r, F, A, joint,
      de, df, Zn, Wn, Hn, an, bn, cn, dn, ln, rn, Yn, dx, dh, Fn, An, link, positive, negative, pos, neg⟩ :=
    qs_context_l hZF (fun s => dq_lar_pair_closed_l (hc s)) hw sh gn
      P.property V.property A₀.property σ.property a₀.property reg_base.function
  have extraC (j : Fin 7) : ∃ i, Rd_entry_d i (extra j) C :=
    (pts_base j).elim fun k hk => coverB k (extra j) hk
  haveₛ⟨Q, U, collapse, order, O⟩ := td_collapse_order_l hZFC (δ := α) hw
  haveₛ⟨p₀, emptyP, hpω⟩ := hw.1.1
  have hp₀ : M.mem p₀ Q := (collapse p₀).mpr ⟨p₀, hpω, ds_empty_fun_l I emptyP⟩
  have nz₀ : p₀ ≠ Q := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) Q (eq ▸ hp₀)
  obtain ⟨η, data⟩ := qs_cover_context_l hZFC hc source trans rank ω hw certificate
    (q₀ := a₀) (sq := sa) fa product name fn_a empty alphabet hκ ca ca covered
    sh gn joint link pos neg params collapse bound order hp₀ nz₀
  let ρ : Env M 80 := qs_cover_env_l (fun i => [
    ω.val, c, X, R, θ_rk,
    A₀.val, P.val, V.val, W₀.val, σ.val, a₀.val, o.val, κ.val, a₀.val, sa.val, sa.val,
    α, Q, U, p₀,
    u, S, L, T, E, K, Wₛ, D, J, Ys, ds, hs, Fs, As,
    Zg, Yg, dg, hg, lg, rg, Fg, Ag, C,
    Z, W, Y, a, b, c', d', l, r, F, A,
    de, df, Zn, Wn, Hn, an, bn, cn, dn, ln, rn, Yn, dx, dh, Fn, An, positive, negative].get i) η
  haveₛ⟨cover, truth, winner⟩ :=
    data.determinacy_l hZFC hc ρ sequence ap_src disjoint_lq AC σC aC extraC hα rankα inside
  have fcov : Ub_force_cover_d Q U Q ω.val Yn Fn positive negative := by
    intro p hp nz t ht
    obtain ⟨ξ, checks, fξ⟩ := qs_force_cover_l hZFC hc source trans rank ω hw certificate
      (q₀ := a₀) (sq := sa) fa product name fn_a empty alphabet hκ ca ca covered
      sh gn joint link pos neg params collapse bound order hp nz
    exact (check_forces_bases_l O hZF td_cover0_m td_cover0_closed_l
      ([ω.val, ω.val, Yn, Fn, positive, Yn, Fn, negative].get) ξ ⟨t, fun _ => p⟩
      hp hp checks ht (below_refl_l O hp nz) (below_refl_l O hp nz).2.2).mp fξ
  haveₛ⟨D_pos, sepD⟩ := tp_payoff_l hZF ω.val ω.val Yn Fn positive B_sp
  have charD (x : M.Domain) :
      M.mem x D_pos ↔ M.mem x B_sp ∧ Relative.Lq_lar_d hZF (θ true) ω.val A_set a₀.val x :=
    (sepD x).trans (and_congr_right fun hx => (truth x ((ap_src.baire.2 x).mp hx)).1)
  have ub : Ub_poset_trees_d hZF Q U Q ω.val B_sp D_pos Hn Yn Fn positive negative := {
    omega := hw
    order := O
    pair := link.tree.letters.product
    space := link.tree.sequences
    tree_pos := pos.tree
    tree_neg := neg.tree
    force_cover := fcov
    baire := ap_src.baire
    sub := fun x hx => ((sepD x).mp hx).1
    proj_pos := fun x => ⟨fun hp => let ⟨_, _, _, pr⟩ := hp; (sepD x).mpr ⟨(ap_src.baire.2 x).mpr pr.1, hp⟩,
      fun hx => ((sepD x).mp hx).2⟩
    proj_neg := fun x =>
      ⟨fun hn => let ⟨_, _, _, pr⟩ := hn
        ⟨(ap_src.baire.2 x).mpr pr.1, fun hx =>
          disjoint_lq x pr.1 (((charD x).mp hx).2) (((truth x pr.1).2).mp hn)⟩,
       fun ⟨hxB, hnx⟩ => (cover x ((ap_src.baire.2 x).mp hxB)).elim
        (fun hp => (hnx ((sepD x).mpr ⟨hxB, hp⟩)).elim) id⟩ }
  exact ⟨Q, U, D_pos, Hn, Yn, Fn, positive, negative, collapse, order, ub, charD, truth, winner⟩

/-- 正锥截断恒等包含映射 `F_inc = id_Q : (Q, T_Q, Q) ↪ (C, Q_C, z_C)` 的正则性与局部稠密性（纯 ZF，零选择）。 -/
section AbsorbCtx
variable (hZF : M.Models ZF)

/-- `ub_small_poset_absorb_l` 的 22 槽一阶可数反射上下文。 -/
set_predicate Ub_absorb_ctx_d / ub_absorb_ctx_m (v:assign[22]) bound in M
    using hZF.1, (kp_pair_l (ZF.modelsKP hZF)) satisfies ub_absorb_ctx_read_l :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧
    Formula.satisfies_isUncountableCardinal_iff(v[0], v[1]) ∧
    Formula.satisfies_isCartesianProduct_iff(v[3], v[0], v[2]) ∧
    Fseq_space_d(v[0], v[3], v[4]) ∧ Tree_d(v[4], v[5]) ∧ Tree_d(v[4], v[6]) ∧
    Fseq_space_d(v[0], v[1], v[7]) ∧ co_subset_sat_l(v[7], v[8]) ∧
    ub_force_cover_sat_l(v[7], v[8], v[7], v[0], v[3], v[4], v[5], v[6]) ∧
    Formula.satisfies_isInjectionFromTo_iff(v[13], v[9], v[1]) ∧
    td_checks_sat_l(v[12],
      selectₛ(v, fun i : Fin 8 => ([0, 0, 3, 4, 5, 3, 4, 6] : List (Fin 22)).get i),
      selectₛ(v, fun i : Fin 8 => ⟨i.val + 14, by omega⟩))⟫

end AbsorbCtx

theoremₛ ub_absorb_ctx_closed_l : ub_absorb_ctx_m.FreeClosed := ub_absorb_ctx_m_freeClosed

/-- 公开版空序列引理（替代 `ProductRankAbsorption.lean:47` 的 `private empty_omega_seq_l`）。 -/
theoremₛ ub_empty_omega_seq_l (hZF : M.Models ZF) {ω o : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x o) :
    M.mem o ω ∧ ∀ Y, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) o o Y := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨o₀, empty₀, ho⟩ := hw.1.1
  have eq := hZF.1.eq_of_same_members o₀ o fun x => iff_of_false (empty₀ x) (empty x)
  have seq := Structure.IsSequenceOfLength.empty I empty
  exact ⟨eq ▸ ho, fun _ => ⟨seq.2.1, seq.2.2, fun _ hx => (empty _ hx).elim⟩⟩

/-- 沿单射成员满嵌入反向拉回全函数性 `IsSetFunctionFromTo`（纯 ZF）。 -/
theoremₛ image_function_reflect_l {D : Structure.{u}} {E : Structure.{v}}
    (hD : D.Models ZF) (hE : E.Models ZF)
    (f : D.Domain → E.Domain) (inj : Function.Injective f)
    (full : ∀ a y, E.mem y (f a) ↔ ∃ b, D.mem b a ∧ f b = y)
    {x A B : D.Domain}
    (fx : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hE)) (f x) (f A) (f B)) :
    D.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hD)) x A B := by
  let ID := kp_pair_l (ZF.modelsKP hD)
  let IE := kp_pair_l (ZF.modelsKP hE)
  have pair_iff {u v : D.Domain} : D.PairMember ID u v x ↔ E.PairMember IE (f u) (f v) (f x) :=
    ⟨fun ⟨p, hp, hpx⟩ => ⟨f p, image_kpair_l f full hp, (image_member_l f inj full).mpr hpx⟩,
     fun ⟨p', hp', hp'x⟩ => by
      obtain ⟨p, hpx, rfl⟩ := (full x p').mp hp'x
      obtain ⟨u₀, v₀, hp₀, eu, ev⟩ := image_kpair_pull_l (ZF.modelsKP hD) hE.1 f inj full hp'
      exact ⟨p, inj eu ▸ inj ev ▸ hp₀, hpx⟩⟩
  have hrel : ∀ p, D.mem p x → ∃ u v, KPair_d D p u v := fun p hp => by
    obtain ⟨u', v', huv'⟩ := fx.1.1 (f p) ((image_member_l f inj full).mpr hp)
    obtain ⟨u, v, huv, _, _⟩ := image_kpair_pull_l (ZF.modelsKP hD) hE.1 f inj full huv'
    exact ⟨u, v, huv⟩
  have htot : ∀ u, D.mem u A → ∃ v, D.mem v B ∧ D.PairMember ID u v x := fun u hu => by
    obtain ⟨v', hv', huv'⟩ := fx.2.2 (f u) ((image_member_l f inj full).mpr hu)
    obtain ⟨v, hv, rfl⟩ := (full B v').mp hv'
    exact ⟨v, hv, pair_iff.mpr huv'⟩
  refine ⟨⟨hrel, fun u v₁ v₂ h₁ h₂ => inj (fx.1.2 (f u) (f v₁) (f v₂) (pair_iff.mp h₁) (pair_iff.mp h₂))⟩,
    fun u => ⟨fun hu => (htot u hu).elim fun v hv => ⟨v, hv.2⟩, fun ⟨v, huv⟩ =>
      (image_member_l f inj full).mp ((fx.2.1 (f u)).mpr ⟨f v, pair_iff.mp huv⟩)⟩, htot⟩


theoremₛ ub_small_poset_absorb_l (hZFC : M.Models ZFC)
    {ω B A α C_col Q_col Γ Y F Tp Tn C Q_C z_C : M.Domain}
    (hw : M.IsOmega ω)
    (hB : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (hα : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω α)
    (col_sp : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω α C_col)
    (col_ord : ∀ r s, Entry_d M r s Q_col ↔ M.mem r C_col ∧ M.mem s C_col ∧ M.MemberSubset s r)
    (uB_col : Ub_poset_trees_d (ZFC.models_zf_l hZFC) C_col Q_col C_col ω B A Γ Y F Tp Tn)
    (sizeC : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) C α)
    (OC : Cond_order_d M C Q_C z_C) :
    Ub_poset_trees_d (ZFC.models_zf_l hZFC) C Q_C z_C ω B A Γ Y F Tp Tn := by
  let hZF := ZFC.models_zf_l hZFC
  refine ⟨⟨hw, OC, uB_col.pair, uB_col.space, uB_col.tree_pos, uB_col.tree_neg, ?_⟩,
    hB, uB_col.sub, uB_col.proj_pos, uB_col.proj_neg⟩
  intro q₀ hq₀ hq₀_nz τ hchk
  have names_τ (i : Fin 8) : Name_d M C (τ.bound i) :=
    check_name_l M (check_range_l M hZF) hq₀ (hchk i)
  obtain ⟨f_inj, hf_inj⟩ := sizeC
  let ρ : Env M 22 :=
    ⟨![ω, α, Γ, Y, F, Tp, Tn, C_col, Q_col, C, Q_C, z_C, q₀, f_inj,
       τ.bound 0, τ.bound 1, τ.bound 2, τ.bound 3, τ.bound 4, τ.bound 5, τ.bound 6, τ.bound 7], τ.free⟩
  have raw : Formula.satisfies ρ ub_absorb_ctx_m :=
    (ub_absorb_ctx_sat_l hZF ρ).mpr
      ⟨hw, hα, uB_col.pair, uB_col.space, uB_col.tree_pos, uB_col.tree_neg,
       col_sp, col_ord, uB_col.force_cover, hf_inj, hchk⟩
  exact forces_of_countable_generics_l (Γ := ZFC)
    td_cover0_m td_cover0_closed_l ub_absorb_ctx_m ub_absorb_ctx_closed_l
    (fun i : Fin 8 => .bound (Fin.natAdd 14 i)) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N hN hNZFC ⟨s_enum, onto_s⟩ η ON_C _ hq₀' hq₀_nz' hctx U genU hpU ξ hval_ξ => by
      let J := kp_pair_l (ZF.modelsKP hN)
      haveₛ⟨hw', hα', pair', seq', tp', tn', col_sp', col_ord', cov_col', hinj', hchk'⟩ :=
        (ub_absorb_ctx_sat_l hN η).mp hctx
      let ω' := η.bound 0; let α' := η.bound 1; let Γ' := η.bound 2
      let Y' := η.bound 3; let F' := η.bound 4; let Tp' := η.bound 5; let Tn' := η.bound 6
      let C_col' := η.bound 7; let Q_col' := η.bound 8
      let C' := η.bound 9; let Q_C' := η.bound 10; let z_C' := η.bound 11; let b := η.bound 12
      haveₛ⟨Q, T_Q, F_inc, hQ, hTQ, hF_inc, hbQ, topQ, OQ, reg_inc, func_inc, dense_b, inj_inc⟩ :=
        cone_inclusion_reg_l hN ON_C hq₀' hq₀_nz'
      have sizeQ : N.CardinalLessOrEqual J Q α' :=
        ⟨_, (ZF.exists_compositionInjection hN J inj_inc hinj').choose_spec⟩
      have hb_hit := reg_inc.dense_hit_l hN ON_C genU hpU dense_b
      let H := Pull_generic_d N F_inc U
      have genH : Generic_d N Q T_Q Q H := reg_generic_l OQ ON_C reg_inc genU hb_hit
      have hbH : H b := ⟨b, (hF_inc b b).mpr ⟨hbQ, rfl⟩, hpU⟩
      haveₛ⟨f_iso, _, mem_iso, inj_iso, onto_iso, over_iso⟩ :=
        reg_inc.dense_ground_values_l hN OQ ON_C func_inc genU hpU dense_b
      have full_iso := ub_iso_full_l mem_iso inj_iso onto_iso
      let E_H := extension_l N hN Q T_Q Q H
      have hEH_ZFC : E_H.Models ZFC := preserves_zfc_l OQ hNZFC genH
      have hEH : E_H.Models ZF := ZFC.models_zf_l hEH_ZFC
      haveₛ⟨j_H, chk_H, full_H, inj_H⟩ := check_map_l OQ hN genH hbH
      have L_col : Cond_order_d N C_col' Q_col' C_col' := td_cond_order_l hNZFC col_ord'
      have old_col : Cond_order_d E_H (j_H C_col') (j_H Q_col') (j_H C_col') :=
        image_cond_order_l (ZF.modelsKP hN) hEH.1 j_H inj_H full_H L_col
      haveₛ⟨e_cnt, onto_cnt⟩ := extension_countable_l hN (B := Q) (R := T_Q) (z := Q) (G := H) s_enum onto_s
      haveₛ⟨o', empty_o', ho'_ω⟩ := hw'.1.1
      have ho'_col : N.mem o' C_col' := (col_sp' o').mpr ⟨o', ho'_ω, ds_empty_fun_l J empty_o'⟩
      have pos_o' : E_H.mem (j_H o') (j_H C_col') := (image_member_l j_H inj_H full_H).mpr ho'_col
      haveₛ⟨G_big, gen_big, _⟩ := internal_generic_l old_col e_cnt onto_cnt pos_o'
        (fun eq => KP.mem_irrefl_d (ZF.modelsKP hEH) (j_H C_col') (eq ▸ pos_o'))
      haveₛ⟨F_col, gen_col, iso_col⟩ :=
        fseq_pair_absorption_l hNZFC OQ L_col hw' hα' sizeQ col_sp' col_ord' topQ
          genH hbH j_H chk_H (fun _ _ _ _ => Iff.rfl) old_col gen_big
      let D_col := extension_l N hN C_col' Q_col' C_col' F_col
      have hD_col : D_col.Models ZF := preserves_zf_l L_col hN gen_col
      haveₛ⟨e_emb, inj_emb, full_emb, fixed_emb, _⟩ := iso_col.realize_l hEH old_col gen_big hD_col.1
      have gval_col (a : N.Domain) : Gval_d N C_col' Q_col' C_col' F_col a (e_emb (j_H a)) :=
        (fixed_emb a (e_emb (j_H a))).mpr rfl
      have cov_D := cov_col'.cover_extension_l hN L_col gen_col (k := e_emb ∘ j_H) gval_col
      have hw_EH : E_H.IsOmega (j_H ω') := image_omega_kp_l j_H inj_H full_H hN (ZF.modelsKP hEH) hw'
      have hw_D : D_col.IsOmega (e_emb (j_H ω')) := image_omega_kp_l e_emb inj_emb full_emb hEH (ZF.modelsKP hD_col) hw_EH
      have dc_EH := ZFC.dc_l (kp_pair_l (ZF.modelsKP hEH)) hEH_ZFC hw_EH
      have pair_EH := image_product_l (hEM := hN.1) (hPM := KP.exists_pair (ZF.modelsKP hN))
        (hEN := hEH.1) (hPN := KP.exists_pair (ZF.modelsKP hEH)) j_H inj_H full_H pair'
      have seq_EH := image_fseq_l hN hEH j_H inj_H full_H hw' hw_EH seq'
      have tp_EH := image_tree_l j_H inj_H full_H tp'
      have tn_EH := image_tree_l j_H inj_H full_H tn'
      have cov_EH : Td_cover_d (kp_pair_l (ZF.modelsKP hEH))
          (j_H ω') (j_H ω') (j_H Y') (j_H F') (j_H Tp') (j_H Y') (j_H F') (j_H Tn') :=
        fun x₀ fx₀ =>
          (cov_D (e_emb x₀) (image_function_l (hEM := hEH.1) (hPM := KP.exists_pair (ZF.modelsKP hEH))
            (hEN := hD_col.1) (hPN := KP.exists_pair (ZF.modelsKP hD_col)) e_emb inj_emb full_emb fx₀)).imp
            (tp_projection_reflect_l hEH hD_col e_emb inj_emb full_emb hw_EH hw_D dc_EH pair_EH seq_EH tp_EH fx₀)
            (tp_projection_reflect_l hEH hD_col e_emb inj_emb full_emb hw_EH hw_D dc_EH pair_EH seq_EH tn_EH fx₀)
      let E_U := extension_l N hN C' Q_C' z_C' U
      have hEU : E_U.Models ZF := preserves_zf_l ON_C hN genU
      have cov_EU : Td_cover_d (kp_pair_l (ZF.modelsKP hEU))
          (f_iso (j_H ω')) (f_iso (j_H ω')) (f_iso (j_H Y')) (f_iso (j_H F')) (f_iso (j_H Tp'))
          (f_iso (j_H Y')) (f_iso (j_H F')) (f_iso (j_H Tn')) := by
        intro x fx
        obtain ⟨x₀, rfl⟩ := onto_iso x
        have fx₀ := image_function_reflect_l hEH hEU f_iso inj_iso full_iso fx
        exact (cov_EH x₀ fx₀).imp
          (Tp_projection_d.image_l hEH hEU f_iso inj_iso full_iso pair_EH)
          (Tp_projection_d.image_l hEH hEU f_iso inj_iso full_iso pair_EH)
      have eq_ξ : ∀ i : Fin 8,
          ξ.bound i = f_iso (j_H ([ω', ω', Y', F', Tp', Y', F', Tn'].get i)) := fun i => by
        have gH : Gval_d N Q T_Q Q H ([ω', ω', Y', F', Tp', Y', F', Tn'].get i)
            (j_H ([ω', ω', Y', F', Tp', Y', F', Tn'].get i)) :=
          (gval_check_map_l OQ hN genH hbH j_H chk_H _ _).mpr rfl
        have gU : Gval_d N C' Q_C' z_C' U ([ω', ω', Y', F', Tp', Y', F', Tn'].get i) (ξ.bound i) :=
          ⟨b, (Fin.natAdd 14 i |> η.bound), hpU, hchk' i, hval_ξ i⟩
        exact gU.unique_l ON_C hN genU ((over_iso _ _).mp gH)
      exact (td_cover_sat_l (kp_pair_l (ZF.modelsKP hEU)) hEU.1 ξ
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr
        (by simpa only [Definitional.Term.eval, eq_ξ] using cov_EU))
    hZF hZFC ρ OC names_τ hq₀ hq₀_nz raw

/-- 基石定理 2（纯 ZFC 零大基数全宇宙战略力迫持久性）：只要地面博弈拥有必胜策略 σ₀ 且
偏序 (C, R_C, z_C) 上存在互补树包 trees，推前策略 k(σ₀) 在任意泛型扩张 E = M[g] 中自动必胜！ -/
theoremₛ ub_trees_strategy_persist_l (hZFC : M.Models ZFC)
    {p : Bool} {C R_C z_C ω B A H σ₀ Γ Y F U_pos U_neg : M.Domain}
    (trees : Ub_poset_trees_d (ZFC.models_zf_l hZFC) C R_C z_C ω B A Γ Y F U_pos U_neg)
    (hist : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ω H)
    (win₀ : Gm_win_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) p ω B H A σ₀)
    {g : M.Domain → Prop} (gen : Generic_d M C R_C z_C g)
    {k : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) C R_C z_C g).Domain}
    (hk : ∀ a, Gval_d M C R_C z_C g a (k a))
    {B_E A_E : (extension_l M (ZFC.models_zf_l hZFC) C R_C z_C g).Domain}
    (baireE : Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l trees.order (ZFC.models_zf_l hZFC) gen)))
      (k ω) B_E)
    (payoffE : ∀ x,
      (extension_l M (ZFC.models_zf_l hZFC) C R_C z_C g).mem x A_E ↔
      (extension_l M (ZFC.models_zf_l hZFC) C R_C z_C g).mem x B_E ∧
        Tp_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l trees.order (ZFC.models_zf_l hZFC) gen)))
          (k ω) (k ω) (k Y) (k F) (k U_pos) x) :
    let hE := preserves_zf_l trees.order (ZFC.models_zf_l hZFC) gen
    let IE := kp_pair_l (ZF.modelsKP hE)
    Gm_win_d IE p (k ω) B_E (k H) A_E (k σ₀) := by
  let hZF := ZFC.models_zf_l hZFC; let hKP := ZF.modelsKP hZF; let I := kp_pair_l hKP
  let E := extension_l M hZF C R_C z_C g
  have hE : E.Models ZF := preserves_zf_l trees.order hZF gen
  let IE := kp_pair_l (ZF.modelsKP hE)
  obtain ⟨q₀, hq₀⟩ := gen.inhabited
  obtain ⟨k₀, kc, kf, ki⟩ := check_map_l trees.order hZF gen hq₀
  have eqk : k₀ = k := funext fun a => (gval_check_map_l trees.order hZF gen hq₀ k₀ kc a (k a)).mp (hk a)
  subst k₀
  obtainₛ J, turns := ⟪n ∈ ω | Gm_even_d(ω, n)⟫ using I
  have hσ₀ : Fn0_d H ω σ₀ := fn0_of_function_l hKP win₀.1
  have cg_win : Cg_win_d I p ω ω H J B A σ₀ := ⟨hσ₀, fun x hxB cfol =>
    win₀.2 x hxB fun n hn gturn s cut a edge =>
      cfol n hn (by cases p; exact fun hnJ => gturn ((turns n).mp hnJ).2; exact (turns n).mpr ⟨hn, gturn⟩) s cut a edge⟩
  have cert : Tp_certificate_d hZF p ω ω (if p then Y else Y) (if p then F else F)
      (if p then U_neg else U_pos) H J σ₀ := by
    cases p
    · exact tp_certificate_l hZF trees.omega (ZFC.dc_l I hZFC trees.omega)
        trees.pair trees.space trees.tree_pos hist hσ₀ fun x fx cfol hpos =>
          cg_win.2 x ((trees.baire.2 x).mpr fx) cfol ((trees.proj_pos x).mp hpos)
    · exact tp_certificate_l hZF trees.omega (ZFC.dc_l I hZFC trees.omega)
        trees.pair trees.space trees.tree_neg hist hσ₀ fun x fx cfol hneg =>
          ((trees.proj_neg x).mp hneg).2 (cg_win.2 x ((trees.baire.2 x).mpr fx) cfol)
  have winner : Td_winner_d hZF p ω ω Y F U_pos Y F U_neg H J B A σ₀ :=
    ⟨hist, trees.baire.2, turns,
      fun x => ⟨fun hxA => ⟨trees.sub x hxA, (trees.proj_pos x).mpr hxA⟩,
        fun ⟨_, hpos⟩ => (trees.proj_pos x).mp hpos⟩, cg_win, cert⟩
  obtain ⟨B', W', out⟩ := winner.outward_l hZF hE k ki kf
    trees.omega trees.space trees.tree_pos trees.space trees.tree_neg
    (fun _ => trees.force_cover.cover_extension_l hZF trees.order gen hk)
  have hBE : B' = B_E := ds_space_unique_l IE hE.1 out.runs baireE.2
  have hWE : W' = A_E := hE.1.eq_of_same_members W' A_E fun x =>
    (out.payoff x).trans (by rw [hBE]; exact (payoffE x).symm)
  subst hBE hWE
  exact ⟨fn0_function_l (ZF.modelsKP hE) out.win.1, fun x hxB gfol =>
    out.win.2 x hxB fun i hi cturn s cut v edge =>
      gfol i hi (by cases p; exact fun hev => cturn ((out.turns i).mpr ⟨hi, hev⟩); exact ((out.turns i).mp cturn).2) s cut v edge⟩

end YesMetaZFC.SetTheory.LargeCardinal
```

---

## Layer 9：旗舰入口 [`Determinacy/LReal.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean) 全部 9 大主定理（含 $A = \emptyset$ 的 6 行无损退化）

```lean
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredCounterPayoff
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.CounterPayoff
import YesMetaZFC.SetTheory.Descriptive.UniversallyBaire

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 主定理 1（最弱局部互补树内核，可测尾迭代路线）：L(A_set, ℝ) ⊨ AD。 -/
theoremₛ wd_lar_trees_ad_l {ω α Vα η o K κ B A_set P_prod R_prod Γ Y F U_pos U_neg : M.Domain}
    (hw : M.IsOmega ω) (hα : Woodin_d I α) (rα : V_d I α Vα) (wα : M.mem ω Vα)
    (seq : Wd_sequence_d I ω η) (bound : M.IsSetFunctionFromTo I η ω κ)
    (empty : ∀ x, ¬ M.mem x o) (first : Rd_entry_d o K η)
    (hK : M.IsUncountableCardinal I ω K) (αK : M.mem α K) (meas : Measurable_d I κ)
    (space : Baire_d I ω B) (prod : Fp_product_d hZF ω η P_prod R_prod)
    (trees : Ub_poset_trees_d hZF P_prod R_prod P_prod ω B A_set Γ Y F U_pos U_neg) :
    (Relative.lar_model_l hZF A_set).SatisfiesSentence Axioms.ad_axiom :=
  Classical.byContradiction
    (nm_lar_counterexample_close_l hZFC hw hα rα wα seq bound empty first hK αK meas space prod trees)

/-- 主定理 2（拓扑泛 Baire 封顶版，可测尾迭代路线）：A_set ∈ Γ^∞ ⟹ L(A_set, ℝ) ⊨ AD。 -/
theoremₛ wd_ub_lar_ad_l {ω η κ B τB A_set : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (space : Baire_d I ω B) (topB : Ds_baire_top_d I ω B τB)
    (ub : Ub_top_d hZF ω B τB A_set) :
    (Relative.lar_model_l hZF A_set).SatisfiesSentence Axioms.ad_axiom := by
  haveₛ⟨η', o, K, α, Vα, seq', bound', empty, first, hK, hα, rα, wα, αK⟩ := nm_woodin_tail_l hZF hw seq bound
  haveₛ⟨P_prod, R_prod, prod⟩ := fp_product_l hZF hw bound'
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_baire_top_poset_trees_l hZFC topB ub (prod.order_l hZF)
  exact wd_lar_trees_ad_l hZFC hw hα rα wα seq' bound' empty first hK αK meas space prod trees

/-- 主定理 3（零可测基数内核：ω+2 个 Woodin + 1 强不可达 θ + 单乘积偏序互补树 ⟹ L(A_set, ℝ) ⊨ AD）。 -/
theoremₛ wd_proper_lar_trees_ad_l
    {ω α Vα η o K μ δ Zδ θ B A_set P_prod R_prod Γ Y F U_pos U_neg : M.Domain}
    (hw : M.IsOmega ω) (hα : Woodin_d I α) (rα : V_d I α Vα) (wα : M.mem ω Vα)
    (seq : Wd_sequence_d I ω η) (fa : M.IsSetFunctionFromTo I η ω μ)
    (empty : ∀ x, ¬ M.mem x o) (first : Rd_entry_d o K η)
    (hK : M.IsUncountableCardinal I ω K) (αK : M.mem α K)
    (small : M.mem μ δ) (hδ : Woodin_d I δ) (rδ : V_d I δ Zδ)
    (δθ : M.mem δ θ) (regθ : M.IsRegularCardinal I θ) (strθ : M.IsStrongLimitCardinal I θ)
    (space : Baire_d I ω B) (prod : Fp_product_d hZF ω η P_prod R_prod)
    (trees : Ub_poset_trees_d hZF P_prod R_prod P_prod ω B A_set Γ Y F U_pos U_neg) :
    (Relative.lar_model_l hZF A_set).SatisfiesSentence Axioms.ad_axiom :=
  Classical.byContradiction
    (wd_lar_counterexample_close_l hZFC hw hα rα wα seq fa empty first hK αK small hδ rδ δθ regθ strθ space prod trees)

/-- 主定理 4（真类个 Woodin + 拓扑泛 Baire，零可测基数路线）：A_set ∈ Γ^∞ ⟹ L(A_set, ℝ) ⊨ AD。 -/
theoremₛ wd_proper_ub_lar_ad_l {ω B τB A_set : M.Domain}
    (hw : M.IsOmega ω) (proper : Wd_proper_d I)
    (space : Baire_d I ω B) (topB : Ds_baire_top_d I ω B τB)
    (ub : Ub_top_d hZF ω B τB A_set) :
    (Relative.lar_model_l hZF A_set).SatisfiesSentence Axioms.ad_axiom := by
  haveₛ⟨α, Vα, η, o, K, μ, δ, Zδ, _, _, _, hα, rα, wα, empty, first, hK, αK, seq, fa, small, hδ, rδ, _, _⟩ :=
    wd_product_l hZFC hw proper
  haveₛ⟨θ, δθ, wdθ⟩ := proper δ hδ.regular_l.isCardinal.1
  have ⟨_, _, _, _, regθ, strθ, _, _⟩ := wdθ
  haveₛ⟨P_prod, R_prod, prod⟩ := fp_product_l hZF hw fa
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_baire_top_poset_trees_l hZFC topB ub (prod.order_l hZF)
  exact wd_proper_lar_trees_ad_l hZFC hw hα rα wα seq fa empty first hK αK small hδ rδ δθ regθ strθ space prod trees

/-- 主定理 5（原旗舰定理 `wd_lr_ad_l`，原签名逐字符 0 改动，由 A = ∅ 6 行直接导出！）。 -/
theoremₛ wd_lr_ad_l {ω A κ} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω A)
    (bound : M.IsSetFunctionFromTo I A ω κ) (meas : Measurable_d I κ) :
    M.SatisfiesSentence Axioms.lr_ad := by
  haveₛ⟨η', o, K, α, Vα, seq', bound', empty, first, hK, hα, rα, wα, αK⟩ := nm_woodin_tail_l hZF hw seq bound
  obtainₛ B from baire_exists_l I hZF hw
  haveₛ⟨P_prod, R_prod, prod⟩ := fp_product_l hZF hw bound'
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_empty_poset_trees_l hZF space empty (prod.order_l hZF)
  have had := wd_lar_trees_ad_l hZFC hw hα rα wα seq' bound' empty first hK αK meas space prod trees
  exact (lr_ad_axiom_sat_l hZF).mpr (Relative.lar_model_empty_eq_l hZF empty ▸ had)

/-- 主定理 6（真类个 Woodin 推出 L(ℝ) ⊨ AD，零可测基数，由 A = ∅ 7 行导出！）。 -/
theoremₛ wd_proper_lr_ad_l (proper : Wd_proper_d I) :
    M.SatisfiesSentence Axioms.lr_ad := by
  letₛ ω := ⟪ωₛ[M]⟫
  obtainₛ B from baire_exists_l I hZF hω
  haveₛ⟨α, Vα, η, o, K, μ, δ, Zδ, _, _, _, hα, rα, wα, empty, first, hK, αK, seq, fa, small, hδ, rδ, _, _⟩ :=
    wd_product_l hZFC hω proper
  haveₛ⟨θ, δθ, wdθ⟩ := proper δ hδ.regular_l.isCardinal.1
  have ⟨_, _, _, _, regθ, strθ, _, _⟩ := wdθ
  haveₛ⟨P_prod, R_prod, prod⟩ := fp_product_l hZF hω fa
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_empty_poset_trees_l hZF hB empty (prod.order_l hZF)
  have had := wd_proper_lar_trees_ad_l hZFC hω hα rα wα seq fa empty first hK αK small hδ rδ δθ regθ strθ hB prod trees
  exact (lr_ad_axiom_sat_l hZF).mpr (Relative.lar_model_empty_eq_l hZF empty ▸ had)

/-- 主定理 7（单 Woodin + Col(ω, δ₀)-互补树决定性）：1 个 Woodin 基数 δ₀ ⟹ Det_d(A)。 -/
theoremₛ wd1_trees_det_l {ω δ₀ B H C Q A Γ Y F U_pos U_neg : M.Domain}
    (space : Baire_d I ω B) (hist : Fseq_space_d I ω ω H) (hd : Woodin_d I δ₀)
    (collapse : Fseq_space_d I ω δ₀ C)
    (order : ∀ r s, Entry_d M r s Q ↔ M.mem r C ∧ M.mem s C ∧ M.MemberSubset s r)
    (trees : Ub_poset_trees_d hZF C Q C ω B A Γ Y F U_pos U_neg) :
    Det_d I ω B H A := by
  have ⟨w₀, X, hw₀, wδ, _, _, rank, _⟩ := hd
  have eqw := hw₀.eq_l hZF.1 space.1
  have hωX := ZF.v_ordinal_mem_l I hZF rank (eqw ▸ wδ)
  haveₛ⟨e, he, heω⟩ := space.1.1.1
  have hp : M.mem e C := (collapse e).mpr ⟨e, heω, ds_empty_fun_l I he⟩
  have hn : e ≠ C := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ hp)
  obtain ⟨η, checks⟩ := td_check_env_l hZFC (ω := ω) (A := ω) (Y := Y) (F := F) (T := U_pos)
    (Z := Y) (G := F) (S := U_neg) (C := C) (p := e) hp
  have force := trees.force_cover e hp hn η checks
  haveₛ⟨_, p, H', J, B', W, σ, winner⟩ := td_determinacy_l hZFC space.1 hd rank hωX heω
    trees.pair trees.space trees.tree_pos trees.pair trees.space trees.tree_neg
    trees.disjoint_l collapse order hp hn η checks force
  have gm := cg_win_gm_l hZF winner.turns winner.win
  have eB : B' = B := hZF.1.eq_of_same_members _ _ fun x => (winner.runs x).trans (space.2 x).symm
  have eH : H' = H := hZF.1.eq_of_same_members _ _ fun s => (winner.finite s).trans (hist s).symm
  have agrees x : M.mem x W ↔ M.mem x A :=
    (winner.payoff x).trans ⟨fun ⟨_, pr⟩ => (trees.proj_pos x).mp pr,
      fun hxA => ⟨eB.symm ▸ trees.sub x hxA, (trees.proj_pos x).mpr hxA⟩⟩
  have win : Gm_win_d I p ω B H A σ := ⟨eH ▸ gm.1, fun x hx follows => by
    have res := gm.2 x (eB.symm ▸ hx) follows
    cases p
    · exact fun hxA => res ((agrees x).mpr hxA)
    · exact (agrees x).mp res⟩
  exact p.casesOn (Or.inr ⟨σ, win⟩) (Or.inl ⟨σ, win⟩)

/-- 主定理 8（单 Woodin 拓扑泛 Baire 决定性）：1 个 Woodin 基数 δ₀ + A ∈ Γ^∞ ⟹ Det_d(A)。 -/
theoremₛ wd1_ub_det_l {ω δ₀ B τB H A : M.Domain}
    (space : Baire_d I ω B) (topB : Ds_baire_top_d I ω B τB)
    (hist : Fseq_space_d I ω ω H) (hd : Woodin_d I δ₀)
    (ub : Ub_top_d hZF ω B τB A) : Det_d I ω B H A := by
  haveₛ⟨C, Q, collapse, order, O⟩ := td_collapse_order_l hZFC (δ := δ₀) space.1
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_baire_top_poset_trees_l hZFC topB ub O
  exact wd1_trees_det_l hZFC space hist hd collapse order trees

/-- 主定理 9（单 Woodin 泛 Baire 三层模型战略贯通定理）：同一个策略集合 σ₀ 同时在无选择内模型 L(A, ℝ)、
地面 M 与全宇宙任意集合力迫扩张 E = M[g] 中获胜！ -/
theoremₛ wd1_ub_strategy_trinity_l {ω δ₀ B τB H A : M.Domain}
    (space : Baire_d I ω B) (topB : Ds_baire_top_d I ω B τB)
    (hist : Fseq_space_d I ω ω H) (hd : Woodin_d I δ₀)
    (ub : Ub_top_d hZF ω B τB A) :
    let L := Relative.lar_model_l hZF A
    let hL := Relative.lar_model_zf_l hZF A
    let JL := kp_pair_l (ZF.modelsKP hL)
    ∃ (p : Bool) (σ₀ : M.Domain),
      (∃ wL bL hL_sp aL σL : L.Domain,
        wL.val = ω ∧ bL.val = B ∧ hL_sp.val = H ∧ aL.val = A ∧ σL.val = σ₀ ∧
        Gm_win_d JL p wL bL hL_sp aL σL) ∧
      Gm_win_d I p ω B H A σ₀ ∧
      (∀ {C R_C z_C Γ Y F U_pos U_neg : M.Domain}
        (trees : Ub_poset_trees_d hZF C R_C z_C ω B A Γ Y F U_pos U_neg)
        {g : M.Domain → Prop} (gen : Generic_d M C R_C z_C g)
        {k : M.Domain → (extension_l M hZF C R_C z_C g).Domain}
        (hk : ∀ a, Gval_d M C R_C z_C g a (k a))
        {B_E A_E : (extension_l M hZF C R_C z_C g).Domain}
        (baireE : Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l trees.order hZF gen))) (k ω) B_E)
        (payoffE : ∀ y, (extension_l M hZF C R_C z_C g).mem y A_E ↔
          (extension_l M hZF C R_C z_C g).mem y B_E ∧
          Tp_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l trees.order hZF gen)))
            (k ω) (k ω) (k Y) (k F) (k U_pos) y),
        Gm_win_d (kp_pair_l (ZF.modelsKP (preserves_zf_l trees.order hZF gen)))
          p (k ω) B_E (k H) A_E (k σ₀)) := by
  have det := wd1_ub_det_l hZFC space topB hist hd ub
  obtain ⟨p, σ₀, winM⟩ : ∃ p σ₀, Gm_win_d I p ω B H A σ₀ :=
    det.elim (fun ⟨σ, h⟩ => ⟨true, σ, h⟩) (fun ⟨σ, h⟩ => ⟨false, σ, h⟩)
  exact ⟨p, σ₀, Relative.lar_gm_win_inward_l hZF space hist ub.subset_l winM, winM,
    fun trees gen hk baireE payoffE =>
      ub_trees_strategy_persist_l hZFC trees hist winM gen hk baireE payoffE⟩

end YesMetaZFC.SetTheory.LargeCardinal
```

---

## 附录：Phase 2（`LipschitzReduction` & `ThetaConfluence` 零 `sorry` De Bruijn 核）与 `Stationary/` 去 `Acc` 手术

1. **`LipschitzReduction.lean` 零 `sorry` 内部 $\omega$-递归核 `lip_play_exists_l`** 与 **`ThetaConfluence.lean` 零 `sorry` 深度 `Fin 7` 汇流核 `lar_od_confluence_l` / `lar_hod_confluence_l`**：
   - `lar_od_confluence_s : UnarySchema 2` 仅用 2 个序数自由参数 `[\theta_A, q]`，内层压入 4 层存在量词 `∃ ω' B' Z S'`（直接采用 `lar_tc_m (.bound 1) (.bound 2) .newest` 避开单元素 `Tc_d {Z, B'}` 错放 `{Z, B'}` 入种子的陷阱！），由 `(od_eval_s kpair_convention_l).code.erase` 兼容一切非标准内部公式码；
   - `lip_step_s : BinarySchema 3` 通过纯加法 + 后继定义的 `Lip_half_d` 与 `ZF.recursiveSequenceIn_existsUnique` 在非标准 $\omega$ 上一步生成唯一整局对局 $z \in B$。
2. **`CollapseRealSeed.lean` 零 `Omega_std_d` / 零 `Acc` `er_real_seed_l` & `er_pair_seed_l`** 与 **`CountableSharpWoodin.lean` 双阶段通用 `woodin_small_forcing_l`**：
   - `er_real_seed_value_l` 剥离最弱前提 `(nat : ∀ x ∈ ω, ∃ a, Rd_entry_d a x k)`（兼容单点集 `er_singleton_seed_l`），`er_real_seed_l` 由常值实数 `w ↦ y` 在 `0 = ∅` 处求值 9 行零 `Omega_std_d` 导出 `nat`，`er_pair_seed_l` 逐点固定 $S_1 = \mathrm{TC}(\{A_0, B\})$；
   - `woodin_small_forcing_l` 将非标准程序编译拆为地面 $M$ 内零外部 `G` 依赖的 `sfm_force_compile_l`（`source_compile_core_l` + `hω.induction`）与扩张 $E = M[G]$ 内的 `sfm_force_eval_l`（`g.value_set_l` + `ωE.induction` + `j'.ssat_l`），**~75 行 100% 拔除 `Stationary/` 三处局部 `Acc`**！

---

## Layer 9（续）：点类闭合与包络决定性双模块（`HyperprojectiveUb.lean` & `UbEnvelope.lean`）

### 9.2 `Determinacy/HyperprojectiveUb.lean` — 10 参纯 `IsDelta0` 证书 `Dw_cert0_d` 驱动的零驻集塔 $(\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} \subseteq {<}\delta_0\text{-uB}$ 与 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \models \mathrm{AD}$


> **[`Absorption/HeightPreserve.lean:210-253`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/HeightPreserve.lean#L210-L253) 8 行多态 `extra` 冻结扩充补丁（保持 `OldProduct.lean` 0 行修改）**：
> 在 `ag_height_preserve_l` 中新增 `{k : Nat} (extra : Fin k → N.Domain) (hextra : ∀ j, N.mem (extra j) Z)`，将 `inside` 扩充至 `[ω, P, σ] ++ List.ofFn extra` 并调用 `ZF.v_list_bound_l`，同步返回 `(∀ j, N.mem (extra j) V)` 使 `fixed (extra j) : (e (extra j)).val = (extra j).val` 直接锁定全部 7 项低秩参数！

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

/-- 1. 常值零二值实数 `b_zero = ω × {o}`（供 `wd_initial_rank_l` 二值实数槽占位）。 -/
theoremₛ bc_const_zero_exists_l (hZF : M.Models ZF) {ω o : M.Domain}
    (hw : M.IsOmega ω) (empty_o : ∀ x, ¬ M.mem x o) :
    ∃ b_zero, Bc_binary_d ω b_zero := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have ho_ω : M.mem o ω := hw.empty_mem_l hZF.1 empty_o
  obtainₛ b_zero, fb, gb := ⟪ω ↦ o⟫ using I via ho_ω
  refine ⟨b_zero, fn0_of_function_l hKP fb, fun n v hnv => Or.inl ?_⟩
  have eqv : v = o := ((gb n v).mp hnv).2
  exact eqv ▸ empty_o

/-- 2. `Nkpair_d` 的 6 行无检查池极限秩层闭合引理（与 `Ap_name_d.rank_mem_l` 配套）。 -/
theoremₛ nkpair_rank_mem_l (hZF : M.Models ZF) {P a b σ θ X : M.Domain}
    (hσ : Nkpair_d M P a b σ) (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) θ X)
    (lim : M.IsLimitOrdinal θ) (hP : M.mem P X) (ha : M.mem a X) (hb : M.mem b X) :
    M.mem σ X := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have npair_mem {u w t : M.Domain} (hu : M.mem u X) (hw : M.mem w X) (ht : Npair_d M P u w t) : M.mem t X := by
    obtainₛ D, hD := ⟪{u, w}⟫
    have hDX : M.mem D X := ZF.v_pair_mem_l I hZF rank lim hu hw hD
    obtainₛ W, hW := ⟪D × P⟫ using I
    refine v_subset_mem_l I rank (ZF.v_product_mem_l I hZF rank lim hDX hP hW) fun v hv => ?_
    obtain ⟨p, hp, hvu | hvw⟩ := (ht v).mp hv
    · exact (hW v).mpr ⟨u, (hD u).mpr (Or.inl rfl), p, hp, hvu⟩
    · exact (hW v).mpr ⟨w, (hD w).mpr (Or.inr rfl), p, hp, hvw⟩
  obtain ⟨s, v, hs, hv, ht⟩ := hσ
  exact npair_mem (npair_mem ha ha hs) (npair_mem ha hb hv) ht

/-- 3. 弱测试壳 `Rf_hull_d` 上的纯 `IsDelta0` 免 `KP` 反射引理。 -/
theoremₛ Rf_hull_d.reflect_delta0_l (hZF : M.Models ZF)
    {ω T α V d S P c R π : M.Domain} {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : Rf_hull_d hZF ω T Φ v α V d S P c R π) (hw : M.IsOmega ω)
    {k} (φ : Formula 1 k) (hc : φ.FreeClosed) (hd : φ.IsDelta0)
    (x y : Fin k → M.Domain) (hy : ∀ i, Rd_entry_d (y i) (x i) π)
    (hsat : Formula.satisfies ⟨x, fun _ => ω⟩ φ) :
    Formula.satisfies ⟨y, fun _ => ω⟩ φ :=
  (smap_delta_l (kp_pair_l (ZF.modelsKP hZF)) hZF hw h.transitive
    (v_transitive_l (kp_pair_l (ZF.modelsKP hZF)) h.rank) h.model h.target h.map
    φ hc hd ⟨y, fun _ => ω⟩ ⟨x, fun _ => ω⟩ hy).mpr hsat

/-- 4. 任意初等映射 `Smap_d` 对背景实数 `a₀ : ω → ω` 的原像字面固定性（复用 `relation_preimage_l`）。 -/
theoremₛ smap_fixed_real_l (hZF : M.Models ZF) {ω c d X R Y S π a' a₀ : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c X R)
    (my : Smem_d (kp_pair_l (ZF.modelsKP hZF)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP hZF)) ω c d X Y π)
    (hωX : M.mem ω X) (fa₀ : Fn0_d ω ω a₀) (ha : Rd_entry_d a' a₀ π) : a' = a₀ := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have fixω := map.omega_l I hZF hw tx ty mx my hωX
  have nat := map.natural_l hZF hw tx ty mx my hωX
  exact map.relation_preimage_l hZF hw tx ty mx my fixω nat ha
    ⟨(fn0_function_l (ZF.modelsKP hZF) fa₀).1.1, fun _ _ e => fa₀.bound_l e⟩

/-- 5. 测试壳中完整 Baire 空间原像的实数迹识别：`Rb_reals_d P ω y₂`。 -/
theoremₛ Rf_hull_d.rb_reals_of_baire_l (hZF : M.Models ZF)
    {ω T α V d S P c R π B y₂ : M.Domain} {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : Rf_hull_d hZF ω T Φ v α V d S P c R π) (hw : M.IsOmega ω) (hω : M.mem ω P)
    (space : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (hy₂ : Rd_entry_d y₂ B π) :
    Rb_reals_d P ω y₂ := by
  obtain ⟨B₀, hB₀, reals₀⟩ := h.reals_l hZF hw hω
  obtain ⟨C₀, bc₀, comp₀⟩ := h.real_image_l hZF hw hω hB₀ reals₀
  have eC : C₀ = B := hZF.1.eq_of_same_members C₀ B fun r => (comp₀.2 r).trans (space.2 r).symm
  have eB : B₀ = y₂ := h.map.1.2 B₀ y₂ B (eC ▸ bc₀) hy₂
  exact eB ▸ reals₀

/-- 6. 测试壳中实数子集 `A ⊆ B` 的原像截口识别：`r ∈ y₁ ↔ r ∈ A ∧ r ∈ y₂`（无需伪造 `∩ₘ`！）。 -/
theoremₛ Rf_hull_d.subset_real_trace_l (hZF : M.Models ZF)
    {ω T α V d S P c R π A B y₁ y₂ : M.Domain} {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : Rf_hull_d hZF ω T Φ v α V d S P c R π) (hw : M.IsOmega ω) (hω : M.mem ω P)
    (subA : M.MemberSubset A B) (reals : Rb_reals_d P ω y₂)
    (hy₁ : Rd_entry_d y₁ A π) (hy₂ : Rd_entry_d y₂ B π) :
    ∀ r, M.mem r y₁ ↔ M.mem r A ∧ M.mem r y₂ := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have vt := v_transitive_l I h.rank
  have hsub₁₂ : M.MemberSubset y₁ y₂ :=
    (h.map.subset_l hZF hw h.transitive vt h.model h.target hy₁ hy₂).mpr subA
  intro r
  constructor
  · intro hr₁
    have hr₂ := hsub₁₂ r hr₁
    have ⟨hrP, fr⟩ := (reals r).mp hr₂
    have fix_r := h.real_fixed_l hZF hw hω hrP fr
    exact ⟨(h.map.member_l I hZF hw h.model h.target fix_r hy₁).mp hr₁, hr₂⟩
  · rintro ⟨hrA, hr₂⟩
    have ⟨hrP, fr⟩ := (reals r).mp hr₂
    have fix_r := h.real_fixed_l hZF hw hω hrP fr
    exact (h.map.member_l I hZF hw h.model h.target fix_r hy₁).mpr hrA

/-- 7. 一层纯 `IsDelta0` 种子谓词 `Rf_lar_seed0_d` 与二元最小传递闭包 `Lar_tc_d` 的双向等价。 -/
theoremₛ lar_rf_seed0_iff_l (hKP : M.Models KP) {ω A B S : M.Domain}
    (hw : M.IsOmega ω) (reals : ∀ r, M.mem r B → Fn0_d ω ω r)
    (ne : ∃ r, M.mem r B) (subA : M.MemberSubset A B) :
    Rf_lar_seed0_d ω A B S ↔ Lar_tc_d A B S := by
  obtain ⟨U, V, S₀, un, un', seed₀⟩ := rf_seed_exists_l hKP ω B
  have tc₀ : Tc_d B S₀ := rf_seed_l (hw.transitive hKP) reals ne un un' seed₀
  obtainₛ S₁, un₁ := ⟪S₀ ∪ {A}⟫
  have tc₁ : Lar_tc_d A B S₁ := lar_tc_union_l subA tc₀ un₁
  have char₁ x : M.mem x S₁ ↔ x = A ∨ x = B ∨ M.mem x B ∨
      (∃ r, M.mem r B ∧ M.mem x r) ∨ (∃ r, M.mem r B ∧ ∃ p, M.mem p r ∧ M.mem x p) ∨ M.mem x ω := by
    rw [un₁ x, seed₀ x]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | hxB | hxU | hxV | hxω) | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hxB))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((un x).mp hxU))))
      · obtain ⟨p, hpU, hxp⟩ := (un' x).mp hxV
        obtain ⟨r, hrB, hpr⟩ := (un p).mp hpU
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hrB, p, hpr, hxp⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxω))))
      · exact Or.inl rfl
    · rintro (rfl | rfl | hxB | ⟨r, hrB, hxr⟩ | ⟨r, hrB, p, hpr, hxp⟩ | hxω)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl hxB))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ((un x).mpr ⟨r, hrB, hxr⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ((un' x).mpr ⟨p, (un p).mpr ⟨r, hrB, hpr⟩, hxp⟩)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hxω))))
  exact ⟨fun h0 => (hKP.1.eq_of_same_members S S₁ fun x => (h0 x).trans (char₁ x).symm) ▸ tc₁,
    fun htc => (lar_tc_unique_l hKP.1 htc tc₁) ▸ char₁⟩

/-- 8. `Rb_reals_d` 唯一性、`Lar_tc_d` 存在性与成员满反射传递性（纯 ZF/KP）。 -/
theoremₛ rb_reals_unique_l (hE : Extensional M) {P ω B₁ B₂ : M.Domain}
    (h₁ : Rb_reals_d P ω B₁) (h₂ : Rb_reals_d P ω B₂) : B₁ = B₂ :=
  hE.eq_of_same_members B₁ B₂ fun x => (h₁ x).trans (h₂ x).symm

theoremₛ lar_tc_exists_l (hZF : M.Models ZF) {A B : M.Domain} (subA : M.MemberSubset A B) :
    ∃ S, Lar_tc_d A B S := by
  obtain ⟨S₀, tc₀⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP hZF)) hZF B
  obtainₛ S, un := ⟪S₀ ∪ {A}⟫
  exact ⟨S, lar_tc_union_l subA tc₀ un⟩

theoremₛ image_transitive_reflect_l {D : Structure.{u}} {E : Structure.{v}}
    (f : D.Domain → E.Domain) (fi : Function.Injective f)
    (ff : ∀ a y, E.mem y (f a) ↔ ∃ b, D.mem b a ∧ f b = y)
    {Q : D.Domain} (htr : E.TransitiveSet (f Q)) : D.TransitiveSet Q :=
  fun x hx y hy => (image_member_l f fi ff).mp
    (htr (f x) ((image_member_l f fi ff).mpr hx) (f y) ((image_member_l f fi ff).mpr hy))

/-- 9. `st_rel_m` 与 `St_d` 的 4 参环境桥接引理。 -/
theoremₛ st_rel_to_st_l {Q : M.Domain} (hn : Nonempty {z // M.mem z Q})
    (ψ : Formula 1 4) (hc : ψ.FreeClosed) (v : Fin 4 → M.Domain)
    (hv : ∀ i, M.mem (v i) Q) :
    Formula.satisfies ⟨![Q, v 0, v 1, v 2, Q, v 3], fun _ => Q⟩
      (st_rel_m ψ (.bound 0 : Term 6) ![.bound 1, .bound 2, .bound 3, .bound 5]) ↔
    St_d Q ψ v := by
  let η : Env (rt_model_l Q hn) 4 := ⟨fun i => ⟨v i, hv i⟩, fun _ => hn.some⟩
  refine (st_rel_sat_l hn ψ hc η ⟨![Q, v 0, v 1, v 2, Q, v 3], fun _ => Q⟩
    (.bound 0) ![.bound 1, .bound 2, .bound 3, .bound 5] rfl (fun i => by fin_cases i <;> rfl)).trans ?_
  exact ⟨fun h => ⟨hn, fun a => (Formula.closed_env_l ψ hc rfl).mp h⟩,
    fun ⟨_, h⟩ => (Formula.closed_env_l ψ hc rfl).mpr (h hn.some)⟩

/-- 10. 空顶条件检查名的商值对齐引理。 -/
theoremₛ check_qval_of_ground_l {N : Structure.{u}} {B R z o x sx : N.Domain}
    (O : Cond_order_d N B R z) (hN : N.Models ZF) {G : N.Domain → Prop}
    (gen : Generic_d N B R z G) (hoG : G o) (chk : Check_d N o x sx)
    {y : (extension_l N hN B R z G).Domain} (hy : Gval_d N B R z G x y) :
    Qval_d N B R z G sx y := by
  obtain ⟨k, kc, _, _⟩ := check_map_l O hN gen hoG
  have eq : k x = y := (gval_check_map_l O hN gen hoG k kc x y).mp hy
  exact eq ▸ kc x sx chk

/-- 11. 7 项冻结参数落入 `V_{δ_lim}` 的初等搬运引理（消费 `Ap_name_d.rank_mem_l` 与 `nkpair_rank_mem_l`）。 -/
theoremₛ extra_in_vdelta_transfer_l (hZF : M.Models ZF)
    {ω c₁ X₁ R₁ cY Yθ SY π₁ : M.Domain} (hw : M.IsOmega ω)
    (src₁ : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c₁ X₁ R₁)
    (srcY : Smem_d (kp_pair_l (ZF.modelsKP hZF)) cY Yθ SY)
    (hN₁ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).Models ZF)
    (hZFC₁ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).Models ZFC)
    (map₁ : Smap_d (kp_pair_l (ZF.modelsKP hZF)) ω c₁ cY X₁ Yθ π₁)
    {Vδ Γ̃ Ỹ F̃ Ũp Ũn : M.Domain}
    {w₁ A₁ μ₁ δ₁ Vδ₁ P₁ V₁ r₁ Γ₁ Y₁ F₁ Up₁ Un₁ ȧ₁ σ₁ :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).Domain}
    (hw₁ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).IsOmega w₁)
    (hVδ : Rd_entry_d Vδ₁.val Vδ π₁)
    (hΓ : Rd_entry_d Γ₁.val Γ̃ π₁) (hY : Rd_entry_d Y₁.val Ỹ π₁)
    (hF : Rd_entry_d F₁.val F̃ π₁) (hUp : Rd_entry_d Up₁.val Ũp π₁) (hUn : Rd_entry_d Un₁.val Ũn π₁)
    (in_Vδ : M.mem Γ̃ Vδ ∧ M.mem Ỹ Vδ ∧ M.mem F̃ Vδ ∧ M.mem Ũp Vδ ∧ M.mem Ũn Vδ)
    (wdδ₁ : Woodin_d (kp_pair_l (ZF.modelsKP hN₁)) δ₁)
    (rδ₁ : V_d (kp_pair_l (ZF.modelsKP hN₁)) δ₁ Vδ₁)
    (μδ₁ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).mem μ₁ δ₁)
    (fa₁ : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP hN₁)) A₁ w₁ μ₁)
    (prod₁ : Fp_product_d hN₁ w₁ A₁ P₁ V₁)
    (rp₁ : Rp_name_d hN₁ w₁ A₁ P₁ r₁)
    (ap₁ : Ap_name_d w₁ P₁ V₁ r₁ Y₁ F₁ Up₁ ȧ₁)
    (nkp₁ : Nkpair_d (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1) P₁ ȧ₁ r₁ σ₁)
    {N_lim : Structure.{u}} (e_qlim : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R₁) src₁.1.2.1).Domain → N_lim.Domain)
    (elem : Pe_d e_qlim) (k : Fin 7) :
    N_lim.mem (![e_qlim Γ₁, e_qlim Y₁, e_qlim F₁, e_qlim Up₁, e_qlim Un₁, e_qlim ȧ₁, e_qlim σ₁] k)
      (e_qlim Vδ₁) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let N₁ := smdl_structure_l I (R := R₁) src₁.1.2.1
  let J₁ := kp_pair_l (ZF.modelsKP hN₁)
  have pull_mem {u : N₁.Domain} {u_M : M.Domain} (hu : Rd_entry_d u.val u_M π₁) (hm : M.mem u_M Vδ) :
      N₁.mem u Vδ₁ :=
    (smem_member_l I src₁.1 src₁.2 u Vδ₁).mpr ((map₁.member_l I hZF hw src₁ srcY hu hVδ).mpr hm)
  obtain ⟨ω₀, _, hw₀, above, reg₁, str₁, _, _⟩ := wdδ₁
  have lim₁ := reg₁.isLimitOrdinal
  have above' : N₁.mem w₁ δ₁ := (hw₀.eq_l hN₁.1 hw₁) ▸ above
  have hw_V := ZF.v_ordinal_mem_l J₁ hN₁ rδ₁ above'
  have hμ_V := ZF.v_ordinal_mem_l J₁ hN₁ rδ₁ μδ₁
  have hP_V := prod₁.rank_mem_l hN₁ hw₁ rδ₁ lim₁ hw_V hμ_V
    (fun i κ' edge => ((v_ordinal_l J₁ rδ₁).mem μδ₁).transitive κ' (fa₁.output_mem_of_pairMember edge))
  obtain ⟨c₀, R₀, mdl₀, cert₀⟩ := zc_inaccessible_l hZFC₁ hw₁ above' reg₁ str₁ rδ₁
  have hr_V := rp₁.rank_mem_l hN₁ mdl₀ rδ₁ lim₁ (ZFC.models_zf_l (cert₀.native_l J₁ hN₁ hw₁)) hw_V hP_V prod₁
  have hȧ_V := ap₁.rank_mem_l hN₁ rδ₁ lim₁ hr_V hP_V
  have hσ_V := nkpair_rank_mem_l hN₁ nkp₁ rδ₁ lim₁ hP_V hȧ_V hr_V
  have mem₁ : N₁.mem (![Γ₁, Y₁, F₁, Up₁, Un₁, ȧ₁, σ₁] k) Vδ₁ := by
    fin_cases k
    · exact pull_mem hΓ in_Vδ.1
    · exact pull_mem hY in_Vδ.2.1
    · exact pull_mem hF in_Vδ.2.2.1
    · exact pull_mem hUp in_Vδ.2.2.2.1
    · exact pull_mem hUn in_Vδ.2.2.2.2
    · exact hȧ_V
    · exact hσ_V
  have htr := (em_member_l e_qlim elem (![Γ₁, Y₁, F₁, Up₁, Un₁, ȧ₁, σ₁] k) Vδ₁).mp mem₁
  fin_cases k <;> exact htr

/-- 12. 沿返回初等映射 `η₂ : X₂ ≺ Y_θ` 一次性将空条件力迫 `o₂ ⊩ dm_lar_pair_cov_m θ_D` 及全部 `Ap_lar_source_d` 证书推回真秩层 `V_θ`！ -/
theoremₛ push_cov_force_along_return_l (hZFC : M.Models ZFC)
    {θ_D : Bool → Formula 1 4} (hc : ∀ s, (θ_D s).FreeClosed)
    {ω B A A_seq μ o δ₀ θ Yθ P_prod R_prod a₀ Γ̃ Ỹ F̃ Ũp Ũn : M.Domain}
    (hw : M.IsOmega ω)
    (hB : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (subA : M.MemberSubset A B)
    (rθ : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ Yθ)
    (limθ : M.IsLimitOrdinal θ)
    (prodM : Fp_product_d (ZFC.models_zf_l hZFC) ω A_seq P_prod R_prod)
    (uB_comp : Ub_poset_trees_d (ZFC.models_zf_l hZFC) P_prod R_prod P_prod ω B A Γ̃ Ỹ F̃ Ũp Ũn)
    {cY SY c₂ X₂ R₂ η₂ : M.Domain}
    (srcY : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cY Yθ SY)
    (certY : Zc_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω cY Yθ SY)
    (src₂ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c₂ X₂ R₂)
    (cert₂ : Zc_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c₂ X₂ R₂)
    (map_η₂ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c₂ cY X₂ Yθ η₂)
    {w₂ A₂ μ₂ P₂ V₂ o₂ κ₂ a₀_2 sa₂ σ₂ ȧ₂ r₂ Γ₂ Y₂ F₂ Up₂ Un₂ :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1).Domain}
    (ew₂ : Rd_entry_d w₂.val ω η₂) (eA₂ : Rd_entry_d A₂.val A_seq η₂)
    (eμ₂ : Rd_entry_d μ₂.val μ η₂) (eo₂ : Rd_entry_d o₂.val o η₂)
    (eκ₂ : Rd_entry_d κ₂.val δ₀ η₂) (ea₀₂ : Rd_entry_d a₀_2.val a₀ η₂)
    (eΓ₂ : Rd_entry_d Γ₂.val Γ̃ η₂) (eY₂ : Rd_entry_d Y₂.val Ỹ η₂)
    (eF₂ : Rd_entry_d F₂.val F̃ η₂) (eUp₂ : Rd_entry_d Up₂.val Ũp η₂) (eUn₂ : Rd_entry_d Un₂.val Ũn η₂)
    (seq₂ : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert₂.native_l
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)))) w₂ A₂)
    (fa₂ : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert₂.native_l
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)))) A₂ w₂ μ₂)
    (prod₂ : Fp_product_d (ZFC.models_zf_l (cert₂.native_l
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)) w₂ A₂ P₂ V₂)
    (fn_a₂ : Fn0_d w₂ w₂ a₀_2)
    (emp₂ : ∀ x, ¬ (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1).mem x o₂)
    (first₂ : Entry_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1) o₂ κ₂ A₂)
    (local₂ : Ub_tree_pair_d (ZFC.models_zf_l (cert₂.native_l
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw))
      P₂ V₂ P₂ w₂ Γ₂ Y₂ F₂ Up₂ Un₂)
    (rp₂ : Rp_name_d (ZFC.models_zf_l (cert₂.native_l
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw)) w₂ A₂ P₂ r₂)
    (ap₂ : Ap_name_d w₂ P₂ V₂ r₂ Y₂ F₂ Up₂ ȧ₂)
    (nkp₂ : Nkpair_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1)
      P₂ ȧ₂ r₂ σ₂)
    (chk₂ : Check_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1)
      o₂ a₀_2 sa₂)
    (forced₂ : Forces_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := R₂) src₂.1.2.1)
      P₂ V₂ P₂ (dm_lar_pair_cov_m θ_D) ⟨![σ₂, sa₂], fun _ => σ₂⟩ o₂) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    let NY := smdl_structure_l I (R := SY) srcY.1.2.1
    let hNY := ZFC.models_zf_l (certY.native_l I hZF hw)
    ∃ (ω' A₀' P' V' W₀' σ' a₀' o' κ' sa' ȧ' r' Γ' Y' F' Up' Un' : NY.Domain),
      ω'.val = ω ∧ A₀'.val = A_seq ∧ a₀'.val = a₀ ∧ o'.val = o ∧ κ'.val = δ₀ ∧
      Wd_sequence_d (kp_pair_l (ZF.modelsKP hNY)) ω' A₀' ∧
      NY.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hNY)) A₀' ω' W₀' ∧
      Fp_product_d hNY ω' A₀' P' V' ∧
      Fn0_d ω' ω' a₀' ∧ (∀ x, ¬ NY.mem x o') ∧ Entry_d NY o' κ' A₀' ∧
      Ap_lar_source_d hZF srcY hNY ω' A₀' P' V' σ' B A ȧ' r' Γ' Y' F' Up' Un' ∧
      Check_d NY o' a₀' sa' ∧
      Forces_d NY P' V' P' (dm_lar_pair_cov_m θ_D) ⟨![σ', sa'], fun _ => σ'⟩ o' := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  let N₂ := smdl_structure_l I (R := R₂) src₂.1.2.1
  let hN₂ := ZFC.models_zf_l (cert₂.native_l I hZF hw)
  let NY := smdl_structure_l I (R := SY) srcY.1.2.1
  let hNY := ZFC.models_zf_l (certY.native_l I hZF hw)
  have trY := v_transitive_l I rθ
  obtain ⟨e, elem, values⟩ := map_η₂.project_l I hZF hw src₂.1 srcY.1
  have img_eq {z : N₂.Domain} {y : M.Domain} (hy : Rd_entry_d z.val y η₂) : (e z).val = y :=
    map_η₂.1.1.1.2 z.val (e z).val y (values z) hy
  have ew' := img_eq ew₂; have eA' := img_eq eA₂; have eμ' := img_eq eμ₂
  have eo' := img_eq eo₂; have eκ' := img_eq eκ₂; have ea₀' := img_eq ea₀₂
  have eΓ' := img_eq eΓ₂; have eY' := img_eq eY₂; have eF' := img_eq eF₂
  have eUp' := img_eq eUp₂; have eUn' := img_eq eUn₂
  have prod' : Fp_product_d hNY (e w₂) (e A₂) (e P₂) (e V₂) :=
    fp_product_image_l hN₂ hNY e elem prod₂
  have seq' : Wd_sequence_d (kp_pair_l (ZF.modelsKP hNY)) (e w₂) (e A₂) :=
    seq₂.image_l _ _ hN₂.1 hNY.1 e elem
  have fa' : NY.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hNY)) (e A₂) (e w₂) (e μ₂) := by
    transferₛ from fa₂ via elem reading Formula.satisfies_isFunctionFromTo_iff
  have fn_a' : Fn0_d (e w₂) (e w₂) (e a₀_2) := by
    transferₛ from fn_a₂ via elem using [hN₂.1, hNY.1] reading fn0_sat_l
  have emp' : ∀ x, ¬ NY.mem x (e o₂) := by
    transferₛ from emp₂ via elem reading Formula.satisfies_isEmpty_iff
  have first' : Entry_d NY (e o₂) (e κ₂) (e A₂) := by
    transferₛ from first₂ via elem using [hN₂.1, hNY.1] reading entry_sat_l
  have local' : Ub_tree_pair_d hNY (e P₂) (e V₂) (e P₂) (e w₂) (e Γ₂) (e Y₂) (e F₂) (e Up₂) (e Un₂) := by
    transferₛ from local₂ via elem using [hN₂.1, hNY.1] reading ub_tree_pair_sat_l
  have rp' : Rp_name_d hNY (e w₂) (e A₂) (e P₂) (e r₂) := rp_name_image_l hN₂ hNY e elem rp₂
  have ap' : Ap_name_d (e w₂) (e P₂) (e V₂) (e r₂) (e Y₂) (e F₂) (e Up₂) (e ȧ₂) :=
    ap_name_image_l e elem hN₂.1 hNY.1 ap₂
  have nkp' : Nkpair_d NY (e P₂) (e ȧ₂) (e r₂) (e σ₂) := by
    transferₛ from nkp₂ via elem using [hN₂.1, hNY.1] reading nkpair_sat_l
  have chk' : Check_d NY (e o₂) (e a₀_2) (e sa₂) := by
    transferₛ from chk₂ via elem using [hN₂.1, hNY.1] reading check_sat_l
  have forced' : Forces_d NY (e P₂) (e V₂) (e P₂) (dm_lar_pair_cov_m θ_D)
      ⟨![e σ₂, e sa₂], fun _ => e σ₂⟩ (e o₂) := by
    let ρ₂ : Env N₂ 6 := ⟨[P₂, V₂, o₂, σ₂, sa₂, a₀_2].get, fun _ => σ₂⟩
    have hsat₂ : Formula.satisfies ρ₂
        (force_at_m (dm_lar_pair_cov_m θ_D) ![.bound 3, .bound 4] (.bound 0) (.bound 1) (.bound 0) (.bound 2)) :=
      (force_at_sat_l (dm_lar_pair_cov_m θ_D) ρ₂ ![.bound 3, .bound 4] (.bound 0) (.bound 1) (.bound 0) (.bound 2)).mpr
        ((forces_env_l hN₂.1 _ (dm_lar_pair_cov_closed_l (hc true) (hc false)) _ _
          (by intro i; fin_cases i <;> rfl) o₂).mp forced₂)
    have hsatY := (elem _ (force_at_closed_l _ _ _ _ _ _ (dm_lar_pair_cov_closed_l (hc true) (hc false))
      (by intro i; fin_cases i <;> rfl) rfl rfl rfl rfl) ρ₂).mp hsat₂
    exact (forces_env_l hNY.1 _ (dm_lar_pair_cov_closed_l (hc true) (hc false)) _ _
      (by intro i; fin_cases i <;> rfl) (e o₂)).mp
      ((force_at_sat_l (dm_lar_pair_cov_m θ_D) (image_env_l e ρ₂)
        ![.bound 3, .bound 4] (.bound 0) (.bound 1) (.bound 0) (.bound 2)).mp hsatY)
  -- 对齐 (e P₂).val = P_prod 及 Entry_d M p q (e V₂).val ↔ Entry_d M p q R_prod，由同余导出背景 Ub_poset_trees_d！
  have ni : Function.Injective (Subtype.val : NY.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I srcY trY
  have hw_e : NY.IsOmega (e w₂) := local'.omega
  have prod'_M : Fp_product_d hZF ω A_seq (e P₂).val (e V₂).val := by
    have pm := image_fp_product_l hNY hZF Subtype.val ni nf hw_e hw prod'
    simpa only [ew', eA'] using pm
  have eP_eq : (e P₂).val = P_prod := hZF.1.eq_of_same_members _ _ fun p =>
    (prod'_M.conditions p).trans (prodM.conditions p).symm
  have hB_Y : M.mem B Yθ := ZF.v_function_space_mem_l I hZF rθ limθ (ew' ▸ (e w₂).property) (fun _ h => h) hB.2
  have hA_Y : M.mem A Yθ := v_subset_mem_l I rθ hB_Y subA
  have fcov_e : Ub_force_cover_d (e P₂).val (e V₂).val (e P₂).val ω Ỹ F̃ Ũp Ũn := by
    have fcov_0 : Ub_force_cover_d P_prod (e V₂).val P_prod ω Ỹ F̃ Ũp Ũn :=
      (ub_force_cover_order_congr_l hZF uB_comp.pair (prodM.order_l hZF) (eP_eq ▸ prod'_M.order_l hZF)
        (fun _ _ => Iff.rfl)
        (fun p q _ _ => (prodM.order p q).trans (eP_eq ▸ prod'_M.order p q).symm)).mp uB_comp.force_cover
    exact eP_eq.symm ▸ fcov_0
  have trees_e : Ub_poset_trees_d hZF (e P₂).val (e V₂).val (e P₂).val (e w₂).val B A
      (e Γ₂).val (e Y₂).val (e F₂).val (e Up₂).val (e Un₂).val := by
    rw [ew', eΓ', eY', eF', eUp', eUn']
    exact ⟨⟨hw, prod'_M.order_l hZF, uB_comp.pair, uB_comp.space, uB_comp.tree_pos, uB_comp.tree_neg, fcov_e⟩,
      hB, subA, uB_comp.proj_pos, uB_comp.proj_neg⟩
  exact ⟨e w₂, e A₂, e P₂, e V₂, e μ₂, e σ₂, e a₀_2, e o₂, e κ₂, e sa₂,
    e ȧ₂, e r₂, e Γ₂, e Y₂, e F₂, e Up₂, e Un₂,
    ew', eA', ea₀', eo', eκ', seq', fa', prod', fn_a', emp', first',
    ⟨ew'.symm ▸ hB, hA_Y, trees_e, local', rp', ap', nkp'⟩, chk', forced'⟩



/-- 单点实数 y ∈ B 在层 W₀ 内的正负传递集合见证（纯 IsDelta0 子谓词，量词深度 2）。 -/
set_predicate Dw_point0_d / dw_point0_m
    (θ_D : Bool → Formula 1 4) (A B a₀ W₀ y) bound in M
    using θ_D satisfies dw_point0_read_l :=
  ⟪∃ Q ∈ W₀, Formula.satisfies_isTransitive_iff(Q) ∧ A ∈ Q ∧ B ∈ Q ∧
    (⌜st_rel_m (θ_D true) (.newest : Term 6)
        ![.bound 1, .bound 2, .bound 3, .bound 5]⌝ₚ(Q, A, B, a₀, W₀, y) ∨
     ⌜st_rel_m (θ_D false) (.newest : Term 6)
        ![.bound 1, .bound 2, .bound 3, .bound 5]⌝ₚ(Q, A, B, a₀, W₀, y))⟫

/-- 10 参纯 IsDelta0 统一层证书 v = [ω, A, B, S₁, a₀, β₀, W₀, Dc, Hc, Wc]，免 KP 穿越弱测试壳 P₀！ -/
set_predicate Dw_cert0_d / dw_cert0_m
    (θ_D : Bool → Formula 1 4) (v:assign[10]) bound in M
    using θ_D satisfies dw_cert0_read_l :=
  ⟪omega0_sat_l(v[0]) ∧ rf_lar_seed0_sat_l(v[0], v[1], v[2], v[3]) ∧
    v[1] ⊆ v[2] ∧ v[4] ∈ v[2] ∧
    KP.ord0_sat_l(v[5]) ∧ Formula.satisfies_isTransitive_iff(v[6]) ∧
    v[5] ∈ v[7] ∧ v[7] ∈ v[9] ∧ v[8] ∈ v[9] ∧ v[6] ∈ v[9] ∧
    rd_entry0_sat_l(v[5], v[6], v[8]) ∧
    rc_matrix_anchor_sat_l[ja_op_s] (rowₛ[v[3]], v[5], v[6], v[9], v[3]) ∧
    (∀ y ∈ v[2], ⌜dw_point0_m θ_D (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)⌝ₚ(
      v[1], v[2], v[4], v[6], y))⟫

theoremₛ dw_cert0_delta_l (θ_D : Bool → Formula 1 4) : (dw_cert0_m θ_D).IsDelta0 :=
  .conj (omega0_delta_l _) (.conj (rf_lar_seed0_delta_l ..)
    (.conj (.atom _ _ _) (.conj (.mem _ _)
      (.conj (KP.ord0_delta_l _) (.conj (.forallMem _ (.forallMem _ (.mem _ _)))
        (.conj (.mem _ _) (.conj (.mem _ _) (.conj (.mem _ _) (.conj (.mem _ _)
          (.conj (rd_entry0_delta_l ..)
            (.conj ((rc_value_s ja_op_s).matrix.delta0.bind_l _)
              (.forallMem _ (dw_point0_delta_l θ_D ..)))))))))))))

/-- 核心高度吸收与顶条件回推引理（100% 零可测、零正规测度尾迭代、零驻集塔、零省略）：
从地面 10 参纯 Δ₀ 证书 `Dw_cert0_d θ_D` 出发，经可数源 X₁ ≺ V_θ → 弱测试壳 P₀ 纯 Δ₀ 反射 →
吸收极限 X_lim → `ag_height_preserve_l` 冻结 7 项低秩参数并吸收层高 β̄₀ ∈ X₂ →
在 X₂[H₀] 中由 `ja_value_image_l` + `st_image_l` 建立 `Dm_lar_pair_cov_d θ_D` →
由对称顶真值 `top_truth_l.mpr` 与初等嵌入 η₂ : X₂ ≺ V_θ 回推得真秩层 `o' ⊩ dm_lar_pair_cov_m θ_D`！ -/
theoremₛ dw_cert0_height_top_force_l (hZFC : M.Models ZFC)
    {θ_D : Bool → Formula 1 4} (hc : ∀ s, (θ_D s).FreeClosed)
    {ω B A S₁ a₀ β₀ W₀ Dc Hc Wc A_seq o δ₀ μ δ θ Vδ Yθ P_prod R_prod Γ̃ Ỹ F̃ Ũp Ũn : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (subA : M.MemberSubset A B) (fa₀ : Fn0_d ω ω a₀)
    (seq : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω A_seq)
    (fa_seq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) A_seq ω μ)
    (empty_o : ∀ x, ¬ M.mem x o) (first : Rd_entry_d o δ₀ A_seq)
    (hδ : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (μδ : M.mem μ δ) (δθ : M.mem δ θ)
    (regθ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ)
    (strθ : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ)
    (rδ : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ Vδ)
    (rθ : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ Yθ)
    (prod : Fp_product_d (ZFC.models_zf_l hZFC) ω A_seq P_prod R_prod)
    (uB_comp : Ub_poset_trees_d (ZFC.models_zf_l hZFC) P_prod R_prod P_prod ω B A Γ̃ Ỹ F̃ Ũp Ũn)
    (in_Vδ : M.mem Γ̃ Vδ ∧ M.mem Ỹ Vδ ∧ M.mem F̃ Vδ ∧ M.mem Ũp Vδ ∧ M.mem Ũn Vδ)
    (cert0 : Dw_cert0_d θ_D ![ω, A, B, S₁, a₀, β₀, W₀, Dc, Hc, Wc]) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ cY SY (srcY : Smem_d I cY Yθ SY) (certY : Zc_model_d I ω cY Yθ SY),
      let NY := smdl_structure_l I (R := SY) srcY.1.2.1
      let hNY := ZFC.models_zf_l (certY.native_l I hZF hw)
      ∃ (ω' A₀' P' V' W₀' σ' a₀' o' κ' sa' ȧ' r' Γ' Y' F' Up' Un' : NY.Domain),
        ω'.val = ω ∧ A₀'.val = A_seq ∧ a₀'.val = a₀ ∧ o'.val = o ∧ κ'.val = δ₀ ∧
        Wd_sequence_d (kp_pair_l (ZF.modelsKP hNY)) ω' A₀' ∧
        NY.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hNY)) A₀' ω' W₀' ∧
        Fp_product_d hNY ω' A₀' P' V' ∧
        Fn0_d ω' ω' a₀' ∧ (∀ x, ¬ NY.mem x o') ∧ Entry_d NY o' κ' A₀' ∧
        Ap_lar_source_d hZF srcY hNY ω' A₀' P' V' σ' B A ȧ' r' Γ' Y' F' Up' Un' ∧
        Check_d NY o' a₀' sa' ∧
        Forces_d NY P' V' P' (dm_lar_pair_cov_m θ_D) ⟨![σ', sa'], fun _ => σ'⟩ o' := by
  let hZF := ZFC.models_zf_l hZFC; let hKP := ZF.modelsKP hZF
  let hKPi := ZF.models_kpi_l hZF; let I := kp_pair_l hKP
  have trθ := v_transitive_l I rθ
  have subδθ := ZF.v_mono_l I hZF rδ rθ (regθ.isCardinal.1.transitive.memberSubset δθ)
  obtain ⟨ω_δ, _, hw_δ, wδ₀, regδ, _, _, _⟩ := hδ
  have wδ : M.mem ω δ := (hw_δ.eq_l hZF.1 hw) ▸ wδ₀
  have wθ := regθ.isCardinal.1.transitive δ δθ ω wδ
  haveₛ⟨b_zero, bin_zero⟩ := bc_const_zero_exists_l hZF hw empty_o
  have hB_Y := ZF.v_function_space_mem_l I hZF rθ regθ.isLimitOrdinal
    (ZF.v_ordinal_mem_l I hZF rθ wθ) (fun _ h => h) hB.2
  have ha₀_Y := trθ B hB_Y a₀ ((hB.2 a₀).mpr (fn0_function_l hKP fa₀))
  have hb₀_Y := trθ B hB_Y b_zero ((hB.2 b_zero).mpr (fn0_function_l hKP bin_zero.1))
  obtain ⟨W_ωμ, hW_ωμ⟩ := KP.kprod_exists_l hKP ω μ
  have hAseq_Y := subδθ _ (v_subset_mem_l I rδ (ZF.v_product_mem_l I hZF rδ regδ.isLimitOrdinal
    (ZF.v_ordinal_mem_l I hZF rδ wδ) (ZF.v_ordinal_mem_l I hZF rδ μδ) hW_ωμ) fun p hp => by
      obtain ⟨i, κ', hcode⟩ := fa_seq.1.1 p hp
      exact (hW_ωμ p).mpr ⟨i, fa_seq.input_mem_of_pairMember ⟨p, hcode, hp⟩,
        κ', fa_seq.output_mem_of_pairMember ⟨p, hcode, hp⟩, hcode⟩)
  have hμ_Y := subδθ _ (ZF.v_ordinal_mem_l I hZF rδ μδ)
  have hδ_Y := ZF.v_ordinal_mem_l I hZF rθ δθ
  have hVδ_Y := ZF.v_mem_l I hZF rδ rθ δθ
  let t₀ : Fin 8 → M.Domain := ![a₀, δ, Vδ, Γ̃, Ỹ, F̃, Ũp, Ũn]
  have ht₀ (k : Fin 8) : M.mem (t₀ k) Yθ := by
    fin_cases k
    · exact ha₀_Y
    · exact hδ_Y
    · exact hVδ_Y
    · exact subδθ _ in_Vδ.1
    · exact subδθ _ in_Vδ.2.1
    · exact subδθ _ in_Vδ.2.2.1
    · exact subδθ _ in_Vδ.2.2.2.1
    · exact subδθ _ in_Vδ.2.2.2.2
  haveₛ⟨cY, SY, srcY, certY, c₁, X₁, R₁, π₁, src₁, cert₁, tr₁, cnt₁, map₁,
    w₁, A₁, μ₁, o₁, κ₁, _, P₁, V₁, r₁, ew₁, _, _, hw₁, _, seq₁, fa₁, eμ₁, eo₁, first₁,
    eκ₁, prod₁, rp₁, pre_t, G₁, gen₁⟩ :=
    wd_initial_rank_l hZFC hw bin_zero rθ wθ regθ strθ seq fa_seq empty_o first
      hAseq_Y hμ_Y hb₀_Y t₀ ht₀
  let NY := smdl_structure_l I (R := SY) srcY.1.2.1
  let hNY := ZFC.models_zf_l (certY.native_l I hZF hw)
  let N₁ := smdl_structure_l I (R := R₁) src₁.1.2.1
  let hN₁ := ZFC.models_zf_l (cert₁.native_l I hZF hw)
  haveₛ⟨p_t, hp_t⟩ := Classical.axiomOfChoice pre_t
  let a₀_1 := p_t 0; let δ_1 := p_t 1; let Vδ_1 := p_t 2
  let Γ_1 := p_t 3; let Y_1 := p_t 4; let F_1 := p_t 5; let Up_1 := p_t 6; let Un_1 := p_t 7
  have naturals₁ := map₁.natural_l hZF hw tr₁ trθ src₁ srcY (ew₁ ▸ w₁.property)
  have fixed_a₀ := map₁.fixed_function_l hZF hw tr₁ trθ src₁ srcY
    (map₁.omega_l I hZF hw tr₁ trθ src₁ srcY (ew₁ ▸ w₁.property)) naturals₁
    (ew₁ ▸ w₁.property) a₀_1.property
    (by transferₛ from fa₀ via map₁ using [hN₁.1, hNY.1] reading fn0_sat_l)
    (fun _ v hv => naturals₁ v (by chaseₛ [fa₀]))
  have ea₀_1 : a₀_1.val = a₀ := map₁.1.1.1.2 _ _ _ (hp_t 0) fixed_a₀
  obtain ⟨e₁Y, elem₁Y, val₁Y⟩ := map₁.project_l I hZF hw src₁.1 srcY.1
  have prod₁Y : Fp_product_d hNY (e₁Y w₁) (e₁Y A₁) (e₁Y P₁) (e₁Y V₁) :=
    fp_product_image_l hN₁ hNY e₁Y elem₁Y prod₁
  have niY : Function.Injective (Subtype.val : NY.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have nfY := smem_full_l I srcY trθ
  have prod₁M : Fp_product_d hZF ω A_seq (e₁Y P₁).val (e₁Y V₁).val := by
    have pm := image_fp_product_l hNY hZF Subtype.val niY nfY (by transferₛ from hw₁ via elem₁Y reading Formula.satisfies_isOmega_iff) hw prod₁Y
    have ew₁Y : (e₁Y w₁).val = ω := map₁.1.1.1.2 _ _ _ (val₁Y w₁) ew₁
    have eA₁Y : (e₁Y A₁).val = A_seq := map₁.1.1.1.2 _ _ _ (val₁Y A₁) ‹Rd_entry_d A₁.val A_seq π₁›
    simpa only [ew₁Y, eA₁Y] using pm
  have eP₁Y : (e₁Y P₁).val = P_prod := hZF.1.eq_of_same_members _ _ fun p =>
    (prod₁M.conditions p).trans (prod.conditions p).symm
  have fcov₁Y : Ub_force_cover_d (e₁Y P₁).val (e₁Y V₁).val (e₁Y P₁).val ω Ỹ F̃ Ũp Ũn :=
    eP₁Y.symm ▸ (ub_force_cover_order_congr_l hZF uB_comp.pair (prod.order_l hZF)
      (eP₁Y ▸ prod₁M.order_l hZF) (fun _ _ => Iff.rfl)
      (fun p q _ _ => (prod.order p q).trans (eP₁Y ▸ prod₁M.order p q).symm)).mp uB_comp.force_cover
  have tp₁M : Ub_tree_pair_d hZF (e₁Y P₁).val (e₁Y V₁).val (e₁Y P₁).val ω Γ̃ Ỹ F̃ Ũp Ũn :=
    ⟨hw, prod₁M.order_l hZF, uB_comp.pair, uB_comp.space, uB_comp.tree_pos, uB_comp.tree_neg, fcov₁Y⟩
  have local_Y : Ub_tree_pair_d hNY (e₁Y P₁) (e₁Y V₁) (e₁Y P₁)
      ⟨ω, ZF.v_ordinal_mem_l I hZF rθ wθ⟩
      ⟨Γ̃, ht₀ 3⟩ ⟨Ỹ, ht₀ 4⟩ ⟨F̃, ht₀ 5⟩ ⟨Ũp, ht₀ 6⟩ ⟨Ũn, ht₀ 7⟩ :=
    tp₁M.pull_limit_smem_l hZF rθ regθ.isLimitOrdinal srcY hNY
  have local_1 : Ub_tree_pair_d hN₁ P₁ V₁ P₁ w₁ Γ_1 Y_1 F_1 Up_1 Un_1 := by
    transferₛ from local_Y via elem₁Y using [hN₁.1, hNY.1] reading ub_tree_pair_sat_l
  have wdδ_1 : Woodin_d (kp_pair_l (ZF.modelsKP hN₁)) δ_1 := by
    transferₛ from hδ via map₁ reading woodin_sat_l
  have rδ_1 : V_d (kp_pair_l (ZF.modelsKP hN₁)) δ_1 Vδ_1 := by
    transferₛ from rδ via map₁ reading v_sat_l
  have μδ_1 : N₁.mem μ₁ δ_1 := (map₁.member_l I hZF hw src₁ srcY eμ₁ (hp_t 1)).mpr μδ
  haveₛ⟨ȧ_1, ap_1⟩ := ap_name_exists_l hN₁ hw₁ fa₁ prod₁ rp₁ local_1
  haveₛ⟨σ_1, nkp_1⟩ := nkpair_l N₁ hN₁ P₁ ȧ_1 r₁
  let v₀ : Fin 10 → M.Domain := ![ω, A, B, S₁, a₀, β₀, W₀, Dc, Hc, Wc]
  haveₛ⟨o_m, empty_m, hm_ω⟩ := hw.1.1
  haveₛ⟨m_st, L_st, Z_st, _, T₀, α₀, V₀, d₀, S₀, P₀, b₀, R₀, π₀, test,
    _, _, _, hωP₀, hX₁P₀, subX₁, _, fixedX₁, fixedG₁, ptsX₁, _,
    C₀, Y₀_t, S₀_t, _, _, cc₀, yy₀, ss₀, _, _, _, _, _, F_run, _, _, run, _, r_row, _, ir_row,
    v_row, vr_row, _, ec_row, eX_row, eR_row, eA_row, eQ_row, eU_row, img_row, proj_row⟩ :=
    ab_test_run_l hZFC hw cert₁ src₁ tr₁ cnt₁ srcY rθ map₁ (ew₁ ▸ hw₁) (ew₁ ▸ seq₁) (ew₁ ▸ prod₁)
      gen₁ hm_ω lr_ad_m lr_ad_closed_l Fin.elim0 (fun k => k.elim0) v₀
  have pre_v₀ (k : Fin 10) : ∃ yk, Rd_entry_d yk (v₀ k) π₀ := by
    have h := test.params (Fin.natAdd 5 k); rw [Fin.addCases_right] at h; exact h
  haveₛ⟨y, hy⟩ := Classical.axiomOfChoice pre_v₀
  have cert_y : Dw_cert0_d θ_D y :=
    test.reflect_delta0_l hZF hw (dw_cert0_m θ_D) (dw_cert0_closed_l θ_D hc)
      (dw_cert0_delta_l θ_D) v₀ y hy cert0
  have ey0 : y 0 = ω := (omega0_iff_l hKPi hw).mp cert_y.1
  have ey4 : y 4 = a₀ := smap_fixed_real_l hZF hw test.transitive (v_transitive_l I test.rank)
    test.model test.target test.map hωP₀ fa₀ (hy 4)
  have reals_y2 : Rb_reals_d P₀ ω (y 2) := test.rb_reals_of_baire_l hZF hw hωP₀ hB (hy 2)
  have ey1 : ∀ r, M.mem r (y 1) ↔ M.mem r A ∧ M.mem r (y 2) :=
    test.subset_real_trace_l hZF hw hωP₀ subA reals_y2 (hy 1) (hy 2)
  have tc_y3 : Lar_tc_d (y 1) (y 2) (y 3) :=
    (lar_rf_seed0_iff_l hKP hw reals_y2 ⟨a₀, ey4 ▸ cert_y.2.2.2.1⟩ cert_y.2.2.1).mp (ey0 ▸ cert_y.2.1)
  have o_y5 : M.IsOrdinal (y 5) := cert_y.2.2.2.2.1
  have cnt_y5 : M.CardinalLessOrEqual I (y 5) ω :=
    ZF.subset_countable_l I hZF (test.transitive (y 5) (test.map.1.1.input_mem_of_pairMember (hy 5))) test.count
  have ja_y6 : Ja_value_d (y 3) (y 5) (y 6) :=
    (rc_value_sat_l hZF.1 ja_op_s (ja_env_l (y 3)) (y 5) (y 6)).mpr
      ⟨y 9, y 7, y 8, by balance [rc_matrix_anchor_sat_l] via [cert_y], cert_y.2.2.2.2.2.2.1,
        cert_y.2.2.2.2.2.2.2.2.2.2.1⟩
  haveₛ⟨B_lim, rb_lim, _, _, c_lim, X_lim, R_lim, _, _, A_lim, P_lim, V_lim, H₀,
    lim, gen_lim, same_lim, cnt_lim, q_lim, η_lim, map_qlim, map_ηlim, comp_lim,
    qA, qP, qV⟩ :=
    run.returned_limit_l hZF test hw hωP₀ srcY yy₀ ss₀ empty_m ir_row vr_row
      (eX_row ▸ fixedX₁) (eX_row ▸ ptsX₁) img_row
  have eqB : B_lim = y 2 := rb_reals_unique_l hZF.1 rb_lim reals_y2; subst B_lim
  let N_lim := smdl_structure_l I (R := R_lim) lim.target.1.2.1
  haveₛ⟨e_qlim, elem_qlim, val_qlim⟩ := (ec_row ▸ eX_row ▸ map_qlim).project_l I hZF hw src₁.1 lim.target.1
  let extra_lim : Fin 7 → N_lim.Domain :=
    ![e_qlim Γ_1, e_qlim Y_1, e_qlim F_1, e_qlim Up_1, e_qlim Un_1, e_qlim ȧ_1, e_qlim σ_1]
  have hZFC₁ := cert₁.native_l I hZF hw
  have in_Vδ_lim (k : Fin 7) : N_lim.mem (extra_lim k) (e_qlim Vδ_1) :=
    extra_in_vdelta_transfer_l hZF hw src₁ srcY hN₁ hZFC₁ map₁ hw₁
      (hp_t 2) (hp_t 3) (hp_t 4) (hp_t 5) (hp_t 6) (hp_t 7) in_Vδ
      wdδ_1 rδ_1 μδ_1 fa₁ prod₁ rp₁ ap_1 nkp_1 e_qlim elem_qlim k
  haveₛ⟨_, V_low, _, low_rk, low_mem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r₂, η₂, map_η₂, comp₂, cnt₂, cert₂, _, high_y5, e₂, elem₂, val₂, fix₂,
    prod₂, rp₂, fa₂, gen₂, keep₂⟩ :=
    ag_height_preserve_l hZFC hw lim.theory lim.target lim.transitive cnt_lim rθ srcY map_ηlim
      (by transferₛ from hw₁ via elem_qlim reading Formula.satisfies_isOmega_iff)
      (by transferₛ from wdδ_1 via elem_qlim reading woodin_sat_l)
      (by transferₛ from rδ_1 via elem_qlim reading v_sat_l)
      ((em_member_l e_qlim elem_qlim μ₁ δ_1).mp μδ_1)
      (by transferₛ from fa₁ via elem_qlim reading Formula.satisfies_isFunctionFromTo_iff)
      (qP_align_l val_qlim qA qP qV prod₁ elem_qlim)
      (by transferₛ from rp₁ via elem_qlim reading rp_name_sat_l)
      extra_lim in_Vδ_lim gen_lim o_y5 cnt_y5
  let N₂ := smdl_structure_l I (R := r₂.W) r₂.target.1.2.1
  let hN₂ := r₂.native
  let w₂ := e₂ (e_qlim w₁); let P₂ := e₂ (e_qlim P₁); let V₂ := e₂ (e_qlim V₁)
  let r_nm₂ := e₂ (e_qlim r₁); let o₂ := e₂ (e_qlim o₁); let a₀_2 := e₂ (e_qlim a₀_1)
  let Γ₂ := e₂ (extra_lim 0); let Y₂ := e₂ (extra_lim 1); let F₂ := e₂ (extra_lim 2)
  let Up₂ := e₂ (extra_lim 3); let Un₂ := e₂ (extra_lim 4)
  let ȧ₂ := e₂ (extra_lim 5); let σ₂ := e₂ (extra_lim 6)
  have elem₁₂ : Pe_d (e₂ ∘ e_qlim) := elem₂.comp elem_qlim
  have hw₂ : N₂.IsOmega w₂ := by transferₛ from hw₁ via elem₁₂ reading Formula.satisfies_isOmega_iff
  have local₂ : Ub_tree_pair_d hN₂ P₂ V₂ P₂ w₂ Γ₂ Y₂ F₂ Up₂ Un₂ := by
    transferₛ from local_1 via elem₁₂ using [hN₁.1, hN₂.1] reading ub_tree_pair_sat_l
  have ap₂ : Ap_name_d w₂ P₂ V₂ r_nm₂ Y₂ F₂ Up₂ ȧ₂ := by
    transferₛ from ap_1 via elem₁₂ using [hN₁.1, hN₂.1] reading ap_name_sat_l
  have nkp₂ : Nkpair_d N₂ P₂ ȧ₂ r_nm₂ σ₂ := by
    transferₛ from nkp_1 via elem₁₂ using [hN₁.1, hN₂.1] reading nkpair_sat_l
  have ⟨rpl₂, _, sym₂⟩ := Rp_lar_pair_d.of_ap_name_l hN₂ hw₂ prod₂ rp₂ ap₂ nkp₂
  let H₂ : N₂.Domain → Prop := fun q => M.mem q.val H₀
  have g₂ : Generic_d N₂ P₂ V₂ P₂ H₂ :=
    ((r₂.target.generic_code_l I hZF.1 r₂.transitive (ZF.modelsKP hN₂) P₂ V₂ P₂ H₀).mp gen₂).2
  let E₂ := extension_l N₂ hN₂ P₂ V₂ P₂ H₂
  have hE₂ : E₂.Models ZF := preserves_zf_l (prod₂.order_l hN₂) hN₂ g₂
  obtainₛ q_inh from g₂.inhabited
  haveₛ⟨k₂, chk_k₂, _, _⟩ := check_map_l (prod₂.order_l hN₂) hN₂ g₂ hq_inh
  have ground₂ (x : N₂.Domain) := (gval_check_map_l (prod₂.order_l hN₂) hN₂ g₂ hq_inh k₂ chk_k₂ x (k₂ x)).mpr rfl
  haveₛ⟨f_bg, fi, ff, fixed_bg⟩ := bg_extension_l hZF r₂.target r₂.transitive hN₂ (prod₂.order_l hN₂) gen₂
  haveₛ⟨Z₂, val_r₂, _⟩ := rp₂.value_l hN₂ hw₂ fa₂ prod₂ g₂
  haveₛ⟨A₂_star, val_ȧ₂, _⟩ := ap₂.value_l hN₂ (prod₂.order_l hN₂) g₂ Z₂ val_r₂
  haveₛ⟨K₂, val_σ₂, kpair_K₂⟩ := nkpair_val_l hN₂ (prod₂.order_l hN₂) g₂ nkp₂ val_ȧ₂ val_r₂
  have fZ₂ : f_bg Z₂ = y 2 := hZF.1.eq_of_same_members _ _ (fun r =>
    (rp₂.background_image_l hZF r₂.target r₂.transitive hN₂ hw₂ fa₂ prod₂ gen₂ val_r₂ f_bg fi ff fixed_bg r).trans
      ((keep₂ r).symm.trans (same_lim r)))
  have fA₂ : f_bg A₂_star = y 1 := hZF.1.eq_of_same_members _ _ fun r =>
    (ap_background_image_l hZF hw r₂.target r₂.transitive srcY trθ hN₂ map_η₂
      (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem)
      uB_comp local₂ ap₂ g₂ k₂ ground₂ f_bg fi ff fixed_bg val_r₂ val_ȧ₂ fZ₂ r).trans (ey1 r).symm
  have subA₂ : E₂.MemberSubset A₂_star Z₂ :=
    (image_subset_iff_l f_bg fi ff).mp (fA₂.symm ▸ fZ₂.symm ▸ cert_y.2.2.1)
  haveₛ⟨S₂_star, tc_S₂⟩ := lar_tc_exists_l hE₂ subA₂
  have fS₂ : f_bg S₂_star = y 3 :=
    lar_tc_unique_l hZF.1 (fA₂ ▸ fZ₂ ▸ lar_tc_image_l hE₂.1 hZF.1 f_bg fi ff tc_S₂) tc_y3
  let β_N₂ : N₂.Domain := ⟨y 5, high_y5⟩; let β̃₀ : E₂.Domain := k₂ β_N₂
  have fβ̃ : f_bg β̃₀ = y 5 := fixed_bg β_N₂ β̃₀ (ground₂ β_N₂)
  have oβ̃ : E₂.IsOrdinal β̃₀ :=
    (image_ordinal_kp_iff_l f_bg fi ff (ZF.modelsKP hE₂) hKP).mpr (fβ̃.symm ▸ o_y5)
  haveₛ⟨W_E, ja_WE⟩ := ja_value_exists_l S₂_star (ZF.models_kpi_l hE₂) β̃₀
  have la_WE : La_d S₂_star W_E := la_layer_l S₂_star (ZF.models_kpi_l hE₂) ⟨oβ̃, ja_WE⟩
  have fW_E : f_bg W_E = y 6 :=
    ja_value_unique_l (y 3) hKPi (fS₂ ▸ fβ̃ ▸ ja_value_image_l f_bg fi ff ja_WE) ja_y6
  have ea₀_2 : a₀_2.val = a₀ :=
    (smap_fixed_real_l hZF hw r₂.transitive trθ r₂.target srcY map_η₂ w₂.property fa₀
      (comp₂_entry_l comp_lim comp₂ (hp_t 0) val_qlim val₂))
  have fa₀_bg : f_bg (k₂ a₀_2) = y 4 := (fixed_bg a₀_2 (k₂ a₀_2) (ground₂ a₀_2)).trans (ea₀_2.trans ey4.symm)
  have ha₀_Z₂ : E₂.mem (k₂ a₀_2) Z₂ :=
    (image_member_l f_bg fi ff).mp (fa₀_bg.symm ▸ fZ₂.symm ▸ cert_y.2.2.2.1)
  have cov_E₂ : Dm_lar_pair_cov_d θ_D K₂ (k₂ a₀_2) := by
    refine ⟨A₂_star, Z₂, kpair_K₂, subA₂, ha₀_Z₂, fun y_E hy_E => ?_⟩
    have hx_y2 : M.mem (f_bg y_E) (y 2) := fZ₂ ▸ (image_member_l f_bg fi ff).mpr hy_E
    haveₛ⟨Q₀, Q₀_y6, tr_Q₀, y1_Q₀, y2_Q₀, disj_Q₀⟩ := cert_y.2.2.2.2.2.2.2.2.2.2.2.2 (f_bg y_E) hx_y2
    obtain ⟨Q_E, QE_WE, fQE⟩ := (ff W_E Q₀).mp (fW_E.symm ▸ Q₀_y6)
    have la_QE : La_d S₂_star Q_E := la_transitive_l S₂_star (ZF.models_kpi_l hE₂) tc_S₂.1 la_WE QE_WE
    have tr_QE : E₂.TransitiveSet Q_E := image_transitive_reflect_l f_bg fi ff (fQE.symm ▸ tr_Q₀)
    have A_QE : E₂.mem A₂_star Q_E := (image_member_l f_bg fi ff).mp (fA₂.symm ▸ fQE.symm ▸ y1_Q₀)
    have Z_QE : E₂.mem Z₂ Q_E := (image_member_l f_bg fi ff).mp (fZ₂.symm ▸ fQE.symm ▸ y2_Q₀)
    have hn₀ : Nonempty {z // M.mem z Q₀} := ⟨⟨y 2, y2_Q₀⟩⟩
    rcases disj_Q₀ with h_pos | h_neg
    · have st₀ : St_d Q₀ (θ_D true) ![y 1, y 2, y 4, f_bg y_E] :=
        (st_rel_to_st_l hZF.1 hn₀ (θ_D true) (hc true) _).mp h_pos
      have st_E : St_d Q_E (θ_D true) ![A₂_star, Z₂, k₂ a₀_2, y_E] :=
        (st_image_l f_bg fi ff Q_E (θ_D true) (hc true) ![A₂_star, Z₂, k₂ a₀_2, y_E]).mpr
          (by simpa only [fQE, Matrix.cons_val_zero, Matrix.cons_val_one, fA₂, fZ₂, fa₀_bg] using st₀)
      exact Or.inl ⟨fun i => by fin_cases i <;> assumption, subA₂, S₂_star, tc_S₂, Q_E, tr_QE, la_QE, A_QE, Z_QE, st_E⟩
    · have st₀ : St_d Q₀ (θ_D false) ![y 1, y 2, y 4, f_bg y_E] :=
        (st_rel_to_st_l hZF.1 hn₀ (θ_D false) (hc false) _).mp h_neg
      have st_E : St_d Q_E (θ_D false) ![A₂_star, Z₂, k₂ a₀_2, y_E] :=
        (st_image_l f_bg fi ff Q_E (θ_D false) (hc false) ![A₂_star, Z₂, k₂ a₀_2, y_E]).mpr
          (by simpa only [fQE, Matrix.cons_val_zero, Matrix.cons_val_one, fA₂, fZ₂, fa₀_bg] using st₀)
      exact Or.inr ⟨fun i => by fin_cases i <;> assumption, subA₂, S₂_star, tc_S₂, Q_E, tr_QE, la_QE, A_QE, Z_QE, st_E⟩
  have eo₂ : ∀ z, ¬ N₂.mem z o₂ := by transferₛ from eo₁ via elem₁₂ reading Formula.satisfies_isEmpty_iff
  have ho₂_P : N₂.mem o₂ P₂ := (prod₂.empty_top_l hN₂ hw₂ eo₂).1
  haveₛ⟨sa₂, chk_sa₂, _, _⟩ := zf_check_l N₂ hN₂ ho₂_P a₀_2
  have ho₂_G : H₂ o₂ := (product_empty_top_mem_l hN₂ hw₂ prod₂ eo₂ g₂).2
  have val_sa₂ : Qval_d N₂ P₂ V₂ P₂ H₂ sa₂ (k₂ a₀_2) :=
    check_qval_of_ground_l (prod₂.order_l hN₂) hN₂ g₂ ho₂_G chk_sa₂ (ground₂ a₀_2)
  have forced_N₂ := (prod₂.top_truth_l hN₂ hw₂ fa₂ eo₂ g₂
    (dm_lar_pair_cov_m θ_D) (dm_lar_pair_cov_closed_l (hc true) (hc false))
    ⟨![σ₂, sa₂], fun _ => σ₂⟩ (fun i => by fin_cases i; exact Or.inl sym₂; exact Or.inr ⟨a₀_2, chk_sa₂⟩)
    ⟨![K₂, k₂ a₀_2], fun _ => K₂⟩ (fun i => by fin_cases i; exact val_σ₂; exact val_sa₂)).mpr
    ((dm_lar_pair_cov_sat_l (ZF.modelsKP hE₂) (hc true) (hc false) _).mpr cov_E₂)
  exact ⟨cY, SY, srcY, certY, push_cov_force_along_return_l hZFC hc hw hB subA rθ regθ.isLimitOrdinal
    prod uB_comp srcY certY r₂.target cert₂ map_η₂
    (comp₂_entry_l comp_lim comp₂ ew₁ val_qlim val₂)
    (comp₂_entry_l comp_lim comp₂ ‹Rd_entry_d A₁.val A_seq π₁› val_qlim val₂)
    (comp₂_entry_l comp_lim comp₂ eμ₁ val_qlim val₂)
    (comp₂_entry_l comp_lim comp₂ eo₁ val_qlim val₂)
    (comp₂_entry_l comp_lim comp₂ eκ₁ val_qlim val₂)
    (comp₂_entry_l comp_lim comp₂ (hp_t 0) val_qlim val₂)
    (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem).1
    (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem).2.1
    (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem).2.2.1
    (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem).2.2.2.1
    (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem).2.2.2.2
    (by transferₛ from seq₁ via elem₁₂ reading wd_sequence_sat_l)
    fa₂ prod₂ (by transferₛ from fa₀ via elem₁₂ using [hN₁.1, hN₂.1] reading fn0_sat_l)
    eo₂ (by transferₛ from first₁ via elem₁₂ using [hN₁.1, hN₂.1] reading entry_sat_l)
    local₂ rp₂ ap₂ nkp₂ chk_sa₂ forced_N₂⟩

end YesMetaZFC.SetTheory.LargeCardinal
```

### 9.3 `Determinacy/UbEnvelope.lean` — 闭集截断字面保测度池 `rq_follows_tree_cut_l`、`wd1_game_quantifier_ub_l` 与 Phase 2 `ub_envelope_ad_l` / `ub_escaping_real_l`（零 `sorry`！）

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Stationary
universe u
variable {M : Structure.{u}}

/-- 双有界延迟核验的有限策略服从谓词（纯 `IsDelta0`：仅当历史长度 `m ∈ n` 且历史编码 `i = E(y ↾ m) ∈ n` 双双进入深度 `n` 前缀定义域时才核验 `g_σ(i) = y(m)`，零 `↾ₘ` 伪语法且防止深度 `n` 处编码越界误杀！）。 -/
set_predicate Rq_follows_prefix0_d / rq_follows_prefix0_m (b : Bool) (ω V E n g_σ y) in M :=
  ⟪∀ m ∈ n, Gs_turn_d[b] (V, m) → ∀ s, Fn0_d(m, ω, s) → s ⊆ y →
    ∀ i ∈ n, rd_entry0_sat_l(s, i, E) → ∀ a ∈ ω, rd_entry0_sat_l(m, a, y) → rd_entry0_sat_l(i, a, g_σ)⟫

/-- 核心引理（闭集截断字面保持无索引测度池 `U_t` + `ultra.2.1 E eU` 3 行排除空纤维 + 双有界延迟核验 `Rq_follows_prefix0_d`）：0 行修改 `Demand/`！ -/
theoremₛ rq_follows_tree_cut_l (CM : M.Models ZFC) (b : Bool)
    {ω J V F_ω E H₂ Y₂ F₂ D U_t χ : M.Domain}
    (hw : M.IsOmega ω)
    (digits : Npair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω J)
    (fω : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω F_ω)
    (num : Gs_number_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω F_ω E)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Y₂ ω H₂)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Y₂ F₂)
    (tree : Tree_d F₂ D) (pool : Rq_complete_pool_d ω H₂ χ U_t)
    (truth : ∀ r, Fn0_d ω ω r →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Y₂ F₂ D r ↔
       Td_measured_projection_d ω H₂ Y₂ D U_t r)) :
    ∃ D_cut, Tree_d F₂ D_cut ∧
      (∀ w, Fn0_d ω ω w →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Y₂ F₂ D_cut w ↔
         Td_measured_projection_d ω H₂ Y₂ D_cut U_t w)) ∧
      ∀ u x g_σ y w r, Fn0_d ω ω x → Fn0_d ω ω g_σ → Fn0_d ω ω y →
        Rp_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) J x g_σ u →
        Rp_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) J u y w →
        Rp_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) J x y r →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Y₂ F₂ D_cut w ↔
          (∀ n, M.mem n ω → Rq_follows_prefix0_d b ω V E n g_σ y) ∧
          Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Y₂ F₂ D r) := by
  let Z := ZFC.models_zf_l CM; let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ D_cut, hcut := ⟪q ∈ F₂ | Rq_cut_node_d[b] (ω, J, V, E, H₂, Y₂, D, q)⟫
  have tree_cut : Tree_d F₂ D_cut := rq_cut_node_tree_l Z hw digits pair words tree hcut
  refine ⟨D_cut, tree_cut, fun w fw => ?_, fun u x g_σ y w r fx fg fy hux huy hxy =>
    rq_cut_branch_iff_l Z hw digits fω num pair words tree hcut fx fg fy hux huy hxy⟩
  haveₛ⟨u, x, g_σ, y, r, fx, fg, fy, fr, hux, huy, hxy⟩ := rp_triple_split_l I Z digits hw fw
  have br_iff := rq_cut_branch_iff_l Z hw digits fω num pair words tree hcut fx fg fy hux huy hxy
  by_cases hfol : ∀ n, M.mem n ω → Rq_follows_prefix0_d b ω V E n g_σ y
  · have sec_eq : ∀ N n, M.mem n ω → ∀ E_sec,
        Td_section_test_d ω H₂ Y₂ D_cut w N n E_sec ↔ Td_section_test_d ω H₂ Y₂ D r N n E_sec :=
      fun N n hn E_sec => rq_cut_section_eq_of_follows_l Z hw digits pair hcut fx fg fy hux huy hxy (hfol n hn)
    have meas_eq : Td_measured_projection_d ω H₂ Y₂ D_cut U_t w ↔ Td_measured_projection_d ω H₂ Y₂ D U_t r :=
      exists_congr fun N => and_congr_right fun _ => and_congr
        (forall₂_congr fun n hn => exists_congr (sec_eq N n hn)) Iff.rfl
    exact (br_iff.trans (and_iff_right hfol)).trans ((truth r fr).trans meas_eq.symm)
  · push_neg at hfol
    obtain ⟨n₀, hn₀, nfol⟩ := hfol
    refine iff_of_false (fun hbr => nfol ((br_iff.mp hbr).1 n₀ hn₀)) ?_
    rintro ⟨N, fN, sections, _, _⟩
    haveₛ⟨E_sec, U, X, wn, nU, eU, _, fwn, sub_w, secE⟩ := sections n₀ hn₀
    have ⟨_, _, _, _, ultra, _⟩ := pool U (fN.bound_l nU).2
    haveₛ⟨v, vE⟩ := ultra.2.1 E_sec eU
    exact nfol (rq_cut_section_implies_follows_l Z hw digits pair hcut fx fg fy hux huy hxy hn₀ fwn sub_w
      ((secE v).mp vE).2)

/-- 定理 3.1'（泛 Baire 包络内模型决定性 —— 零可测基数、真类 Woodin 版）：L(ℝ, Γ^∞) ⊨ ZF + AD！ -/
theoremₛ ub_proper_envelope_ad_l (hZFC : M.Models ZFC)
    {ω B τB Γ_set S_∞ : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (htop : Ds_baire_top_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B τB)
    (hΓ : ∀ A, M.mem A Γ_set ↔ M.MemberSubset A B ∧ Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A)
    (tc_∞ : Pointclass_tc_d Γ_set B S_∞)
    (sealing : ∀ D, M.MemberSubset D B → La_d S_∞ D → M.mem D Γ_set)
    (proper : Wd_proper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))) :
    (la_model_l S_∞ (ZF.models_kpi_l (ZFC.models_zf_l hZFC))).Models ZF ∧
    (la_model_l S_∞ (ZF.models_kpi_l (ZFC.models_zf_l hZFC))).SatisfiesSentence Axioms.ad_axiom := by
  let hZF := ZFC.models_zf_l hZFC
  refine ⟨la_model_zf_l S_∞ hZF tc_∞.transitive, ?_⟩
  exact pointclass_envelope_ad_l hZF hw hB (fun A hA => (hΓ A).mp hA |>.1) tc_∞ sealing
    (fun D hD => wd_proper_ub_lar_ad_l hZFC hw proper hB htop ((hΓ D).mp hD).2)

/-- 定理 4.2(♣)（逃逸一切 OD^{L(A, ℝ)} 的实数存在性定理）：`ub_escaping_real_l`！ -/
theoremₛ ub_escaping_real_l (hZFC : M.Models ZFC)
    {ω B τB Γ_set S_∞ : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (htop : Ds_baire_top_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B τB)
    (hΓ : ∀ A, M.mem A Γ_set ↔ M.MemberSubset A B ∧ Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A)
    (tc_∞ : Pointclass_tc_d Γ_set B S_∞)
    (sealing : ∀ D, M.MemberSubset D B → La_d S_∞ D → M.mem D Γ_set)
    (proper : Wd_proper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))) :
    ∃ x₀, M.mem x₀ B ∧
      ∀ A, M.MemberSubset A B → Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A →
        ∀ x_L : (lar_model_l (ZFC.models_zf_l hZFC) A).Domain, x_L.val = x₀ →
          ¬ Od_d (M := lar_model_l (ZFC.models_zf_l hZFC) A) x_L := by
  let hZF := ZFC.models_zf_l hZFC
  have ⟨_, ad_∞⟩ := ub_proper_envelope_ad_l hZFC hw hB htop hΓ tc_∞ sealing proper
  haveₛ⟨x₀, hx₀, esc⟩ := pointclass_escaping_real_l hZF hw hB
    (fun A hA => (hΓ A).mp hA |>.1) tc_∞ sealing ad_∞
  exact ⟨x₀, hx₀, fun A subA uBA x_L hx_val hod => esc A ((hΓ A).mpr ⟨subA, uBA⟩) x_L hx_val hod⟩

end YesMetaZFC.SetTheory.LargeCardinal
```

---

## Phase 2–4 核心定理零 `sorry` 战术代码库（无 Pass Martin–Monk 三歧律、4 行秩鸽笼 `VopenkaBounded`、零 `Acc` 测度池迹限制与 $\omega^\omega$-倍层不变性）

### P2.1 `Descriptive/Game/LipschitzReduction.lean` — 无 Pass 半线性四路三歧律 `lip_slo_trichotomy_l`（16 行纯 `ZF + AD`，零 `sorry`！）

```lean
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 无 pass Lipschitz 半线性严格序：`A <_{sl} C`（每次严格下降自动迫使两侧均为先手 +1 位严格收缩归约！）。 -/
noncomputable def Lip_slo_d (hZF : M.Models ZF) (ω B A C : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP hZF)
  ∃ Bc, (∀ x, M.mem x Bc ↔ M.mem x B ∧ ¬ M.mem x C) ∧
    Lip_red_d I ω B A C ∧ Lip_red_d I ω B A Bc ∧ ¬ Lip_red_d I ω B C A

theoremₛ lip_slo_trichotomy_l (hZF : M.Models ZF) {ω B A C Ba Bc : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B)
    (had : AD_d (kp_pair_l (ZF.modelsKP hZF)))
    (subA : M.MemberSubset A B) (subC : M.MemberSubset C B)
    (hBa : ∀ x, M.mem x Ba ↔ M.mem x B ∧ ¬ M.mem x A)
    (hBc : ∀ x, M.mem x Bc ↔ M.mem x B ∧ ¬ M.mem x C) :
    Lip_slo_d hZF ω B A C ∨ Lip_slo_d hZF ω B C A ∨
    (Lip_red_d (kp_pair_l (ZF.modelsKP hZF)) ω B A C ∧
     Lip_red_d (kp_pair_l (ZF.modelsKP hZF)) ω B C A) ∨
    (Lip_red_d (kp_pair_l (ZF.modelsKP hZF)) ω B A Bc ∧
     Lip_red_d (kp_pair_l (ZF.modelsKP hZF)) ω B Bc A) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have subBc : M.MemberSubset Bc B := fun x hx => ((hBc x).mp hx).1
  have hCC : ∀ x, M.mem x C ↔ M.mem x B ∧ ¬ M.mem x Bc := fun x =>
    ⟨fun hc => ⟨subC x hc, fun hnc => ((hBc x).mp hnc).2 hc⟩,
     fun ⟨hb, hnn⟩ => Classical.byContradiction fun hnc => hnn ((hBc x).mpr ⟨hb, hnc⟩)⟩
  have d₁ : Lip_red_d I ω B A C ∨ Lip_red_d I ω B Bc A :=
    lip_dichotomy_l hZF hw hB had subA subC hBc
  have d₂ : Lip_red_d I ω B A Bc ∨ Lip_red_d I ω B C A :=
    lip_dichotomy_l hZF hw hB had subA subBc hCC
  by_cases eq₁ : Lip_red_d I ω B A C ∧ Lip_red_d I ω B C A
  · exact Or.inr (Or.inr (Or.inl eq₁))
  · by_cases eq₂ : Lip_red_d I ω B A Bc ∧ Lip_red_d I ω B Bc A
    · exact Or.inr (Or.inr (Or.inr eq₂))
    · by_cases hAC : Lip_red_d I ω B A C
      · have nCA : ¬ Lip_red_d I ω B C A := fun hCA => eq₁ ⟨hAC, hCA⟩
        exact Or.inl ⟨Bc, hBc, hAC, d₂.resolve_right nCA, nCA⟩
      · have hBcA : Lip_red_d I ω B Bc A := d₁.resolve_left hAC
        have nABc : ¬ Lip_red_d I ω B A Bc := fun hABc => eq₂ ⟨hABc, hBcA⟩
        exact Or.inr (Or.inl ⟨Ba, hBa, d₂.resolve_left nABc,
          (lip_red_compl_swap_l hZF subC subA hBa hBc).mp hBcA, hAC⟩)

end YesMetaZFC.SetTheory.Descriptive
```

### P4.1 `InnerModel/HOD/VopenkaBounded.lean` — 同半线性秩比较 `lip_same_rank_le_l` 与 4 行秩纤维鸽笼上界 `lar_hod_no_measurable_above_theta_l`（零 `sorry`！）

```lean
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project SetTheory Descriptive LargeCardinal
universe u

section VopenkaThetaBound
variable {M : Structure.{u}}

set_predicate Lip_le_d / lip_le_m (ω B U Y) in M using (hZF : M.Models ZF), hZF.1, (kp_pair_l (ZF.modelsKP hZF)) :=
  ⟪lip_red_sat_l(ω, B, U, Y) ∨ lip_red_comp_sat_l(ω, B, U, Y)⟫

set_predicate Lip_lt_d / lip_lt_m (ω B U Y) in M using (hZF : M.Models ZF), hZF.1, (kp_pair_l (ZF.modelsKP hZF)) :=
  ⟪Lip_le_d(ω, B, U, Y) ∧ ¬ Lip_le_d(ω, B, Y, U)⟫

/-- 无 pass 1-Lipschitz 下，同半线性秩必有 U ≼ Y（仅消费全序性与秩严格单调，彻底消除连续策略码复合！）。 -/
theoremₛ lip_same_rank_le_l {D : Structure.{u}} (ZD : D.Models ZF)
    {ω B P R ξ₀ F U Y : D.Domain}
    (hw : D.IsOmega ω) (ba : Baire_d (kp_pair_l (ZF.modelsKP ZD)) ω B)
    (ad : AD_d (kp_pair_l (ZF.modelsKP ZD)))
    (pow : D.IsPowerSetOf P B)
    (rel : ∀ A C, Rd_entry_d A C R ↔ D.mem A P ∧ D.mem C P ∧ Lip_lt_d ZD ω B A C)
    (wr : Wr_d (kp_pair_l (ZF.modelsKP ZD)) P R F)
    (hU : D.mem U P) (hY : D.mem Y P)
    (rU : D.PairMember (kp_pair_l (ZF.modelsKP ZD)) U ξ₀ F)
    (rY : D.PairMember (kp_pair_l (ZF.modelsKP ZD)) Y ξ₀ F) :
    Lip_le_d ZD ω B U Y := by
  apply Classical.byContradiction
  intro nUY
  have tot : Lip_le_d ZD ω B U Y ∨ Lip_le_d ZD ω B Y U :=
    (lip_dichotomy_l ZD hw ba ad ((pow U).mp hU) ((pow Y).mp hY)).imp Or.inl Or.inr
  have ltYU : Rd_entry_d Y U R := (rel Y U).mpr ⟨hY, hU, tot.resolve_left nUY, nUY⟩
  exact KP.mem_irrefl_d (ZF.modelsKP ZD) ξ₀ (((wr.2.2 U ξ₀ rU).2 ξ₀).mpr ⟨Y, ξ₀, hY, ltYU, rY, Or.inl rfl⟩)

set_predicate Vp_min_rank_entry_d / vp_min_rank_entry_m (λ₀ π F α ξ) in D
    using (ZD : D.Models ZF), ZD.1, (kp_pair_l (ZF.modelsKP ZD)) :=
  ⟪α ∈ λ₀ ∧ KP.ord0_sat_l(ξ) ∧
    (∃ ω B Z₀ S₀ C W, Formula.satisfies_isOmega_iff(ω) ∧ baire_sat_l(ω, B) ∧
      Vp_min_seed_d(S₀) ∧ vp_seed_gen_sat_l(Z₀, B, S₀) ∧
      vp_can_pull_sat_l(ω, B, Z₀, π, α, W) ∧
      Formula.satisfies_orderedPairMem_iff(W, ξ, F)) ∧
    (∀ η ∈ ξ, ¬ ∃ ω B Z₀ S₀ W, Formula.satisfies_isOmega_iff(ω) ∧ baire_sat_l(ω, B) ∧
      Vp_min_seed_d(S₀) ∧ vp_seed_gen_sat_l(Z₀, B, S₀) ∧
      vp_can_pull_sat_l(ω, B, Z₀, π, α, W) ∧
      Formula.satisfies_orderedPairMem_iff(W, η, F))⟫

/-- 定理 M4-3（4 行秩纤维鸽笼闭合，同一模型 H_A 内锁死一切可测基数 ≤ Θ^D，零 H_{C'} 跃升！）： -/
theoremₛ lar_hod_no_measurable_above_theta_l (CM : M.Models ZFC)
    {ω B A S e θ : M.Domain}
    (hw : M.IsOmega ω)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω B)
    (sub : M.MemberSubset A B)
    (tc : Relative.Lar_tc_d A B S)
    (empty : ∀ x, ¬ M.mem x e)
    (ad : AD_d (kp_pair_l (ZF.modelsKP (Relative.la_model_zf_l S (ZFC.models_zf_l CM) tc.1))))
    (hθ : Relative.La_theta_d (ZFC.models_zf_l CM) ω B S θ) :
    let Z := ZFC.models_zf_l CM
    let ZD := Relative.la_model_zf_l S Z tc.1
    let eD : (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain :=
      ⟨e, Relative.la_ordinal_l S (ZF.models_kpi_l Z) tc.1 (Structure.IsOrdinal.of_no_members empty)⟩
    let H := hb_model_l ZD eD
    let CH := hb_model_zfc_l ZD eD
    let IH := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CH))
    let θH : H.Domain := ⟨⟨θ, Relative.la_ordinal_l S (ZF.models_kpi_l Z) tc.1 hθ.1⟩,
      ha_ordinal_l ZD false eD (Relative.la0_ordinal_inner_l Z tc.1 hθ.1)⟩
    ∀ (κH : H.Domain), H.mem θH κH → ¬ Measurable_d IH κH := by
  let Z := ZFC.models_zf_l CM; let hM := ZF.models_kpi_l Z
  let D := Relative.la_model_l S hM; let ZD := Relative.la_model_zf_l S Z tc.1
  let ID := kp_pair_l (ZF.modelsKP ZD)
  have heD_empty : ∀ x : D.Domain, ¬ D.mem x ⟨e, Relative.la_ordinal_l S hM tc.1 (Structure.IsOrdinal.of_no_members empty)⟩ :=
    fun x hx => empty x.val hx
  let eD : D.Domain := ⟨e, Relative.la_ordinal_l S hM tc.1 (Structure.IsOrdinal.of_no_members empty)⟩
  let H := hb_model_l ZD eD; let CH := hb_model_zfc_l ZD eD
  let ZH := ZFC.models_zf_l CH; let IH := kp_pair_l (ZF.modelsKP ZH)
  let ωD : D.Domain := ⟨ω, Relative.la_ordinal_l S hM tc.1 (hw.isOrdinal (ZF.modelsKP Z))⟩
  let BD : D.Domain := ⟨B, Relative.la_seed_l S hM B tc.2.2.1⟩
  let θD : D.Domain := ⟨θ, Relative.la_ordinal_l S hM tc.1 hθ.1⟩
  have oθD : D.IsOrdinal θD := Relative.la0_ordinal_inner_l Z tc.1 hθ.1
  let θH : H.Domain := ⟨θD, ha_ordinal_l ZD false eD oθD⟩
  have hwD : D.IsOmega ωD := Relative.la_omega_inner_l Z tc.1 hw
  have baD : Baire_d ID ωD BD := Relative.la_baire_inner_l Z tc.1 hw ba tc.2.2.1
  haveₛ⟨P, pow, R, rel, wfR, hSigma_ne⟩ := lip_lt_wf_of_ambient_zfc_l CM hw ba sub tc ad
  haveₛ⟨γ_rk, F, oγ, fF, ontoF, wrF⟩ := wr_exists_l ID ZD wfR
  haveₛ⟨λ₀, λ_star, π, X_A, oλ₀, oλs, hπ_od, hX_sub, hH_lx, hλs_card⟩ :=
    vopenka_min_cone_hod_lx_l ZD heD_empty hwD baD hSigma_ne
  have hrk_lt_θ (W ξ : D.Domain) (hWP : D.mem W P) (hWξ : D.PairMember ID W ξ F) : D.mem ξ θD :=
    lip_rank_below_theta_l ZD hwD baD ad hθ pow rel wrF hWP hWξ
  obtainₛ (point) ρD, fρD, specρ :=
    ⟪α ∈ λ₀ ↦ ξ ∈ θD | Vp_min_rank_entry_d(λ₀, π, F, α, ξ)⟫ using ID
  case value =>
    intro α hα
    obtain ⟨S₀, hS₀, Z₀, hZ₀⟩ := hSigma_ne
    haveₛ⟨W₀, hW₀, hpull₀⟩ := vp_can_pull_exists_l ZD hwD baD pow hπ_od hS₀ hZ₀ hα
    chaseₛ [fF] at W₀ as ⟨ξ_init, _, hWξ_init⟩
    have oξ_init : D.IsOrdinal ξ_init := (wrF.2.2 W₀ ξ_init hWξ_init).1
    let ψ : UnarySchema 3 := { code := closedₛ set! (ξ α π F)
      ⟪∃ ω B Z₀ S₀ W, Formula.satisfies_isOmega_iff(ω) ∧ baire_sat_l(ω, B) ∧
        Vp_min_seed_d(S₀) ∧ vp_seed_gen_sat_l(Z₀, B, S₀) ∧
        vp_can_pull_sat_l(ω, B, Z₀, π, α, W) ∧ Formula.satisfies_orderedPairMem_iff(W, ξ, F)⟫ }
    haveₛ⟨ξ, oξ, hξ_hit, hξ_min⟩ := ZF.ordinal_min_l ZD ψ envₛ[F, π, α] oξ_init (by
      simp only [ψ, schema_eval]; exact_pack ⟨ωD, BD, Z₀, S₀, W₀, hwD, baD, hS₀, hZ₀, hpull₀, hWξ_init⟩)
    simp only [ψ, schema_eval] at hξ_hit
    obtain ⟨ω', B', Z₁, S₁, W₁, hw', ba', hS₁, hZ₁, hpull₁, hW₁ξ⟩ := hξ_hit
    have eqω := hw'.eq_l ZD.1 hwD; subst ω'
    have eqB := ba'.eq_l ZD hwD baD; subst B'
    have hW₁P : D.mem W₁ P := (pow W₁).mpr (vp_can_pull_subset_l hpull₁)
    refine ⟨ξ, hrk_lt_θ W₁ ξ hW₁P hW₁ξ, ⟨hα, oξ, ⟨ωD, BD, Z₁, S₁, S₁, W₁, hwD, baD, hS₁, hZ₁, hpull₁, hW₁ξ⟩, ?_⟩, ?_⟩
    · intro η hηξ ⟨ω', B', Z₂, S₂, W₂, hw', ba', hS₂, hZ₂, hpull₂, hW₂η⟩
      refine hξ_min η hηξ ?_; simp only [ψ, schema_eval]
      exact_pack ⟨ω', B', Z₂, S₂, W₂, hw', ba', hS₂, hZ₂, hpull₂, hW₂η⟩
    · intro ξ' hξ'
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZD) oξ hξ'.2.1 with hEq | hlt | hgt
      · exact hEq
      · exact (hξ'.2.2.2 ξ hlt ⟨ωD, BD, Z₁, S₁, W₁, hwD, baD, hS₁, hZ₁, hpull₁, hW₁ξ⟩).elim
      · obtain ⟨ω', B', Z₂, S₂, _, W₂, hw', ba', hS₂, hZ₂, hpull₂, hW₂⟩ := hξ'.2.2.1
        exact (hξ_min ξ' hgt (by
          simp only [ψ, schema_eval]; exact_pack ⟨ω', B', Z₂, S₂, W₂, hw', ba', hS₂, hZ₂, hpull₂, hW₂⟩)).elim
  have hρ_hod : Hb_d eD ρD := by
    refine ha_of_members_l ZD (oa_bracket_l.mpr (ob_of_od_l ZD eD (vp_min_rank_od_l ZD oλ₀ hπ_od wrF specρ))) (fun p hp => ?_)
    haveₛ⟨α, ξ, hcode⟩ := fρD.1.1 p hp
    exact ha_kpair_code_l ZD false eD
      (ha_ordinal_l ZD false eD (oλ₀.mem (fρD.input_mem_of_pairMember ⟨p, hcode, hp⟩)))
      (ha_ordinal_l ZD false eD (oθD.mem (fρD.output_mem_of_pairMember ⟨p, hcode, hp⟩))) hcode
  let λ₀H : H.Domain := ⟨λ₀, ha_ordinal_l ZD false eD oλ₀⟩
  let λsH : H.Domain := ⟨λ_star, ha_ordinal_l ZD false eD oλs⟩
  let ρH : H.Domain := ⟨ρD, hρ_hod⟩
  haveₛ⟨κ₁, hκ₁⟩ := ZF.exists_hartogsNumber ZH IH θH
  have hθ_inf : H.IsInfiniteCardinal IH ⟨ωD, ha_ordinal_l ZD false eD (hwD.isOrdinal (ZF.modelsKP ZD))⟩ θH :=
    la_theta_infinite_in_hod_l ZD heD_empty hwD baD hθ
  have refute_ge (hsub : H.MemberSubset κ₁ λ₀H) : False := by
    have ⟨ξ₀H, _, F₀H, _, hF₀_eq, hotp⟩ :=
      hartogs_fiber_pigeonhole_l CH IH hθ_inf hκ₁ (ha_function_inner_l ZD false eD fρD) hsub
    obtain ⟨S_star, hS_star, Z_star, hZ_star⟩ := hSigma_ne
    obtain ⟨α₀H, hα₀F⟩ := hotp.nonempty_l ZH
    have hρ_α₀ : Vp_min_rank_entry_d ZD λ₀ π F α₀H.val ξ₀H.val :=
      ((specρ α₀H.val ξ₀H.val).mp ((hF₀_eq α₀H).mp hα₀F)).2
    obtain ⟨_, _, _, _, _, Y_star, hw_i, ba_i, _, _, hpull_i, hY_rk⟩ := hρ_α₀.2.2.1
    subst (hw_i.eq_l ZD.1 hwD) (ba_i.eq_l ZD hwD baD)
    have hY_P : D.mem Y_star P := (pow Y_star).mpr (vp_can_pull_subset_l hpull_i)
    have ⟨Φ, fΦ, ontoΦ⟩ := vp_four_tuple_decode_surj_l ZD hwD baD pow hπ_od
      hS_star hZ_star hY_P hα₀F (fun α hαF => by
        have hρα : Vp_min_rank_entry_d ZD λ₀ π F α ξ₀H.val :=
          ((specρ α ξ₀H.val).mp ((hF₀_eq ⟨α, ha_trans_l F₀H.property hαF⟩).mp hαF)).2
        obtain ⟨_, _, Z₀, S₀, _, W, hw', ba', hS₀, hZ₀, hpull, hW_rk⟩ := hρα.2.2.1
        subst (hw'.eq_l ZD.1 hwD) (ba'.eq_l ZD hwD baD)
        have hWP : D.mem W P := (pow W).mpr (vp_can_pull_subset_l hpull)
        exact ⟨Z₀, S₀, W, hS₀, hZ₀, hpull,
          vp_min_seed_comparable_l ZD hS₀ hZ₀ hS_star hZ_star,
          lip_same_rank_le_l ZD hwD baD ad pow rel wrF hWP hY_P hW_rk hY_rk⟩)
    have ⟨G_col, fG_col, ontoG_col⟩ := hotp.collapse_surj_in_outer_l ZD false eD
    have ⟨Ψ_all, fΨ_all, _⟩ := ZF.exists_compositionFunction ZD ID fΦ fG_col
    have hκ₁_in_θ : D.mem κ₁.val θD := hθ.surj_mem_l Z tc.1
      (ha_model_isOrdinal_l ZD false eD hκ₁.1) fΨ_all (ZF.surjective_comp_l ZD ID fΦ ontoΦ fG_col ontoG_col)
    have hθ_in_κ₁ : D.mem θD κ₁.val :=
      (hκ₁.2 θH oθD).mpr ⟨_, (ZF.exists_inclusionInjection ZH IH (fun _ h => h)).choose_spec⟩
    exact KP.mem_asymm_d (ZF.modelsKP ZD) κ₁.val θD hκ₁_in_θ hθ_in_κ₁
  have hλ₀_lt_κ₁ : H.mem λ₀H κ₁ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZH) (ha_model_isOrdinal_l ZD false eD oλ₀) hκ₁.1 with hEq | hlt | hgt
    · exact (refute_ge fun z hz => hEq ▸ hz).elim
    · exact hlt
    · exact (refute_ge ((ha_model_isOrdinal_l ZD false eD oλ₀).transitive κ₁ hgt)).elim
  have hλs_lt_κ₁ : H.mem λsH κ₁ := hλs_card CH IH (hκ₁.isCardinal ZH IH) hθ_inf hλ₀_lt_κ₁
  intro κH hθκ hmeas
  exact lx_no_measurable_above_l CH hH_lx hX_sub
    (hκ₁.le_card_l IH ZH hmeas.isCardinal_l hθκ λsH hλs_lt_κ₁) hmeas

end VopenkaThetaBound
end YesMetaZFC.SetTheory.InnerModel
```

### P4.2 `Descriptive/Scale/HomogeneousTrace.lean` & `InnerModel/Relative/RealCodeCondensation.lean` — 零 `Acc` 测度池向 `HOD` 截断定理 `od_measured_pool_hod_trace_l` 与 $\omega^\omega$-倍层不变性 `lar_level_wadge_invariant_l`（零 `sorry`！）

```lean
namespace YesMetaZFC.SetTheory.Descriptive.Scale
open Definitional.Project SetTheory InnerModel Descriptive LargeCardinal
universe u

section HodMeasurePoolTrace
variable {D : Structure.{u}}

/-- 序数字母表 P 上的任意内部有限序列 v : n → P（n ∈ ω，含非标准 n）均遗传属于 HOD[e]（内部 hw.induction）。 -/
theoremₛ hb_fseq_ordinal_l (ZD : D.Models ZF) {e ω P : D.Domain}
    (hw : D.IsOmega ω) (oP : D.IsOrdinal P) :
    ∀ n, D.mem n ω → ∀ v, Fn0_d n P v → Hb_d e v := by
  let ID := kp_pair_l (ZF.modelsKP ZD); let hKP := ZF.modelsKP ZD
  exact hw.induction (fun n => ∀ v, Fn0_d n P v → Hb_d e v) (by
    obtainₛ A, hA := ⟪n ∈ ω | ∀ v, Fn0_d(n, P, v) → ha_sat_l[false] (e, v)⟫
    exact ⟨A, hA⟩) (by
    intro z hz v fv
    have fn := fn0_function_l hKP fv
    exact ha_ordinal_l ZD false e (Structure.IsOrdinal.of_no_members fun p hp => by
      haveₛ⟨i, _, hpair⟩ := fn.1.1 p hp
      exact hz i (fn.input_mem_of_pairMember ⟨p, hpair, hp⟩))) (by
    intro n hn ih m succ v fv
    have fn := fn0_function_l hKP fv
    obtainₛ u, res := ⟪v ↾ n⟫ using ID
    have fu : D.IsSetFunctionFromTo ID u n P :=
      res.isSetFunctionFromTo fn (fun i hi => (succ i).mpr (Or.inl hi))
    have hu_hb : Hb_d e u := ih u (fn0_of_function_l hKP fu)
    chaseₛ [fn, succ.predecessor_mem] at n as ⟨a, haP, hna⟩
    obtain ⟨p₀, hp₀_code, hp₀_v⟩ := hna
    have hn_hb : Hb_d e n := ha_ordinal_l ZD false e ((hw.isOrdinal hKP).mem hn)
    have ha_hb : Hb_d e a := ha_ordinal_l ZD false e (oP.mem haP)
    haveₛ⟨s₁, hs₁_hb, hs₁⟩ := ha_pair_l ZD hn_hb hn_hb
    haveₛ⟨s₂, hs₂_hb, hs₂⟩ := ha_pair_l ZD hn_hb ha_hb
    haveₛ⟨pr, hpr_hb, hpr⟩ := ha_pair_l ZD hs₁_hb hs₂_hb
    have eq_pr : p₀ = pr := kpair_code_eq_of_pairs_l ZD.1 ID hp₀_code hs₁ hs₂ hpr
    subst p₀
    haveₛ⟨sg, hsg_hb, hsg⟩ := ha_pair_l ZD hpr_hb hpr_hb
    obtainₛ v', hv' := ⟪u ∪ {pr}⟫
    have hv'_hb : Hb_d e v' := by
      haveₛ⟨q, hq_hb, hq⟩ := ha_pair_l ZD hu_hb hsg_hb
      haveₛ⟨w, hw_hb, hw⟩ := ha_union_l ZD hq_hb
      have eqw : v' = w := ZD.1.eq_of_same_members v' w (fun z => (hv' z).trans ⟨
        fun h => h.elim (fun hzu => (hw z).mpr ⟨u, (hq u).mpr (Or.inl rfl), hzu⟩)
          (fun hze => (hw z).mpr ⟨sg, (hq sg).mpr (Or.inr rfl), (hsg z).mpr (Or.inl (hze ▸ rfl))⟩),
        fun ⟨y, hy, hzy⟩ => ((hq y).mp hy).elim (fun hyu => Or.inl (hyu ▸ hzy))
          (fun hys => Or.inr (ZD.1.eq_of_same_members z pr (((hsg z).mp (hys ▸ hzy)).elim id id)))⟩)
      exact eqw.symm ▸ hw_hb
    have eqv : v = v' := ZD.1.eq_of_same_members v v' (fun z => ⟨fun hzv => by
      haveₛ⟨i, b, hcode⟩ := fn.1.1 z hzv
      rcases (succ i).mp (fn.input_mem_of_pairMember ⟨z, hcode, hzv⟩) with hin | hieq
      · exact (hv' z).mpr (Or.inl ((ds_restrict_iff_l ID fu fn.1).mp res z
          (res.mem_of_input_lt ZD.1 hcode hzv hin)))
      · subst (ZD.1.eq_of_same_members i n hieq)
        subst (fn.1.2 n b a ⟨z, hcode, hzv⟩ ⟨pr, hp₀_code, hp₀_v⟩)
        exact (hv' z).mpr (Or.inr (kpair_unique_l D ZD.1 hcode hp₀_code)),
      fun hzv' => ((hv' z).mp hzv').elim ((ds_restrict_iff_l ID fu fn.1).mp res z)
        (fun hze => hze.symm ▸ hp₀_v)⟩)
    exact eqv.symm ▸ hv'_hb)

/-- 零 Acc 测度池向 HOD 截断定理（通过 tree_rank_l → ha_model_delta_l (cg_rank0_delta_l) → no_branch_l 闭合）： -/
theoremₛ od_measured_pool_hod_trace_l (ZD : D.Models ZF)
    {e ω B E P Q F T U_t χ : D.Domain}
    (empty : ∀ x, ¬ D.mem x e) (hw : D.IsOmega ω)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZD)) ω B)
    (oP : D.IsOrdinal P) (oχ : D.IsOrdinal χ) (wχ : D.mem ω χ)
    (pair : D.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZD)) Q ω P)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP ZD)) ω Q F) (tree : Tree_d F T)
    (odB : Od_d B) (odE : Od_d E) (odT : Od_d T) (odU : Od_d U_t)
    (small : ∃ idx, Od_d idx ∧ D.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZD)) idx U_t ω)
    (pool : Rq_complete_pool_d ω P χ U_t)
    (tower_od : ∀ x, Fn0_d ω ω x → D.mem x E → Hb_d e x →
      ∃ N, Od_d N ∧ Fn0_d ω U_t N ∧ (∀ n, D.mem n ω → ∃ S, Td_section_test_d ω P Q T x N n S) ∧
        Td_coherent_tower_d P N ∧
        ∀ C S, Fn0_d ω C S → (∀ n R, Rd_entry_d n R S → ∃ U, Rd_entry_d n U N ∧ D.mem R U) →
          ∃ b, Fn0_d ω P b ∧ ∀ n R, Rd_entry_d n R S → ∃ r, D.mem r R ∧ Fn0_d n P r ∧ D.MemberSubset r b)
    (exact : ∀ x, Fn0_d ω ω x → (D.mem x E ↔ Tp_projection_d (kp_pair_l (ZF.modelsKP ZD)) ω ω Q F T x)) :
    let H := hb_model_l ZD e; let CH := hb_model_zfc_l ZD e
    let IH := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CH))
    let ωH : H.Domain := ⟨ω, ha_ordinal_l ZD false e (hw.isOrdinal (ZF.modelsKP ZD))⟩
    let PH : H.Domain := ⟨P, ha_ordinal_l ZD false e oP⟩
    let χH : H.Domain := ⟨χ, ha_ordinal_l ZD false e oχ⟩
    ∃ (BH EH QH FH TH UH : H.Domain),
      (∀ x : H.Domain, H.mem x BH ↔ D.mem x.val B) ∧
      (∀ x : H.Domain, H.mem x EH ↔ D.mem x.val E ∧ H.mem x BH) ∧
      H.IsCartesianProduct IH QH ωH PH ∧
      Fseq_space_d IH ωH QH FH ∧ Tree_d FH TH ∧
      H.CardinalLessOrEqual IH UH ωH ∧
      Rq_complete_pool_d ωH PH χH UH ∧
      ∀ x : H.Domain, Fn0_d ωH ωH x →
        (H.mem x EH ↔ Tp_projection_d IH ωH ωH QH FH TH x) ∧
        (Tp_projection_d IH ωH ωH QH FH TH x ↔ Td_measured_projection_d ωH PH QH TH UH x) := by
  let ID := kp_pair_l (ZF.modelsKP ZD); let hKP := ZF.modelsKP ZD
  let H := hb_model_l ZD e; let CH := hb_model_zfc_l ZD e
  let ZH := ZFC.models_zf_l CH; let IH := kp_pair_l (ZF.modelsKP ZH)
  have he_ord : D.IsOrdinal e := Structure.IsOrdinal.of_no_members empty
  let ωH : H.Domain := ⟨ω, ha_ordinal_l ZD false e (hw.isOrdinal hKP)⟩
  let PH : H.Domain := ⟨P, ha_ordinal_l ZD false e oP⟩
  let χH : H.Domain := ⟨χ, ha_ordinal_l ZD false e oχ⟩
  have hwH : H.IsOmega ωH := ha_omega_inner_l ZD false e hw
  have hQ_mem_hb : ∀ q, D.mem q Q → Hb_d e q := fun q hq => by
    haveₛ⟨i, hi, a, ha, hcode⟩ := (pair q).mp hq
    exact ha_kpair_code_l ZD false e (ha_ordinal_l ZD false e ((hw.isOrdinal hKP).mem hi))
      (ha_ordinal_l ZD false e (oP.mem ha)) hcode
  have hQ_od : Od_d Q := od_cartesian_ordinals_l ZD (hw.isOrdinal hKP) oP pair
  have hQ_hb : Hb_d e Q := ha_of_members_l ZD (oa_bracket_l.mpr (ob_of_od_l ZD e hQ_od)) hQ_mem_hb
  have hF_mem_hb : ∀ w, D.mem w F → Hb_d e w := hb_fseq_of_hb_letters_l ZD hw hQ_hb words
  have hF_hb : Hb_d e F := ha_of_members_l ZD
    (oa_bracket_l.mpr (ob_of_od_l ZD e (od_fseq_of_od_l ZD (hw.isOrdinal hKP) hQ_od words))) hF_mem_hb
  have hT_hb : Hb_d e T := ha_of_members_l ZD (oa_bracket_l.mpr (ob_of_od_l ZD e odT))
    (fun s hs => hF_mem_hb s (tree.1 s hs))
  let QH : H.Domain := ⟨Q, hQ_hb⟩; let FH : H.Domain := ⟨F, hF_hb⟩; let TH : H.Domain := ⟨T, hT_hb⟩
  obtainₛ B₀, hB₀ := ⟪x ∈ B | ha_sat_l[false] (e, x)⟫
  have hB₀_hb : Hb_d e B₀ := ha_of_members_l ZD (oa_cut_of_od_l ZD false e odB hB₀) (fun x hx => ((hB₀ x).mp hx).2)
  obtainₛ E₀, hE₀ := ⟪x ∈ B₀ | x ∈ E⟫
  have hE₀_hb : Hb_d e E₀ := ha_of_members_l ZD
    (oa_inter_of_od_l ZD false e (ha_oa_l hB₀_hb) odE hE₀) (fun x hx => ha_trans_l hB₀_hb ((hE₀ x).mp hx).1)
  let BH : H.Domain := ⟨B₀, hB₀_hb⟩; let EH : H.Domain := ⟨E₀, hE₀_hb⟩
  obtain ⟨idx, od_idx, f_idx⟩ := small
  haveₛ⟨UH, f_cut, hUH_count, hUH_mem, hcut_map⟩ :=
    hb_truncate_measure_pool_l ZD he_ord hw oP odU od_idx f_idx pool
  have poolH : Rq_complete_pool_d ωH PH χH UH := by
    intro V hVU
    obtain ⟨U, hUU_t, hV_spec⟩ := (hUH_mem V).mp hVU
    haveₛ⟨n, X, hnw, hX_words, hU_max, hU_comp⟩ := pool U hUU_t
    let nH : H.Domain := ⟨n, ha_ordinal_l ZD false e ((hw.isOrdinal hKP).mem hnw)⟩
    have hX_mem_hb : ∀ v, D.mem v X → Hb_d e v :=
      fun v hv => hb_fseq_ordinal_l ZD hw oP n hnw v ((hX_words v).mp hv)
    have hX_hb : Hb_d e X := ha_of_members_l ZD
      (oa_bracket_l.mpr (ob_of_od_l ZD e (od_words_ordinal_l ZD ((hw.isOrdinal hKP).mem hnw) oP hX_words))) hX_mem_hb
    let XH : H.Domain := ⟨X, hX_hb⟩
    have hXH_words : Rq_words_d nH PH XH := fun v =>
      (hX_words v.val).trans (ha_fn0_iff_l ZD false e nH PH v).symm
    have hV_filt : FilterZF.IsFilter_d (ℳ := H) XH V := hb_truncated_isFilter_l ZD e XH V hU_max.1 hV_spec
    have hV_max : FilterZF.Maximal_d (ℳ := H) XH V := by
      refine FilterZF.maximal_of_decides_d (ZF.modelsKP ZH) hV_filt (fun A hAV => ?_) (fun A C hAX hC => ?_)
      · obtain ⟨v, hvA⟩ := hU_max.2.1 A.val ((hV_spec A).mp hAV)
        exact ⟨⟨v, ha_trans_l A.property hvA⟩, hvA⟩
      · obtainₛ PowX, hPowX := ⟪𝒫(X)⟫
        have hC_comp : ∀ v, D.mem v C.val ↔ D.mem v X ∧ ¬ D.mem v A.val := fun v =>
          ⟨fun hvC => (hC ⟨v, ha_trans_l C.property hvC⟩).mp hvC,
           fun ⟨hvX, hnvA⟩ => (hC ⟨v, hX_mem_hb v hvX⟩).mpr ⟨hvX, hnvA⟩⟩
        exact (FilterZF.maximal_decides_d hKP hPowX hU_max
          (fun v hv => hAX ⟨v, ha_trans_l A.property hv⟩ hv) hC_comp).imp (hV_spec A).mpr (hV_spec C).mpr
    have hV_comp : Ed_complete_d χH XH V := by
      intro μH hμχ FH hFH
      have hFD : Fn0_d μH.val U FH.val :=
        fn0_mono_codomain_l ((ha_fn0_iff_l ZD false e μH V FH).mp hFH)
          (fun W hWV => (hV_spec ⟨W, ha_trans_l V.property hWV⟩).mp hWV)
      haveₛ⟨E_inter, hEU, hE_spec⟩ := hU_comp μH.val hμχ FH.val hFD
      obtainₛ A_inter, hA_spec := ⟪v ∈ XH | Ed_all_d(μH, V, FH, v)⟫
      have eq_inter : A_inter.val = E_inter := ZD.1.eq_of_same_members A_inter.val E_inter (fun v => ⟨
        fun hvA => by
          have ⟨hvX, hallH⟩ := (hA_spec ⟨v, ha_trans_l A_inter.property hvA⟩).mp hvA
          refine (hE_spec v).mpr ⟨hvX, fun i hi C hCU hiC => ?_⟩
          have iH : H.Domain := ⟨i, ha_trans_l μH.property hi⟩
          have hCH : Hb_d e C := ha_trans_l V.property ((hFH.bound_l (ha_rd_entry_inner_l ZD false e hiC)).2)
          exact hallH iH hi ⟨C, hCH⟩ ((hV_spec ⟨C, hCH⟩).mpr hCU) (ha_rd_entry_inner_l ZD false e hiC),
        fun hvE => by
          have ⟨hvX, hallD⟩ := (hE_spec v).mp hvE
          refine (hA_spec ⟨v, hX_mem_hb v hvX⟩).mpr ⟨hvX, fun iH hi CH hCV hiC => ?_⟩
          exact hallD iH.val hi CH.val ((hV_spec CH).mp hCV) (ha_rd_entry_outer_l ZD false e hiC)⟩)
      exact ⟨A_inter, (hV_spec A_inter).mpr (eq_inter ▸ hEU), hA_spec⟩
    exact ⟨nH, XH, hnw, hXH_words, hV_max, hV_comp⟩
  have pairH := ha_cartesian_inner_l ZD false e pair
  have wordsH := ha_fseq_space_inner_l ZD false e hw pair words
  have treeH := ha_tree_inner_l ZD false e tree
  refine ⟨BH, EH, QH, FH, TH, UH,
    fun x => (hB₀ x.val).trans (and_iff_left x.property),
    fun x => (hE₀ x.val).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, (hB₀ x.val).mpr ⟨((hB₀ x.val).mp h1).1, x.property⟩⟩,
      fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩,
    pairH, wordsH, treeH, hUH_count, poolH, fun x fxH => ?_⟩
  have fxD : Fn0_d ω ω x.val := (ha_fn0_iff_l ZD false e ωH ωH x).mp fxH
  have hxB : D.mem x.val B := (ba.2 x.val).mpr (fn0_function_l hKP fxD)
  have hEH_to_meas : H.mem x EH → Td_measured_projection_d ωH PH QH TH UH x := by
    intro hxEH
    haveₛ⟨N, odN, fnN, secN, cohN, threadN⟩ := tower_od x.val fxD ((hE₀ x.val).mp hxEH).2 x.property
    haveₛ⟨NH, fnNH, secNH, cohNH, hNH_sub⟩ :=
      hb_lift_coherent_tower_l ZD he_ord hw oP pair words tree hcut_map odN fnN secN cohN
    refine ⟨NH, fnNH, secNH, cohNH, fun CH_dom SH fnSH hSH_large => ?_⟩
    haveₛ⟨FpH, words_pH⟩ := ZF.fseq_space_exists_l IH ZH hwH PH
    obtainₛ T_SH, hT_SH := ⟪r ∈ FpH | ∀ k ∈ ωH, ∀ R, Fn0_d(k, PH, r) →
      (∀ m ∈ ωH, m ⊆ k → ∀ Qm, rd_entry0_sat_l(m, Qm, SH) → ∃ u ∈ Qm, Fn0_d(m, PH, u) ∧ u ⊆ r)⟫
    have tree_SH : Tree_d FpH T_SH := td_test_prefix_tree_l ZH hwH words_pH fnSH hT_SH
    have hSD_large : ∀ n Qn, Rd_entry_d n Qn SH.val → ∃ U, Rd_entry_d n U N ∧ D.mem Qn U :=
      fun n Qn hnQ => hNH_sub n Qn hnQ (hSH_large ⟨n, ha_trans_l ωH.property (fn0_domain_mem_l ZD fnSH hnQ)⟩
        ⟨Qn, ha_range_mem_l ZD false e SH.property hnQ⟩ (ha_rd_entry_inner_l ZD false e hnQ))
    obtain ⟨bD, fbD, hbD_hit⟩ := threadN CH_dom.val SH.val
      ((ha_fn0_iff_l ZD false e ωH CH_dom SH).mp fnSH) hSD_large
    apply Classical.byContradiction
    intro hno_bH
    haveₛ⟨αH, RH, rankH⟩ := tree_rank_l ZH hwH (ZFC.dc_l IH CH hwH) words_pH tree_SH
      (fun bH fbH hbrH => hno_bH (td_thread_of_prefix_branch_l ZH hwH words_pH fnSH hT_SH fbH hbrH))
    let ηH : Env H 5 := ((⟨fun _ => ωH, fun _ => ωH⟩ : Env H 1).push PH |>.push T_SH |>.push αH).push RH
    have satH := (cg_rank0_sat_l (ZF.modelsKP ZH) ηH (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)).mpr rankH
    have rankD : Cg_rank_d ω P T_SH.val αH.val RH.val :=
      (cg_rank0_sat_l hKP (image_env_l Subtype.val ηH)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)).mp
        ((ha_model_delta_l ZD false e (cg_rank0_delta_l ..) ηH).mp satH)
    exact rankD.no_branch_l ZD hw (ha_fseq_space_ordinal_outer_l ZD e hw oP words_pH)
      (ha_tree_outer_l ZD false e tree_SH) (fn0_function_l hKP fbD)
      (td_prefix_branch_of_thread_outer_l ZD e hw oP words_pH fnSH hT_SH fbD hbD_hit)
  have hmeas_to_proj : Td_measured_projection_d ωH PH QH TH UH x → Tp_projection_d IH ωH ωH QH FH TH x :=
    fun hmeas => hmeas.branch_l ZH CH hwH pairH wordsH fxH
  have hproj_to_EH : Tp_projection_d IH ωH ωH QH FH TH x → H.mem x EH := fun hprojH =>
    (hE₀ x.val).mpr ⟨(hB₀ x.val).mpr ⟨hxB, x.property⟩,
      (exact x.val fxD).mpr (ha_tp_projection_outer_l ZD false e hw pair words hprojH)⟩
  exact ⟨⟨fun hx => hmeas_to_proj (hEH_to_meas hx), hproj_to_EH⟩,
    ⟨fun hp => hEH_to_meas (hproj_to_EH hp), hmeas_to_proj⟩⟩

end HodMeasurePoolTrace
end YesMetaZFC.SetTheory.Descriptive.Scale
```

```lean
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project SetTheory InnerModel Descriptive
universe u

section LevelWadgeInvariance
variable {M : Structure.{u}}

/-- 一阶序数算术吸收封闭谓词（校准宏观 Jh_step_d = Rd_iter(_, ω) 的 g(α) = k + ω · α 步长，所有 β = ω^ω · γ 均满足）： -/
noncomputable def Ja_absorb_ord_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω β : M.Domain) : Prop :=
  M.IsLimitOrdinal β ∧ M.mem ω β ∧
  (∀ α s, M.mem α β → M.IsOrdinalAddition I s α ω → M.mem s β) ∧
  (∀ α s, M.mem α β → M.IsOrdinalAddition I s ω α → M.mem s β) ∧
  (∀ α p, M.mem α β → M.IsOrdinalMultiplication I p ω α → M.mem p β)

theoremₛ ja_absorb_subset_of_finite_seed_l (Z : M.Models ZF)
    {ω S₀ S₁ k Wk β Y₀ Y₁ : M.Domain}
    (hw : M.IsOmega ω) (tr₀ : M.TransitiveSet S₀) (tr₁ : M.TransitiveSet S₁)
    (hkw : M.mem k ω) (hWk : Ja_value_d S₁ k Wk) (hS₀_in : M.mem S₀ Wk)
    (hβ : Ja_absorb_ord_d (kp_pair_l (ZF.modelsKP Z)) ω β)
    (hY₀ : Ja_value_d S₀ β Y₀) (hY₁ : Ja_value_d S₁ β Y₁) :
    M.MemberSubset Y₀ Y₁ := by
  let hM := ZF.models_kpi_l Z; let hKP := ZF.modelsKP Z; let I := kp_pair_l hKP
  have ok : M.IsOrdinal k := (hw.isOrdinal hKP).mem hkw
  have oω : M.IsOrdinal ω := hw.isOrdinal hKP
  let ρ : Env M 4 := envₛ[k, ω, S₁, S₀]
  let φ : UnarySchema 4 := { code := closedₛ set! (α S₀ S₁ ω k)
    ⟪KP.ord0_sat_l(α) → ∀ p g s X V Vs,
      ord_mul_sat_l(p, ω, α) → ord_add_sat_l(g, k, p) → KP.succ0_sat_l(s, g) →
      ⌜ja_value_m⌝ₚ(S₀, α, X) → ⌜ja_value_m⌝ₚ(S₁, g, V) → ⌜ja_value_m⌝ₚ(S₁, s, Vs) →
      (X ⊆ V ∧ X ∈ Vs)⟫ }
  have hφ_ind := (KPi.models_iff_l.mp hM).2 φ ρ (by
    intro α ih
    apply (UnarySchema.denote_iff ..).mpr
    simp only [φ, schema_read, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
      Formula.satisfies_forall_iff, ord_mul_sat_l I Z.1, ord_add_sat_l I Z.1,
      KP.succ0_sat_l hKP, ja_value_sat_l, Formula.satisfies_subset_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff]
    intro oα p g s X V Vs hp hg hs hX hV hVs
    have op := ZF.ordinalMultiplication_isOrdinal Z I oω oα hp
    have og := ZF.ordinalAddition_isOrdinal Z I ok op hg
    have trV := ja_transitive_l S₁ hM tr₁ hV
    have hstep_Vs := jh_step_spec_l hM (ja_successor_l S₁ hM og hs hV hVs)
    rcases KP.ordinal_zero_succ_limit_l hKP oα with hzero | ⟨α₀, oα₀, hsucc₀⟩ | hlim₀
    · have hp0 := ZF.ordinalMultiplication_zero_right_l Z I oω hzero hp
      subst (ZF.ordinalAddition_zero_right_eq_l Z I ok hp0 hg)
      subst (ja_zero_l S₀ hM hzero hX) (ja_value_unique_l S₁ hM hV hWk)
      exact ⟨fun z hz => trV S₀ hS₀_in z hz, hstep_Vs.2.1 S₀ hS₀_in⟩
    · haveₛ⟨p₀, hp₀⟩ := ZF.ordinalMultiplication_exists Z I oω oα₀
      have op₀ := ZF.ordinalMultiplication_isOrdinal Z I oω oα₀ hp₀
      haveₛ⟨g₀, hg₀⟩ := ZF.ordinalAddition_exists Z I ok op₀
      have og₀ := ZF.ordinalAddition_isOrdinal Z I ok op₀ hg₀
      haveₛ⟨s₀, _, hs₀⟩ := KP.ordinal_successor_l hKP og₀
      haveₛ⟨X₀, hX₀⟩ := ja_value_exists_l S₀ hM α₀
      haveₛ⟨V₀, hV₀⟩ := ja_value_exists_l S₁ hM g₀
      haveₛ⟨Vs₀, hVs₀⟩ := ja_value_exists_l S₁ hM s₀
      have ih₀ := ih α₀ hsucc₀.predecessor_mem
      simp only [UnarySchema.denote_iff, φ, schema_read, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
        Formula.satisfies_forall_iff, ord_mul_sat_l I Z.1, ord_add_sat_l I Z.1,
        KP.succ0_sat_l hKP, ja_value_sat_l, Formula.satisfies_subset_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_conj_iff] at ih₀
      exact ja_rd_closure_in_omega_add_l Z hw tr₁ og₀
        (ZF.ordinalAddition_mul_succ_assoc_l Z I ok oω oα₀ hp₀ hg₀ hsucc₀ hp hg)
        hV₀ hVs₀ hs₀ hV hVs hstep_Vs
        (ja_mono_l S₁ hM (ZF.ordinalAddition_left_subset_l Z I ok op hg) hWk hV S₀ hS₀_in)
        (ih₀ oα₀ p₀ g₀ s₀ X₀ V₀ Vs₀ hp₀ hg₀ hs₀ hX₀ hV₀ hVs₀).2
        (ja_successor_l S₀ hM oα₀ hsucc₀ hX₀ hX)
    · have hS₀_in_V := ja_mono_l S₁ hM (ZF.ordinalAddition_left_subset_l Z I ok op hg) hWk hV S₀ hS₀_in
      have hsub_lim : M.MemberSubset X V := fun z hz => by
        obtain ⟨ξ, hξα, Xξ, hXξ, hzXξ⟩ := (ja_limit_l S₀ hM hlim₀ hX z).mp hz
        have oξ := oα.mem hξα
        haveₛ⟨pξ, hpξ⟩ := ZF.ordinalMultiplication_exists Z I oω oξ
        have opξ := ZF.ordinalMultiplication_isOrdinal Z I oω oξ hpξ
        haveₛ⟨gξ, hgξ⟩ := ZF.ordinalAddition_exists Z I ok opξ
        haveₛ⟨sξ, _, hsξ⟩ := KP.ordinal_successor_l hKP (ZF.ordinalAddition_isOrdinal Z I ok opξ hgξ)
        haveₛ⟨Vξ, hVξ⟩ := ja_value_exists_l S₁ hM gξ
        haveₛ⟨Vsξ, hVsξ⟩ := ja_value_exists_l S₁ hM sξ
        have ihξ := ih ξ hξα
        simp only [UnarySchema.denote_iff, φ, schema_read, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
          Formula.satisfies_forall_iff, ord_mul_sat_l I Z.1, ord_add_sat_l I Z.1,
          KP.succ0_sat_l hKP, ja_value_sat_l, Formula.satisfies_subset_iff,
          Formula.satisfies_mem_iff, Formula.satisfies_conj_iff] at ihξ
        exact ja_mono_l S₁ hM (ZF.ordinalAddition_mul_mono_right_l Z I ok oω oξ oα hξα hpξ hgξ hp hg) hVξ hV z
          ((ihξ oξ pξ gξ sξ Xξ Vξ Vsξ hpξ hgξ hsξ hXξ hVξ hVsξ).1 z hzXξ)
      refine ⟨hsub_lim, ja_limit_cert_separation_l Z hw tr₀ tr₁ hlim₀ ok oω hp hg hX hV hVs hstep_Vs hS₀_in_V hsub_lim
        (fun ξ hξα => by
          have oξ := oα.mem hξα
          haveₛ⟨pξ, hpξ⟩ := ZF.ordinalMultiplication_exists Z I oω oξ
          have opξ := ZF.ordinalMultiplication_isOrdinal Z I oω oξ hpξ
          haveₛ⟨gξ, hgξ⟩ := ZF.ordinalAddition_exists Z I ok opξ
          have ogξ := ZF.ordinalAddition_isOrdinal Z I ok opξ hgξ
          haveₛ⟨sξ, _, hsξ⟩ := KP.ordinal_successor_l hKP ogξ
          haveₛ⟨Xξ, hXξ⟩ := ja_value_exists_l S₀ hM ξ
          haveₛ⟨Vξ, hVξ⟩ := ja_value_exists_l S₁ hM gξ
          haveₛ⟨Vsξ, hVsξ⟩ := ja_value_exists_l S₁ hM sξ
          have ihξ := ih ξ hξα
          simp only [UnarySchema.denote_iff, φ, schema_read, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
            Formula.satisfies_forall_iff, ord_mul_sat_l I Z.1, ord_add_sat_l I Z.1,
            KP.succ0_sat_l hKP, ja_value_sat_l, Formula.satisfies_subset_iff,
            Formula.satisfies_mem_iff, Formula.satisfies_conj_iff] at ihξ
          exact ⟨Xξ, hXξ, ja_mono_l S₁ hM
            (og.transitive sξ (ZF.ordinalAddition_mul_succ_lt_limit_l Z I ok oω oξ hlim₀ hξα hpξ hgξ hsξ hp hg))
            hVsξ hV Xξ (ihξ oξ pξ gξ sξ Xξ Vξ Vsξ hpξ hgξ hsξ hXξ hVξ hVsξ).2⟩)⟩)
  intro z hz
  obtain ⟨α, hαβ, X, hX, hzX⟩ := (ja_limit_l S₀ hM hβ.1 hY₀ z).mp hz
  have oα := hβ.1.1.mem hαβ
  haveₛ⟨p, hp⟩ := ZF.ordinalMultiplication_exists Z I oω oα
  have op := ZF.ordinalMultiplication_isOrdinal Z I oω oα hp
  haveₛ⟨g, hg⟩ := ZF.ordinalAddition_exists Z I ok op
  have og := ZF.ordinalAddition_isOrdinal Z I ok op hg
  haveₛ⟨wp, hwp⟩ := ZF.ordinalAddition_exists Z I oω op
  have hgβ := KP.ordinal_mem_transitive_of_subset_l hKP og
    (ZF.ordinalAddition_isOrdinal Z I oω op hwp)
    (ZF.ordinalAddition_mono_left_l Z I ok oω op (oω.transitive k hkw) hg hwp)
    hβ.1.1.transitive (hβ.2.2.1 p wp (hβ.2.2.2 α p hαβ hp) hwp)
  haveₛ⟨s, _, hs⟩ := KP.ordinal_successor_l hKP og
  haveₛ⟨V, hV⟩ := ja_value_exists_l S₁ hM g
  haveₛ⟨Vs, hVs⟩ := ja_value_exists_l S₁ hM s
  have stepα := hφ_ind α
  simp only [UnarySchema.denote_iff, φ, schema_read, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
    Formula.satisfies_forall_iff, ord_mul_sat_l I Z.1, ord_add_sat_l I Z.1,
    KP.succ0_sat_l hKP, ja_value_sat_l, Formula.satisfies_subset_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_conj_iff] at stepα
  exact ja_mono_l S₁ hM (hβ.1.1.transitive g hgβ) hV hY₁ z
    ((stepα oα p g s X V Vs hp hg hs hX hV hVs).1 z hzX)

theoremₛ lar_level_wadge_invariant_l (Z : M.Models ZF)
    {ω B Z₀ Z₁ S₀ S₁ β W₀ W₁ : M.Domain}
    (hw : M.IsOmega ω) (ba : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B)
    (sub₀ : M.MemberSubset Z₀ B) (sub₁ : M.MemberSubset Z₁ B)
    (tc₀ : Lar_tc_d Z₀ B S₀) (tc₁ : Lar_tc_d Z₁ B S₁)
    (le₀₁ : Lip_le_d Z ω B Z₀ Z₁) (le₁₀ : Lip_le_d Z ω B Z₁ Z₀)
    (absorb : Ja_absorb_ord_d (kp_pair_l (ZF.modelsKP Z)) ω β)
    (j₀ : Ja_value_d S₀ β W₀) (j₁ : Ja_value_d S₁ β W₁) :
    W₀ = W₁ := by
  haveₛ⟨k₀, hk₀w, Wk₀, hWk₀, hS₀_in⟩ := lar_seed_in_finite_ja_of_lip_le_l Z hw ba sub₀ sub₁ tc₀ tc₁ le₀₁
  haveₛ⟨k₁, hk₁w, Wk₁, hWk₁, hS₁_in⟩ := lar_seed_in_finite_ja_of_lip_le_l Z hw ba sub₁ sub₀ tc₁ tc₀ le₁₀
  exact Z.1.eq_of_same_members W₀ W₁ fun z =>
    ⟨ja_absorb_subset_of_finite_seed_l Z hw tc₀.1 tc₁.1 hk₀w hWk₀ hS₀_in absorb j₀ j₁ z,
     ja_absorb_subset_of_finite_seed_l Z hw tc₁.1 tc₀.1 hk₁w hWk₁ hS₁_in absorb j₁ j₀ z⟩

end LevelWadgeInvariance
end YesMetaZFC.SetTheory.InnerModel.Relative
```

### P4.3 `Determinacy/NoSupercompact.lean` & `Cardinals/Supercompact.lean` — 严格双字段 `Ultimate_l_axiom_d`（遵守 Rule 12 最弱前提）与 `Formula.IsLevy p 2` 局部二阶初等性 `rt_transitive_levy1_l` / `sc_vdelta_ub_eq_l`

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
universe u

noncomputable def lar_structure_l {M : Structure.{u}} (S : M.Domain) : Structure.{u} where
  Domain := { x : M.Domain // La_d S x }
  mem x y := M.mem x.val y.val

/-- L(S) 内部无参数计算的纯 HOD^{L(S)} 一阶隶属结构（严禁向 Hod_d 喂参数 A！）。 -/
noncomputable def hod_lar_structure_l {M : Structure.{u}} (S : M.Domain) : Structure.{u} where
  Domain := { x : (lar_structure_l S).Domain // Hod_d (M := lar_structure_l S) x }
  mem x y := M.mem x.val.val y.val.val

/-- Woodin V = Ultimate-L 公理（严格对齐 Poveda 2026 Definition 3.6 双字段最弱前提，绝不夹带实参反射！）： -/
structure Ultimate_l_axiom_d {M : Structure.{u}} (hZFC : M.Models ZFC) : Prop where
  woodin_proper : Wd_proper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  sigma2_sentence_reflect :
    ∀ (φ : Formula 1 0) (hc : φ.FreeClosed), φ.IsSigma2 →
      M.SatisfiesSentence ⟨φ, hc⟩ →
      ∀ {ω B τB}, M.IsOmega ω →
        Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B →
        Top_d B τB →
        ∃ A S_A,
          Ub_top_d (ZFC.models_zf_l hZFC) ω B τB A ∧
          Lar_tc_d A B S_A ∧
          (hod_lar_structure_l S_A).SatisfiesSentence ⟨φ, hc⟩

/-- 有限 Lévy 层级从第 1 层提升至第 2 层（Σ₁ ⇒ Σ₂，Π₁ ⇒ Π₂，零 sorry）。 -/
theoremₛ isLevy_weaken12_l {p : Bool} {d : Nat} {φ : Formula 1 d}
    (h : φ.IsLevy p 1) : φ.IsLevy p 2 := by
  induction h with
  | lift h0 =>
    cases h0 with
    | base hd => exact .lift (.lift (.base hd))
  | neg _ ih => exact .neg ih
  | conj _ _ ih1 ih2 => exact .conj ih1 ih2
  | disj _ _ ih1 ih2 => exact .disj ih1 ih2
  | existsE _ ih => exact .existsE ih
  | forallE _ ih => exact .forallE ih
  | existsMem x _ ih => exact .existsMem x ih
  | forallMem x _ ih => exact .forallMem x ih

/-- 任意传递集 W 上的第 1 层半持久性：Σ₁ 向上保持，Π₁ 向下保持（零 sorry）。 -/
theoremₛ rt_transitive_levy1_l {M : Structure.{u}} {W : M.Domain} (trW : M.TransitiveSet W)
    (nw : Nonempty {x : M.Domain // M.mem x W}) :
    ∀ {p : Bool} {n d : Nat} (hn : n ≤ 1) {φ : Formula 1 d}
      (h : φ.IsLevy p n) (ρ : Env (rt_model_l W nw) d),
      (n = 0 → (Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l Subtype.val ρ) φ)) ∧
      (p = true → Formula.satisfies ρ φ → Formula.satisfies (image_env_l Subtype.val ρ) φ) ∧
      (p = false → Formula.satisfies (image_env_l Subtype.val ρ) φ → Formula.satisfies ρ φ) := by
  intro p n d hn φ h
  induction h with
  | base hd =>
    intro ρ
    have eq := rt_model_delta_l trW nw hd ρ
    exact ⟨fun _ => eq, fun _ => eq.mp, fun _ => eq.mpr⟩
  | lift h0 ih =>
    intro ρ
    have hn0 : _ = 0 := Nat.le_zero.mp (Nat.le_of_succ_le hn)
    have eq := (ih (Nat.le_of_eq hn0) ρ).1 hn0
    exact ⟨fun h1 => nomatch h1, fun _ => eq.mp, fun _ => eq.mpr⟩
  | neg _ ih =>
    intro ρ
    obtain ⟨h0, ht, hf⟩ := ih hn ρ
    refine ⟨fun e => not_congr (h0 e), fun hp hsat hM => ?_, fun hp hM hsat => ?_⟩
    · subst hp; exact hsat (hf rfl hM)
    · subst hp; exact hM (ht rfl hsat)
  | conj _ _ ih1 ih2 =>
    intro ρ
    obtain ⟨e1, t1, f1⟩ := ih1 hn ρ
    obtain ⟨e2, t2, f2⟩ := ih2 hn ρ
    exact ⟨fun e => and_congr (e1 e) (e2 e),
      fun hp ⟨s1, s2⟩ => ⟨t1 hp s1, t2 hp s2⟩,
      fun hp ⟨s1, s2⟩ => ⟨f1 hp s1, f2 hp s2⟩⟩
  | disj _ _ ih1 ih2 =>
    intro ρ
    obtain ⟨e1, t1, f1⟩ := ih1 hn ρ
    obtain ⟨e2, t2, f2⟩ := ih2 hn ρ
    exact ⟨fun e => or_congr (e1 e) (e2 e),
      fun hp s => s.elim (fun l => .inl (t1 hp l)) (fun r => .inr (t2 hp r)),
      fun hp s => s.elim (fun l => .inl (f1 hp l)) (fun r => .inr (f2 hp r))⟩
  | existsE _ ih =>
    intro ρ
    refine ⟨fun e => nomatch e, fun _ ⟨x, hx⟩ => ⟨x.val, ?_⟩, fun hp => nomatch hp⟩
    simpa [image_env_push_l] using (ih hn (ρ.push x)).2.1 rfl hx
  | forallE _ ih =>
    intro ρ
    refine ⟨fun e => nomatch e, fun hp => nomatch hp, fun _ hM x => ?_⟩
    apply (ih hn (ρ.push x)).2.2 rfl
    simpa [image_env_push_l] using hM x.val
  | existsMem t _ ih =>
    intro ρ
    refine ⟨fun e => ?_, fun hp ⟨x, hxt, hx⟩ => ?_, fun hp ⟨y, hyt, hy⟩ => ?_⟩
    · exact exists_congr_mem_trans_l trW nw t ρ fun x => (ih hn (ρ.push x)).1 e
    · refine ⟨x.val, hxt, ?_⟩
      simpa [image_env_push_l] using (ih hn (ρ.push x)).2.1 hp hx
    · let x : (rt_model_l W nw).Domain := ⟨y, trW (t.eval ρ).val (t.eval ρ).property y hyt⟩
      refine ⟨x, hyt, (ih hn (ρ.push x)).2.2 hp ?_⟩
      simpa [image_env_push_l] using hy
  | forallMem t _ ih =>
    intro ρ
    refine ⟨fun e => ?_, fun hp hW y hyt => ?_, fun hp hM x hxt => ?_⟩
    · exact forall_congr_mem_trans_l trW nw t ρ fun x => (ih hn (ρ.push x)).1 e
    · let x : (rt_model_l W nw).Domain := ⟨y, trW (t.eval ρ).val (t.eval ρ).property y hyt⟩
      simpa [image_env_push_l] using (ih hn (ρ.push x)).2.1 hp (hW x hyt)
    · apply (ih hn (ρ.push x)).2.2 hp
      simpa [image_env_push_l] using hM x.val hxt

end YesMetaZFC.SetTheory.LargeCardinal
```
