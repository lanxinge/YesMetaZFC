# 第 VI 卷：10 层严格无环编译级 / 零 `sorry` Lean 4 战术代码总图谱

> **关联总纲**：[LAR_AD.md](LAR_AD.md) · **姊妹卷**：[第 II 卷（类型博弈与查询树）](LAR_AD_TYPE_GAME.md) · [第 III 卷（吸收与树秩压缩）](LAR_AD_ABSORPTION.md) · [第 IV 卷（泛 Baire 与相对内模型）](LAR_AD_RELATIVE.md) · [第 V 卷（底层结构与 Remark 4.4）](LAR_AD_REMARK44.md)
> **工程与数学准则**：
> 1. **严格 10 层单向 `import` DAG（零循环依赖）**：按 `Layer 0 → Layer 9` 拓扑编译序逐层展开；`UniversallyBaire.lean`（Layer 2）**零 `Collapse/*` 依赖、零 `LargeCardinal/*` 依赖**，且严禁挂载入 `SetTheory/Descriptive.lean` 根入口。
> 2. **零外部良基、零标准 $\omega$、最弱公理前提**：全链路不出现任何 `WellFounded M.mem`、`Acc M.mem κ` 或 `Omega_std_d ω`；局部引理严格剥离至 `Extensional M` / `KP` / `KPi` / `ZF` / `ZFC` 理论最弱前提。
> 3. **实证 `-914` 行旧代码净裁撤清单**（全仓零破坏核验完毕）：
>    - [`SetTruthReals.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Truth/SetTruthReals.lean)：删 `L5–7` 与 `L323–579`（**`-260` 行**）；
>    - [`PayoffQuerySound.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean)：删 `L257–517`、`L520–717` 与 `L783–974` 旧非传递商坍缩/二值解码层（净减 **`-493` 行**）；
>    - [`ProductQueryTop.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean)：删 `L602–662` 与 `L715–747` 零调用 `Dm_prefix_d / minimum_prefix_l / counterexample_l`（**`-122` 行**，全文件净减 `~ -30` 行）；
>    - [`QueryHull.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean)：删二值解码步骤（**`-25` 行**）；
>    - [`QueryAttempt.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Order/QueryAttempt.lean)：删 `L5` 与 `L322–334` 孤立未用 `qs_cover_l`（**`-14` 行**，使 `Model/Forcing/Order/*` 与 `InnerModel/Relative/*` 彻底解耦！）。

---

## Layer 0：树投影与双树覆盖基石下沉（[`TreeTail.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean) & [`CheckPool.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Ground/CheckPool.lean)）

### 0.1 [`Descriptive/Tree/TreeTail.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean)（顶部 `+1` 行无环导入，末尾 `+28` 行单态 `ProjectionCover` 节）

同步从 [`ShiftedProjection.lean:512-520`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Game/ShiftedProjection.lean#L512-L520) 与 [`TwinTreeSyntax.lean:22-31,227-231`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean#L22-L31) 移除原重复定义（下游已全部 `open ... Descriptive`，零名称解析断裂）。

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

### 0.2 [`Model/Forcing/Truth/ClosedTruth.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Truth/ClosedTruth.lean)（末尾 `+9` 行纯 `ZF` 检查名基准重标 `forces_check_retag_l`，零新 `import`！）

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

### 1.1 [`InnerModel/Relative/TruthSyntax.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean) — 二元传递种子 `Lar_tc_d`、纯 `KP` 完全分类定理 `lar_seed_subsets_l`（零 `sorry`！）与传递见证 `Dr_lar_truth_d`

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

### 1.2 [`InnerModel/Relative/PayoffModelMinimum.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean) — 12 行 `od_finite_omega_subset_l`、4 层 `hp_lar_family_l`、零标志位 `dr_lar_parameters_l` 与单二值实数 `lar_real_parameter_l`（全部零 `sorry`！）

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

### 1.3 [`InnerModel/Relative/PayoffQuerySound.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean) — 净减 `-493` 行后的 20 槽纯 `IsDelta0` 矩阵 `jp_lar_signed_m`、尾槽 `Jp_lar_counter_d` 与“一核三用”配对查询公式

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

## Layer 2：零布尔代数双向拓扑泛 Baire 与零大基数重解释唯一性（[`Descriptive/UniversallyBaire.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/UniversallyBaire.lean)）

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

end YesMetaZFC.SetTheory.Descriptive
```

---

## Layer 3：对称坍缩重解释 $\dot{A}^*$、`Nkpair_d` 自同构不动性与全乘积前缀真值（[`Model/Forcing/Collapse/*`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean)）

### 3.1 [`Collapse/ProductRealCollapse.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductRealCollapse.lean) — 对称谓词名 `Ap_name_d`、`ap_name_exists_l`、`Ap_name_d.value_l` 与 6 行免检查池 `Ap_name_d.rank_mem_l`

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

### 3.2 [`Collapse/ProductTopTruth.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductTopTruth.lean) — `Fp_sym_name_d`、`aut_nkpair_fixed_l` 与 `Ap_name_d.aut_fixed_l`（零 `sorry`！）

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

### 3.3 [`Collapse/ProductQueryTop.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean) — 裁撤 `-122` 行死代码 + 无新实数定理 `lar_no_new_reals_l` + 顶条件最小坏码 `lar_minimum_top_l` + “一核三用”查询分流 `cov_query_top_l`（零 `sorry`！）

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

### 3.4 [`Collapse/ProductTruthPrefix.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductTruthPrefix.lean) — 显式携带对称谓词名 `α_nm` 的 `Fp_lar_truth_d.transfer_l`（零依赖类型 `heq` 扭曲，零 `sorry`！）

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

### 4.1 Layer 4 [`Cardinals/UbTreeCompression.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/UbTreeCompression.lean) — 免 `ZF.lr_finite_l` 的 20 参纯 `IsDelta0` 证书 `Ub_dense0_d`

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

/-- 纯 Δ₀ 无限枝与左投影核验（q 由外部幂集容器 Q_br 有界量化，无需传入 F 或 Γ）。 -/
set_predicate Branch0_d / branch0_m (ω Y U_t x q) in M :=
  ⟪Fn0_d(ω, Y, q) ∧
    (∀ n ∈ ω, ∃ t ∈ U_t, Fn0_d(n, Y, t) ∧ t ⊆ q) ∧
    (∀ i ∈ ω, ∀ m ∈ ω, rd_entry0_sat_l(i, m, x) ↔
      ∃ y ∈ Y, rd_entry0_sat_l(i, y, q) ∧ ∃ s ∈ y, ∃ g ∈ s, kpair0_sat_l(y, m, g))⟫

/-- 20 参 100% 纯 IsDelta0 证书：直接在传递容器 U = TC(A_seed) 上经 selem_hull_card_collapse_l 坍缩入 V_κ！ -/
set_predicate Ub_dense0_d / ub_dense0_m
    (ω A B C Q z P_re Γ_pos Y_pos U_pos P_pos Q_pos Γ_neg Y_neg U_neg P_neg Q_neg W ρ rk) in M :=
  ⟪Prod0_d(ω, Γ_pos, Y_pos) ∧ Tree0_d(ω, Y_pos, U_pos) ∧
    Prod0_d(ω, Γ_neg, Y_neg) ∧ Tree0_d(ω, Y_neg, U_neg) ∧
    Ub_disjoint_rk0_d(ω, Y_pos, U_pos, Y_neg, U_neg, W, ρ, rk) ∧
    (∀ x ∈ B, (x ∈ A → ∃ q ∈ Q_pos, Branch0_d(ω, Y_pos, U_pos, x, q)) ∧
      (¬ (x ∈ A) → ∃ q ∈ Q_neg, Branch0_d(ω, Y_neg, U_neg, x, q))) ∧
    (∀ σ ∈ P_re, Nice_real0_d(C, Q, z, ω, σ) → ∀ p ∈ C, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) →
      ∃ r ∈ C, Below0_d(C, Q, z, r, p) ∧
        ((∃ τ ∈ P_pos, Forced_branch0_d(C, Q, z, ω, Y_pos, U_pos, σ, τ, r)) ∨
         (∃ τ ∈ P_neg, Forced_branch0_d(C, Q, z, ω, Y_neg, U_neg, σ, τ, r))))⟫

end YesMetaZFC.SetTheory.LargeCardinal
```

### 4.2 Layer 6 [`Absorption/QueryHull.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean) — 非标准 $\omega$ 防伪对齐引理 `smap_tp_projection_l` & `ap_background_image_l`（零 `sorry`！）

*(见上文 `smap_tp_projection_l` 与 `ap_background_image_l`，直接消费 `Ub_force_cover_d.cover_extension_l`；并在 `Realization.lean` 的 `Ab_limit_d.lar_row_upload_l` 与 `QueryHull.lean` 的 `ab_lar_prefix_correct_l` 中：1) 以 3 行恒等函数 `id_ω ∈ B` 替代不存在的 `baire_nonempty_l`；2) 以显式 `α_nm` + `eα : e_leg α_nm = α_lim` 对接 `Fp_lar_truth_d.transfer_l`，消除依赖类型 `heq`！)*

### 4.3 Layer 7/8 [`Determinacy/QueryTreeTruth.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/QueryTreeTruth.lean) & [`Determinacy/TwinTreeOutward.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean) — 多态 `qs_tree_truth_l`、80 槽 0 平移“一核三用”主引擎 `qs_signed_trees_l`、小偏序吸收 `ub_small_poset_absorb_l` 与全宇宙战略持久性 `ub_trees_strategy_persist_l`（全部零 `sorry`！）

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
theoremₛ cone_inclusion_reg_l {N : Structure.{u}} (hN : N.Models ZF)
    {C Q_C z_C b : N.Domain} (OC : Cond_order_d N C Q_C z_C)
    (hb : N.mem b C) (hbnz : b ≠ z_C) :
    let J := kp_pair_l (ZF.modelsKP hN)
    ∃ Q T_Q F_inc,
      (∀ q, N.mem q Q ↔ N.mem q C ∧ q ≠ z_C ∧ Entry_d N q b Q_C) ∧
      (∀ q r, Entry_d N q r T_Q ↔ N.mem q Q ∧ N.mem r Q ∧ Entry_d N q r Q_C) ∧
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
  case total => exact fun q hq => ⟨q, rfl⟩
  case unique => exact fun _ _ _ _ hr₁ hr₂ => hr₁.trans hr₂.symm
  case bound => exact fun q r hq hr => hr ▸ ((hQ q).mp hq).1
  have nzQ {q} (hq : N.mem q Q) : q ≠ Q :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP hN) Q (eq ▸ hq)
  have hbQ : N.mem b Q := (hQ b).mpr ⟨hb, hbnz, OC.refl b hb⟩
  have ordTQ q r : Entry_d N q r T_Q ↔ N.mem q Q ∧ N.mem r Q ∧ Entry_d N q r Q_C :=
    (hTQ q r).trans ⟨fun ⟨hq, hr, e⟩ => ⟨hq, hr, e⟩, fun ⟨hq, hr, e⟩ => ⟨hq, hr, e⟩⟩
  have topQ q (hq : N.mem q Q) : Entry_d N q b T_Q :=
    (ordTQ q b).mpr ⟨hq, hbQ, ((hQ q).mp hq).2.2⟩
  have OQ : Cond_order_d N Q T_Q Q :=
    ⟨fun q hq => (ordTQ q q).mpr ⟨hq, hq, OC.refl q ((hQ q).mp hq).1⟩,
     fun p q r hp hq hr pq qr => (ordTQ p r).mpr ⟨hp, hr,
       OC.trans p q r ((hQ p).mp hp).1 ((hQ q).mp hq).1 ((hQ r).mp hr).1
         ((ordTQ p q).mp pq).2.2 ((ordTQ q r).mp qr).2.2⟩,
     fun q _ qQ => (nzQ ((ordTQ q Q).mp qQ).2.1 rfl).elim⟩
  have entryF p x : Entry_d N p x F_inc ↔ N.mem p Q ∧ x = p :=
    (hF p x).trans ⟨fun ⟨hp, eq⟩ => ⟨hp, eq⟩, fun ⟨hp, eq⟩ => ⟨hp, eq⟩⟩
  have reg : Reg_map_d N Q T_Q Q C Q_C z_C F_inc := by
    refine ⟨fun p hp _ => ⟨p, (entryF p p).mpr ⟨hp, rfl⟩⟩,
      fun p x px => by
        obtain ⟨hp, rfl⟩ := (entryF p x).mp px
        exact ⟨hp, nzQ hp, ((hQ p).mp hp).1, ((hQ p).mp hp).2.1⟩,
      fun p q x y px qy pq => by
        obtain ⟨_, rfl⟩ := (entryF p x).mp px
        obtain ⟨_, rfl⟩ := (entryF q y).mp qy
        exact ((ordTQ p q).mp pq).2.2,
      fun p q x y px qy ⟨s, ⟨hsC, hsnz, hsp⟩, hsq⟩ => by
        obtain ⟨hp, rfl⟩ := (entryF p x).mp px
        obtain ⟨hq, rfl⟩ := (entryF q y).mp qy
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
  have injF : N.IsSetInjective J F_inc := fun p₁ p₂ x e₁ e₂ => by
    obtain ⟨_, rfl⟩ := (entryF p₁ x).mp e₁
    obtain ⟨_, eq⟩ := (entryF p₂ p₁).mp e₂
    exact eq.symm
  exact ⟨Q, T_Q, F_inc,
    fun q => (hQ q).trans ⟨fun ⟨hq, h1, h2⟩ => ⟨hq, h1, h2⟩, fun ⟨hq, h1, h2⟩ => ⟨hq, h1, h2⟩⟩,
    ordTQ, hbQ, topQ, OQ, reg,
    fun p q r pq pr => ((entryF p q).mp pq).2.trans ((entryF p r).mp pr).2.symm,
    fun q ⟨hqC, hqnz, hqb⟩ =>
      ⟨q, q, (entryF q q).mpr ⟨(hQ q).mpr ⟨hqC, hqnz, hqb⟩, rfl⟩, OC.refl q hqC⟩,
    ⟨fnF, injF⟩⟩

/-- 定理 5.1（小偏序 Kripke–McAloon 吸收覆盖定理 `ub_small_poset_absorb_l` —— 直接复用 `DenseGround` 满同构与 `fseq_pair_absorption_l`）： -/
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
      haveₛ⟨Q, T_Q, F_inc, hQ, hTQ, hbQ, topQ, OQ, reg_inc, func_inc, dense_b, inj_inc⟩ :=
        cone_inclusion_reg_l hN ON_C hq₀' hq₀_nz'
      have sizeQ : N.CardinalLessOrEqual J Q α' :=
        ⟨_, (ZF.exists_compositionInjection hN J inj_inc hinj').choose_spec⟩
      have hb_hit := reg_inc.dense_hit_l hN ON_C genU hpU dense_b
      let H := Pull_generic_d N F_inc U
      have genH : Generic_d N Q T_Q Q H := reg_generic_l OQ ON_C reg_inc genU hb_hit
      have hbH : H b := ⟨b, (reg_inc.1 b hbQ (fun eq => KP.mem_irrefl_d (ZF.modelsKP hN) Q (eq ▸ hbQ))).choose_spec |>
        fun hx => func_inc b _ b hx (reg_inc.1 b hbQ _).choose_spec ▸ hx, hpU⟩
      haveₛ⟨f_iso, _, mem_iso, inj_iso, onto_iso, over_iso⟩ :=
        reg_inc.dense_ground_values_l hN OQ ON_C func_inc genU hpU dense_b
      have full_iso : ∀ a y, (extension_l N hN C' Q_C' z_C' U).mem y (f_iso a) ↔
          ∃ c, (extension_l N hN Q T_Q Q H).mem c a ∧ f_iso c = y :=
        fun a y => ⟨fun hy => let ⟨c, eq⟩ := onto_iso y; ⟨c, (mem_iso c a).mp (eq ▸ hy), eq⟩,
          fun ⟨c, hca, eq⟩ => eq ▸ (mem_iso c a).mpr hca⟩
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

## Layer 9：旗舰入口 [`Determinacy/LReal.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean) 全部 9 大主定理（含 $A = \emptyset$ 的 6 行无损退化）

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
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_top_poset_trees_l hZFC space topB ub (prod.order_l hZF)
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
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_top_poset_trees_l hZFC space topB ub (prod.order_l hZF)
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
  haveₛ⟨Γ, Y, F, U_pos, U_neg, trees⟩ := ub_top_poset_trees_l hZFC space topB ub O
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

### 9.2 [`Determinacy/HyperprojectiveUb.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/HyperprojectiveUb.lean) — 10 参纯 `IsDelta0` 证书 `Dw_cert0_d` 驱动的零驻集塔 $(\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} \subseteq {<}\delta_0\text{-uB}$ 与 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \models \mathrm{AD}$

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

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
      ∃ (ω' A₀' P' V' W₀' σ' a₀' o' κ' sa' : NY.Domain)
        (ȧ' r' Γ' Y' F' Up' Un' : NY.Domain),
        ω'.val = ω ∧ A₀'.val = A_seq ∧ P'.val = P_prod ∧ V'.val = R_prod ∧
        a₀'.val = a₀ ∧ o'.val = o ∧ κ'.val = δ₀ ∧
        Ap_lar_source_d hZF srcY hNY ω' A₀' P' V' σ' B A ȧ' r' Γ' Y' F' Up' Un' ∧
        Check_d NY o' a₀' sa' ∧
        Forces_d NY P' V' P' (dm_lar_pair_cov_m (ZF.modelsKP hNY) θ_D (hc true) (hc false))
          ⟨![σ', sa'], fun _ => σ'⟩ o' := by
  let hZF := ZFC.models_zf_l hZFC; let hKP := ZF.modelsKP hZF
  let hKPi := ZF.models_kpi_l hZF; let I := kp_pair_l hKP
  have trθ := v_transitive_l I rθ
  have subδθ := ZF.v_mono_l I hZF rδ rθ (regθ.isCardinal.1.transitive.memberSubset δθ)
  have wδ := hδ.above; have wθ := regθ.isCardinal.1.transitive δ δθ ω wδ
  haveₛ⟨b_zero, bin_zero⟩ := bc_const_zero_exists_l hZF hw empty_o
  have hB_Y := ZF.v_function_space_mem_l I hZF rθ regθ.isLimitOrdinal
    (ZF.v_ordinal_mem_l I hZF rθ wθ) (fun _ h => h) hB.2
  have ha₀_Y := trθ B hB_Y a₀ ((hB.2 a₀).mpr (fn0_function_l hKP fa₀))
  have hb₀_Y := trθ B hB_Y b_zero ((hB.2 b_zero).mpr (fn0_function_l hKP bin_zero.1))
  have hAseq_Y := subδθ _ (ZF.v_small_function_l hZF hδ.regular wδ
    (ZF.cardinal_le_refl_l I hZF ω) (ZF.v_ordinal_mem_l I hZF rδ wδ) rδ
    (fa_seq.mono_target_l I (fun _ h => ZF.v_ordinal_mem_l I hZF rδ (hδ.regular.isCardinal.1.transitive μ μδ _ h)))).2.2.2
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
  have local_Y : Ub_tree_pair_d hNY ⟨P_prod, subδθ _ (prod.rank_mem_in_l hZF hw rδ hδ wδ μδ fa_seq)⟩
      ⟨R_prod, subδθ _ (prod.order_rank_mem_in_l hZF hw rδ hδ wδ μδ fa_seq)⟩
      ⟨P_prod, subδθ _ (prod.rank_mem_in_l hZF hw rδ hδ wδ μδ fa_seq)⟩
      ⟨ω, ZF.v_ordinal_mem_l I hZF rθ wθ⟩
      ⟨Γ̃, ht₀ 3⟩ ⟨Ỹ, ht₀ 4⟩ ⟨F̃, ht₀ 5⟩ ⟨Ũp, ht₀ 6⟩ ⟨Ũn, ht₀ 7⟩ :=
    uB_comp.toUb_tree_pair_d.pull_smem_l hZF srcY trθ hNY
  have local_1 : Ub_tree_pair_d hN₁ P₁ V₁ P₁ w₁ Γ_1 Y_1 F_1 Up_1 Un_1 := by
    transferₛ from local_Y via map₁ using [hN₁.1, hNY.1] reading ub_tree_pair_sat_l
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
  have ey4 : y 4 = a₀ := π₀_fixed_real_l hZF hw test hωP₀ fa₀ (hy 4)
  have reals_y2 : Rb_reals_d P₀ ω (y 2) := test.rb_reals_of_baire_l hZF hw hωP₀ hB (hy 2)
  have ey1 : y 1 = A ∩ₘ (y 2) := test.subset_real_trace_l hZF hw hωP₀ subA reals_y2 (hy 1) (hy 2)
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
  have in_Vδ_lim (k : Fin 7) : N_lim.mem (extra_lim k) (e_qlim Vδ_1) :=
    extra_in_vdelta_transfer_l hZF hw src₁ srcY map₁ hp_t in_Vδ rδ_1 prod₁ rp₁ ap_1 nkp_1 elem_qlim k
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
  haveₛ⟨f_bg, fi, ff, fixed_bg⟩ := bg_extension_full_l hZF r₂.target r₂.transitive hN₂ (prod₂.order_l hN₂) gen₂
  haveₛ⟨Z₂, val_r₂, _⟩ := rp₂.value_l hN₂ hw₂ fa₂ prod₂ g₂
  haveₛ⟨A₂_star, val_ȧ₂, _⟩ := ap₂.value_l hN₂ (prod₂.order_l hN₂) g₂ Z₂ val_r₂
  haveₛ⟨K₂, val_σ₂, kpair_K₂⟩ := nkpair_val_l hN₂ (prod₂.order_l hN₂) g₂ nkp₂ val_ȧ₂ val_r₂
  have fZ₂ : f_bg Z₂ = y 2 := hZF.1.eq_of_same_members _ _ (fun r =>
    (rp₂.background_image_l hZF r₂.target r₂.transitive hN₂ hw₂ fa₂ prod₂ gen₂ val_r₂ f_bg fi ff fixed_bg r).trans
      ((keep₂ r).symm.trans (same_lim r)))
  have fA₂ : f_bg A₂_star = y 1 :=
    (ap_background_image_l hZF hw r₂.target r₂.transitive srcY trθ hN₂ map_η₂
      (images_trees_η₂_l comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem)
      uB_comp local₂ ap₂ g₂ k₂ ground₂ f_bg fi ff fixed_bg val_r₂ val_ȧ₂ fZ₂).trans ey1.symm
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
  have ea₀_2 : a₀_2.val = a₀ := ((r₂.map.fixed_real_l hZF hw _).trans (map_qlim.fixed_real_l hZF hw _)).trans ea₀_1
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
  have val_sa₂ : Qval_d N₂ P₂ V₂ P₂ H₂ sa₂ (k₂ a₀_2) :=
    check_qval_of_ground_l (prod₂.order_l hN₂) hN₂ g₂ eo₂ ho₂_P chk_sa₂ (ground₂ a₀_2)
  have forced_N₂ := (Fp_sym_name_d.top_truth_l hN₂ hw₂ fa₂ prod₂ eo₂ g₂
    (dm_lar_pair_cov_m (ZF.modelsKP hN₂) θ_D (hc true) (hc false)) (dm_lar_pair_cov_closed_l (hc true) (hc false))
    ⟨![σ₂, sa₂], fun _ => σ₂⟩ (fun i => by fin_cases i; exact Or.inl sym₂; exact Or.inr ⟨a₀_2, chk_sa₂⟩)
    ⟨![K₂, k₂ a₀_2], fun _ => K₂⟩ (fun i => by fin_cases i; exact val_σ₂; exact val_sa₂)).mpr
    ((dm_lar_pair_cov_sat_l (ZF.modelsKP hE₂) (hc true) (hc false) _).mpr cov_E₂)
  exact push_cov_force_along_return_l hZFC hc hw hB rθ srcY certY r₂.target cert₂ map_η₂
    comp_lim comp₂ hp_t val_qlim val₂ fix₂ low_mem uB_comp local₂ rp₂ ap₂ nkp₂ chk_sa₂ forced_N₂

end YesMetaZFC.SetTheory.LargeCardinal
```

### 9.3 [`Determinacy/UbEnvelope.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/UbEnvelope.lean) — 闭集截断字面保测度池 `rq_follows_tree_cut_l`、`wd1_game_quantifier_ub_l` 与 Phase 2 `ub_envelope_ad_l` / `ub_escaping_real_l`（零 `sorry`！）

```lean
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Stationary
universe u
variable {M : Structure.{u}}

/-- 核心引理（闭集截断字面保持无索引测度池 `U_t` + `u.2.1 E eU` 3 行排除空纤维）：0 行修改 `Demand/`！ -/
theoremₛ rq_follows_tree_cut_l (CM : M.Models ZFC) (b : Bool)
    {ω J F_ω e₀ H₂ Y₂ F₂ D U_t χ : M.Domain}
    (hw : M.IsOmega ω)
    (digits : Npair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω J)
    (fω : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω F_ω)
    (e_bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) e₀ F_ω ω)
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
          (∀ n, M.mem n ω → Rq_follows_prefix_d (ZFC.models_zf_l CM) b ω e₀ n (g_σ ↾ₘ n) (y ↾ₘ n)) ∧
          Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Y₂ F₂ D r) := by
  let Z := ZFC.models_zf_l CM; let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ D_cut, hcut := ⟪q ∈ F₂ | Rq_cut_node_d[b] (ω, J, e₀, H₂, Y₂, D, q)⟫
  have tree_cut : Tree_d F₂ D_cut := rq_cut_node_tree_l Z hw digits pair words tree hcut
  refine ⟨D_cut, tree_cut, fun w fw => ?_, fun u x g_σ y w r fx fg fy hux huy hxy =>
    rq_cut_branch_iff_l Z hw digits fω e_bij pair words tree hcut fx fg fy hux huy hxy⟩
  haveₛ⟨u, x, g_σ, y, r, fx, fg, fy, fr, hux, huy, hxy⟩ := rp_triple_split_l I Z digits hw fw
  have br_iff := rq_cut_branch_iff_l Z hw digits fω e_bij pair words tree hcut fx fg fy hux huy hxy
  by_cases hfol : ∀ n, M.mem n ω → Rq_follows_prefix_d Z b ω e₀ n (g_σ ↾ₘ n) (y ↾ₘ n)
  · have sec_eq : ∀ N n, M.mem n ω → ∀ E,
        Td_section_test_d ω H₂ Y₂ D_cut w N n E ↔ Td_section_test_d ω H₂ Y₂ D r N n E :=
      fun N n hn E => rq_cut_section_eq_of_follows_l Z hw digits pair hcut fx fg fy hux huy hxy (hfol n hn)
    have meas_eq : Td_measured_projection_d ω H₂ Y₂ D_cut U_t w ↔ Td_measured_projection_d ω H₂ Y₂ D U_t r :=
      exists_congr fun N => and_congr_right fun _ => and_congr
        (forall₂_congr fun n hn => exists_congr (sec_eq N n hn)) Iff.rfl
    exact (br_iff.trans (and_iff_right hfol)).trans ((truth r fr).trans meas_eq.symm)
  · push_neg at hfol
    obtain ⟨n₀, hn₀, nfol⟩ := hfol
    refine iff_of_false (fun hbr => nfol ((br_iff.mp hbr).1 n₀ hn₀)) ?_
    rintro ⟨N, fN, sections, _, _⟩
    haveₛ⟨E, U, X, wn, nU, eU, _, fwn, sub_w, secE⟩ := sections n₀ hn₀
    have ⟨_, _, _, _, ultra, _⟩ := pool U (fN.bound_l nU).2
    haveₛ⟨v, vE⟩ := ultra.2.1 E eU
    exact nfol (rq_cut_section_implies_follows_l Z hw digits pair hcut fx fg fy hux huy hxy hn₀ fwn sub_w
      ((secE v).mp vE).2)

/-- 定理 3.1'（泛 Baire 包络内模型决定性 —— 零可测基数、真类 Woodin 版）：L(ℝ, Γ^∞) ⊨ ZF + AD！ -/
theoremₛ ub_proper_envelope_ad_l (hZFC : M.Models ZFC)
    {ω B τB Γ_set S_∞ : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B)
    (htop : Baire_top_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B τB)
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
    (htop : Baire_top_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω B τB)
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

### P2.1 [`Descriptive/Game/LipschitzReduction.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Game/LipschitzReduction.lean) — 无 Pass 半线性四路三歧律 `lip_slo_trichotomy_l`（16 行纯 `ZF + AD`，零 `sorry`！）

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

### P4.1 [`InnerModel/HOD/VopenkaBounded.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/HOD/VopenkaBounded.lean) — 同半线性秩比较 `lip_same_rank_le_l` 与 4 行秩纤维鸽笼上界 `lar_hod_no_measurable_above_theta_l`（零 `sorry`！）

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

### P4.2 [`Descriptive/Scale/HomogeneousTrace.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Scale/HomogeneousTrace.lean) & [`InnerModel/Relative/RealCodeCondensation.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/RealCodeCondensation.lean) — 零 `Acc` 测度池向 `HOD` 截断定理 `od_measured_pool_hod_trace_l` 与 $\omega^\omega$-倍层不变性 `lar_level_wadge_invariant_l`（零 `sorry`！）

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

### P4.3 [`Determinacy/NoSupercompact.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/NoSupercompact.lean) & [`Cardinals/Supercompact.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/Supercompact.lean) — 严格双字段 `Ultimate_l_axiom_d`（遵守 Rule 12 最弱前提）与 `Formula.IsLevy p 2` 局部二阶初等性 `rt_transitive_levy1_l` / `sc_vdelta_ub_eq_l`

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
