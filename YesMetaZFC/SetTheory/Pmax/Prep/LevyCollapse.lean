import YesMetaZFC.SetTheory.Pmax.Prep.DenseSuborder
import YesMetaZFC.SetTheory.Ideal.ProperStationary
import YesMetaZFC.Model.Forcing.Closed.Proper
import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import YesMetaZFC.Model.Forcing.TwoStep.ProductExtension
import YesMetaZFC.Model.Forcing.TwoStep.Top
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Proper.Preservation.Countable
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # Lévy 坍缩偏序 `Coll(ω₁, < α)` 与阶段分裂性质

在任意 ZFC 模型中，以统一指标集 `J`（初段 `α` 或尾部差集 `δ \ α`）定义可数部分函数
Lévy 坍缩偏序 `Lcoll_on_d I ω κ J B R`：
1. `lcoll_on_exists_l` / `lcoll_on_order_l`：构造条件集与逆包含加强序，顶条件为 `∅`；
2. `lcoll_on_closed_l`：证明 `Closed_d I B R B ω`，从而自动导出 `Distributive_d` 与 `Proper_d`；
3. `lcoll_on_preserves_omega1_stationary_l` 与 `lcoll_on_collapse_l`：保持 `ω, ω₁` 及地 `ω₁`-平稳性，
   同时把指标域中每个集合坍缩为基数至多 `κ`；
4. `lcoll_factor_l`：证明 `Coll(ω₁, < δ)` 精确分裂为 `Coll(ω₁, < α) * Coll(ω₁, [α, δ))`，
   且在中间扩张中尾部仍由 `no_new_countable_l` 保持可数闭与 proper。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Ideal
universe u

section Syntax

section
variable (I : kpair_convention_l.Interpretation M)

/-- 给定指标域 `J` 上的 Lévy 坍缩条件：`p` 是将 `J × κ` 的可数子集映射到对应坐标 `ξ ∈ J` 内元素的函数。 -/
set_predicate Lcoll_on_cond_d / lcoll_on_cond_m (ω κ J p) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(p) ∧ (∀ u y, Formula.satisfies_orderedPairMem_iff(u, y, p) → ∃ ξ γ, KPair_d(u, ξ, γ) ∧ ξ ∈ J ∧ γ ∈ κ ∧ y ∈ ξ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(p, ω)⟫

end

/-- 给定指标域 `J` 上的完整 Lévy 坍缩偏序 `(B, R, B)`，其中 `p ≤ q ↔ q ⊆ p`。 -/
noncomputable def Lcoll_on_d {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (ω κ J B R : M.Domain) : Prop :=
  (∀ p, M.mem p B ↔ Lcoll_on_cond_d I ω κ J p) ∧
  (∀ v, M.mem v R → ∃ p q, KPair_d M v p q) ∧
  ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p

/-- 初段 `α` 上的 Lévy 坍缩偏序 `Coll(ω₁, < α)`。 -/
noncomputable abbrev Lcoll_d {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (ω κ α B R : M.Domain) : Prop :=
  Lcoll_on_d I ω κ α B R

/-- 区间 `[α, δ)` 上的尾部 Lévy 坍缩偏序 `Coll(ω₁, [α, δ))`。 -/
noncomputable def Lcoll_tail_d {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (ω κ α δ B R : M.Domain) : Prop :=
  ∃ J, (∀ ξ, M.mem ξ J ↔ M.mem ξ δ ∧ ¬ M.mem ξ α) ∧ Lcoll_on_d I ω κ J B R

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate lcoll_on_native_d / lcoll_on_m (ω κ J B R) in M using I satisfies lcoll_on_native_sat_l :=
  ⟪(∀ p, p ∈ B ↔ Lcoll_on_cond_d(ω, κ, J, p)) ∧ (∀ v ∈ R,  ∃ p' q, KPair_d(v, p', q)) ∧
    ∀ p'' q', entry_sat_l(p'', q', R) ↔ p'' ∈ B ∧ q' ∈ B ∧ q' ⊆ p''⟫

end

theorem lcoll_on_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d) (ω κ J B R : Term d) :
    Formula.satisfies ρ (lcoll_on_m ω κ J B R) ↔
      Lcoll_on_d I (ω.eval ρ) (κ.eval ρ) (J.eval ρ) (B.eval ρ) (R.eval ρ) :=
  lcoll_on_native_sat_l I hE ρ ω κ J B R

end Syntax

section Closure

private theorem lcoll_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (q a b : M.Domain) :
    I.Codes q a b ↔ KPair_d M q a b := by
  let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private theorem lcoll_pm_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (F a b : M.Domain) :
    M.PairMember I a b F ↔ Entry_d M a b F :=
  ⟨fun ⟨q, hC, hq⟩ => ⟨q, (lcoll_kpair_iff_l hE I q a b).mp hC, hq⟩,
   fun ⟨q, hK, hq⟩ => ⟨q, (lcoll_kpair_iff_l hE I q a b).mpr hK, hq⟩⟩

/-- 在不超过 `ω` 大小的集合上并入单个元素后，其大小仍不超过 `ω`。 -/
theorem lcoll_card_insert_omega_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω p v q : M.Domain} (hω : M.IsOmega ω)
    (hLe : M.CardinalLessOrEqual (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) p ω)
    (hq : ∀ x, M.mem x q ↔ M.mem x p ∨ x = v) :
    M.CardinalLessOrEqual (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) q ω := by
  classical
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  by_cases hvp : M.mem v p
  · have hqp : q = p := hZF.1.eq_of_same_members q p fun x =>
      (hq x).trans ⟨fun h => h.elim id (fun he => he ▸ hvp), Or.inl⟩
    exact hqp ▸ hLe
  · obtain_dep ⟨f, hf⟩ := hLe
    obtain_dep ⟨e₀, _, he₀ω⟩ := hω.1.1
    obtain_dep ⟨g, hg, hskip⟩ := ZF.omega_skip_l I hZF hω he₀ω
    let ρ : Env M 4 := (((⟨fun _ => v, fun _ => v⟩ : Env M 1).push e₀).push f).push g
    let φ : BinarySchema 4 := {
      code := closedₛ .disj
        (.conj (Formula.extensionalEq (.bound 1) (.bound 5)) (Formula.extensionalEq .newest (.bound 4)))
        (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 5)))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 3))))) }
    have hφ x y : φ.denote ρ x y ↔
        (x = v ∧ y = e₀) ∨ (x ≠ v ∧ ∃ k, M.PairMember I x k f ∧ M.PairMember I k y g) := by
      simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_neg_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I,
        Definitional.Term.eval_newest, Term.eval_bound]
      dsimp only [ρ]
      rfl
    obtain_dep ⟨F, hFn, hSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
      (source := q) (target := ω)
      (fun x hx => by
        by_cases hxv : x = v
        · exact ⟨e₀, (hφ x e₀).mpr (Or.inl ⟨hxv, rfl⟩)⟩
        · have hxp : M.mem x p := ((hq x).mp hx).resolve_right hxv
          obtain_dep ⟨k, _, hxk⟩ := hf.1.2.2 x hxp
          obtain_dep ⟨y, _, hky⟩ := hg.1.2.2 k (hf.1.output_mem_of_pairMember hxk)
          exact ⟨y, (hφ x y).mpr (Or.inr ⟨hxv, k, hxk, hky⟩)⟩)
      (fun x _ y₁ y₂ h1 h2 => by
        rcases (hφ x y₁).mp h1 with ⟨hx1, rfl⟩ | ⟨hx1, k₁, hxk1, hky1⟩ <;>
          rcases (hφ x y₂).mp h2 with ⟨hx2, rfl⟩ | ⟨hx2, k₂, hxk2, hky2⟩
        · rfl
        · exact False.elim (hx2 hx1)
        · exact False.elim (hx1 hx2)
        · have heqk := hf.1.1.2 x k₁ k₂ hxk1 hxk2
          subst k₂
          exact hg.1.1.2 k₁ y₁ y₂ hky1 hky2)
      (fun x y _ hy => by
        rcases (hφ x y).mp hy with ⟨_, rfl⟩ | ⟨_, k, _, hky⟩
        · exact he₀ω
        · exact hg.1.output_mem_of_pairMember hky)
    refine ⟨F, hFn, fun x₁ x₂ y hx1 hx2 => ?_⟩
    rcases (hφ x₁ y).mp ((hSpec x₁ y).mp hx1).2 with ⟨hx1v, hy0⟩ | ⟨hx1v, k₁, h1f, h1g⟩ <;>
      rcases (hφ x₂ y).mp ((hSpec x₂ y).mp hx2).2 with ⟨hx2v, hy0'⟩ | ⟨hx2v, k₂, h2f, h2g⟩
    · exact hx1v.trans hx2v.symm
    · exact False.elim (hskip k₂ (hy0 ▸ h2g))
    · exact False.elim (hskip k₁ (hy0' ▸ h1g))
    · have heqk := hg.2 k₁ k₂ y h1g h2g
      subst k₂
      exact hf.2 x₁ x₂ k₁ h1f h2f

/-- 两个大小不超过 `ω` 的集合之并大小仍不超过 `ω`。 -/
theorem lcoll_card_union_two_omega_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω p₁ p₂ q : M.Domain} (hω : M.IsOmega ω)
    (h1 : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) p₁ ω)
    (h2 : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) p₂ ω)
    (hq : ∀ x, M.mem x q ↔ M.mem x p₁ ∨ M.mem x p₂) :
    M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) q ω := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  obtain_dep ⟨Pair, hPair⟩ := KP.exists_pair hKP p₁ p₂
  obtain ⟨S₁, hS₁⟩ := KP.exists_singleton hKP p₁
  have hS₁Le : M.CardinalLessOrEqual I S₁ ω :=
    lcoll_card_insert_omega_l hZF hω (ZF.exists_inclusionInjection hZF I fun x hx => False.elim (he₀ x hx))
      fun x => (hS₁ x).trans ⟨Or.inr, fun h => h.elim (fun hx => False.elim (he₀ x hx)) id⟩
  have hPairLe : M.CardinalLessOrEqual I Pair ω :=
    lcoll_card_insert_omega_l hZF hω hS₁Le fun x =>
      (hPair x).trans ⟨fun h => h.elim (fun h1x => Or.inl ((hS₁ x).mpr h1x)) Or.inr,
        fun h => h.elim (fun hx => Or.inl ((hS₁ x).mp hx)) Or.inr⟩
  have hUnion : M.IsUnionOf q Pair := fun x =>
    (hq x).trans ⟨fun h => h.elim (fun hx => ⟨p₁, (hPair p₁).mpr (Or.inl rfl), hx⟩)
      (fun hx => ⟨p₂, (hPair p₂).mpr (Or.inr rfl), hx⟩),
      fun ⟨p, hp, hx⟩ => ((hPair p).mp hp).elim (fun e => Or.inl (e ▸ hx)) (fun e => Or.inr (e ▸ hx))⟩
  exact ZFC.countable_union_l I hZFC hω hPairLe hUnion fun p hp =>
    ((hPair p).mp hp).elim (fun e => e ▸ h1) (fun e => e ▸ h2)

/-- 任意指标集 `J` 上的 Lévy 坍缩偏序 `(B, R, B)` 在 ZF 模型中实际存在。 -/
theorem lcoll_on_exists_l {M : Structure.{u}} (hZF : M.Models ZF) (ω κ J : M.Domain) :
    ∃ B R, Lcoll_on_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ J B R := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨UJ, hUJ⟩ := KP.exists_union hKP J
  obtain ⟨P₁, hP₁⟩ := ZF.exists_cartesianProduct hZF I J κ
  obtain ⟨P₂, hP₂⟩ := ZF.exists_cartesianProduct hZF I P₁ UJ
  obtain_dep ⟨Pow, hPow⟩ := ZF.exists_powerSet hZF P₂
  let ρB : Env M 3 := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ).push J
  let φB : UnarySchema 3 := { code := closedₛ lcoll_on_cond_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φB ρB Pow
  have specB p : M.mem p B ↔ Lcoll_on_cond_d I ω κ J p := by
    refine (hB p).trans ⟨fun ⟨_, hSat⟩ => ?_, fun hCond => ⟨(hPow p).mpr fun w hw => ?_, ?_⟩⟩
    · simp only [schema_read, φB, lcoll_on_cond_sat_l I hZF.1, Definitional.Term.eval_newest, Term.eval_bound] at hSat
      exact hSat
    · obtain_dep ⟨u, y, hCode⟩ := hCond.1.1 w hw
      have hpm : M.PairMember I u y p := ⟨w, hCode, hw⟩
      obtain_dep ⟨ξ, γ, hKu, hξ, hγ, hy⟩ := hCond.2.1 u y hpm
      obtain_dep ⟨u', hCu'⟩ := I.total ξ γ
      have hKu' := (lcoll_kpair_iff_l hZF.1 I u' ξ γ).mp hCu'
      have hu_eq := kpair_unique_l M hZF.1 hKu hKu'
      subst u'
      have huP₁ : M.mem u P₁ := (hP₁ u).mpr ⟨ξ, hξ, γ, hγ, hCu'⟩
      have hyU : M.mem y UJ := (hUJ y).mpr ⟨ξ, hξ, hy⟩
      exact (hP₂ w).mpr ⟨u, huP₁, y, hyU, hCode⟩
    · simp only [schema_read, φB, lcoll_on_cond_sat_l I hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      exact hCond
  let ρR : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  let φR : BinarySchema 0 := { code := closedₛ Formula.subset .newest (.bound 1) }
  obtain_dep ⟨R, hRGraph, hRSpec⟩ := ZF.exists_setRelationOn_of_denote hZF I φR ρR B
  refine ⟨B, R, specB, hRGraph.1, fun p q => (hRSpec p q).trans ?_⟩
  exact and_congr_right fun _ => and_congr_right fun _ =>
    readₛ Formula.satisfies_subset_iff ((ρR.push p).push q) .newest (.bound 1)

/-- 区间 `[α, δ)` 上的尾部 Lévy 坍缩偏序在 ZF 模型中实际存在。 -/
theorem lcoll_tail_exists_l {M : Structure.{u}} (hZF : M.Models ZF) (ω κ α δ : M.Domain) :
    ∃ B R, Lcoll_tail_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ α δ B R := by
  obtain_dep ⟨J, hJ⟩ := KP.difference_exists_d (ZF.modelsKP hZF) α δ
  obtain_dep ⟨B, R, hCol⟩ := lcoll_on_exists_l hZF ω κ J
  exact ⟨B, R, J, hJ, hCol⟩

/-- `Lcoll_on_d` 自动诱导条件偏序 `Cond_order_d M B R B` 且空集为其顶条件。 -/
theorem lcoll_on_order_l {M : Structure.{u}} (hZF : M.Models ZF) {ω κ J B R : M.Domain}
    (hCol : Lcoll_on_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ J B R) :
    Cond_order_d M B R B ∧
      ∃ e₀, (∀ x, ¬ M.mem x e₀) ∧ M.mem e₀ B ∧ ∀ p, M.mem p B → Entry_d M p e₀ R := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hOrd : Cond_order_d M B R B :=
    ⟨fun p hp => (hCol.2.2 p p).mpr ⟨hp, hp, fun _ h => h⟩,
     fun p q r hp _ hr hpq hqr => (hCol.2.2 p r).mpr ⟨hp, hr, fun x hx =>
       ((hCol.2.2 p q).mp hpq).2.2 x (((hCol.2.2 q r).mp hqr).2.2 x hx)⟩,
     fun p _ hpB => False.elim (KP.mem_irrefl_d hKP B ((hCol.2.2 p B).mp hpB).2.1)⟩
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  have he₀Cond : Lcoll_on_cond_d I ω κ J e₀ :=
    ⟨⟨fun w hw => False.elim (he₀ w hw), fun _ _ _ ⟨w, _, hw⟩ => False.elim (he₀ w hw)⟩,
     fun _ _ ⟨w, _, hw⟩ => False.elim (he₀ w hw),
     ZF.exists_inclusionInjection hZF I (fun x hx => False.elim (he₀ x hx))⟩
  have he₀B := (hCol.1 e₀).mpr he₀Cond
  exact ⟨hOrd, e₀, he₀, he₀B, fun p hp => (hCol.2.2 p e₀).mpr ⟨hp, he₀B, fun x hx => False.elim (he₀ x hx)⟩⟩

/-- 在 `p ∈ B` 的未定义坐标 `u = ⟨ξ, γ⟩` 处填入新值 `y ∈ ξ`，得到加强条件 `p' ∈ B`。 -/
theorem lcoll_on_insert_l {M : Structure.{u}} (hZF : M.Models ZF) {ω κ J B R p u ξ γ y : M.Domain}
    (hω : M.IsOmega ω)
    (hCol : Lcoll_on_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ J B R)
    (hp : M.mem p B) (hKu : KPair_d M u ξ γ) (hξ : M.mem ξ J) (hγ : M.mem γ κ) (hy : M.mem y ξ)
    (hFree : ∀ z, ¬ M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) u z p) :
    ∃ p', M.mem p' B ∧ Entry_d M p' p R ∧
      M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) u y p' := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hCond := (hCol.1 p).mp hp
  obtain_dep ⟨w, hwCode⟩ := I.total u y
  obtain_dep ⟨sw, hsw⟩ := KP.exists_singleton hKP w
  obtain_dep ⟨p', hp'⟩ := KP.exists_unionOfTwo hKP p sw
  have hp'spec x : M.mem x p' ↔ M.mem x p ∨ x = w :=
    (hp' x).trans (or_congr Iff.rfl (hsw x))
  have hpm' a b : M.PairMember I a b p' ↔ M.PairMember I a b p ∨ (a = u ∧ b = y) := by
    constructor
    · rintro ⟨q, hqCode, hqp'⟩
      rcases (hp'spec q).mp hqp' with hqp | rfl
      · exact Or.inl ⟨q, hqCode, hqp⟩
      · obtain ⟨rfl, rfl⟩ := I.injective hqCode hwCode
        exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨q, hqCode, hqp⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hqCode, (hp'spec q).mpr (Or.inl hqp)⟩
      · exact ⟨w, hwCode, (hp'spec w).mpr (Or.inr rfl)⟩
  have hFun : M.IsSetFunction I p' := by
    refine ⟨fun x hx => ?_, fun a b₁ b₂ h1 h2 => ?_⟩
    · rcases (hp'spec x).mp hx with hxp | rfl
      · exact hCond.1.1 x hxp
      · exact ⟨u, y, hwCode⟩
    · rcases (hpm' a b₁).mp h1 with h1p | ⟨rfl, rfl⟩ <;>
        rcases (hpm' a b₂).mp h2 with h2p | ⟨ha, rfl⟩
      · exact hCond.1.2 a b₁ b₂ h1p h2p
      · exact False.elim (hFree b₁ (ha ▸ h1p))
      · exact False.elim (hFree b₂ h2p)
      · rfl
  have hp'B : M.mem p' B := (hCol.1 p').mpr ⟨hFun, fun a b hab => by
    rcases (hpm' a b).mp hab with hpab | ⟨rfl, rfl⟩
    · exact hCond.2.1 a b hpab
    · exact ⟨ξ, γ, hKu, hξ, hγ, hy⟩,
    lcoll_card_insert_omega_l hZF hω hCond.2.2 hp'spec⟩
  exact ⟨p', hp'B, (hCol.2.2 p' p).mpr ⟨hp'B, hp, fun x hx => (hp'spec x).mpr (Or.inl hx)⟩,
    (hpm' u y).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- `Lcoll_on_d` 对所有内部 ω-链封闭（`Closed_d`），并由此自动导出 `Distributive_d` 与 `Proper_d`。 -/
theorem lcoll_on_closed_l {M : Structure.{u}} (hZFC : M.Models ZFC) {ω κ J B R : M.Domain}
    (hω : M.IsOmega ω)
    (hCol : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω κ J B R) :
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
    Closed_d I B R B ω ∧ Distributive_d (M := M) B R B ω ∧ Proper_d I ω B R B := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨O, _⟩ := lcoll_on_order_l hZF hCol
  have hClosed : Closed_d I B R B ω := by
    intro f hf
    obtain_dep ⟨Rng, hRng⟩ := ZF.exists_range_of_setFunction hZF I hf.1.1 hf.1.2.1
    obtain_dep ⟨q, hqU⟩ := KP.exists_union hKP Rng
    have hCoh i₁ i₂ p₁ p₂ (hi₁ : M.mem i₁ ω) (hi₂ : M.mem i₂ ω)
        (hp₁ : M.PairMember I i₁ p₁ f) (hp₂ : M.PairMember I i₂ p₂ f) :
        M.MemberSubset p₁ p₂ ∨ M.MemberSubset p₂ p₁ := by
      rcases (hω.isOrdinal hKP).wellOrder.linear.compare i₁ hi₁ i₂ hi₂ with heq | h12 | h21
      · have hpi := hf.1.1.2 i₁ p₁ p₂ hp₁ (hZF.1.eq_of_same_members i₁ i₂ heq ▸ hp₂)
        exact Or.inl fun _ h => hpi ▸ h
      · have hR := chain_lower_l O hZF hω hf i₁ i₂ p₁ p₂ h12
          ((lcoll_pm_iff_l hZF.1 I f i₁ p₁).mp hp₁) ((lcoll_pm_iff_l hZF.1 I f i₂ p₂).mp hp₂)
        exact Or.inl ((hCol.2.2 p₂ p₁).mp hR).2.2
      · have hR := chain_lower_l O hZF hω hf i₂ i₁ p₂ p₁ h21
          ((lcoll_pm_iff_l hZF.1 I f i₂ p₂).mp hp₂) ((lcoll_pm_iff_l hZF.1 I f i₁ p₁).mp hp₁)
        exact Or.inr ((hCol.2.2 p₁ p₂).mp hR).2.2
    have hFun_Rng : M.IsSetFunctionFromTo I f ω Rng :=
      ⟨hf.1.1, hf.1.2.1, fun i hi => by
        obtain_dep ⟨p, _, hip⟩ := hf.1.2.2 i hi
        exact ⟨p, (hRng p).mpr ⟨i, hip⟩, hip⟩⟩
    have hSurj_Rng : M.IsSetSurjectiveOnto I f ω Rng := fun p hp => by
      obtain_dep ⟨i, hip⟩ := (hRng p).mp hp
      exact ⟨i, hf.1.input_mem_of_pairMember hip, hip⟩
    have hRngLe : M.CardinalLessOrEqual I Rng ω :=
      ZF.ordinal_image_bound_l I hZF (hω.isOrdinal hKP)
        (ZF.exists_inclusionInjection hZF I (fun _ h => h)) hFun_Rng hSurj_Rng
    have hMemberLe : ∀ p, M.mem p Rng → M.CardinalLessOrEqual I p ω := fun p hp => by
      obtain_dep ⟨i, hip⟩ := (hRng p).mp hp
      exact ((hCol.1 p).mp (hf.1.output_mem_of_pairMember hip)).2.2
    have hqLe : M.CardinalLessOrEqual I q ω :=
      ZFC.countable_union_l I hZFC hω hRngLe (fun x => hqU x) hMemberLe
    have hqFun : M.IsSetFunction I q := by
      refine ⟨fun w hw => ?_, fun u y₁ y₂ h1 h2 => ?_⟩
      · obtain_dep ⟨p, hpRng, hwp⟩ := (hqU w).mp hw
        obtain_dep ⟨i, hip⟩ := (hRng p).mp hpRng
        exact ((hCol.1 p).mp (hf.1.output_mem_of_pairMember hip)).1.1 w hwp
      · obtain_dep ⟨w₁, hC₁, hw₁q⟩ := h1
        obtain_dep ⟨w₂, hC₂, hw₂q⟩ := h2
        obtain_dep ⟨p₁, hp₁Rng, hw₁p₁⟩ := (hqU w₁).mp hw₁q
        obtain_dep ⟨p₂, hp₂Rng, hw₂p₂⟩ := (hqU w₂).mp hw₂q
        obtain ⟨i₁, hi₁p₁⟩ := (hRng p₁).mp hp₁Rng
        obtain ⟨i₂, hi₂p₂⟩ := (hRng p₂).mp hp₂Rng
        have hp₁B := hf.1.output_mem_of_pairMember hi₁p₁
        have hp₂B := hf.1.output_mem_of_pairMember hi₂p₂
        rcases hCoh i₁ i₂ p₁ p₂ (hf.1.input_mem_of_pairMember hi₁p₁)
            (hf.1.input_mem_of_pairMember hi₂p₂) hi₁p₁ hi₂p₂ with hsub | hsub
        · exact ((hCol.1 p₂).mp hp₂B).1.2 u y₁ y₂ ⟨w₁, hC₁, hsub w₁ hw₁p₁⟩ ⟨w₂, hC₂, hw₂p₂⟩
        · exact ((hCol.1 p₁).mp hp₁B).1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁p₁⟩ ⟨w₂, hC₂, hsub w₂ hw₂p₂⟩
    have hqPairs : ∀ u y, M.PairMember I u y q →
        ∃ ξ γ, KPair_d M u ξ γ ∧ M.mem ξ J ∧ M.mem γ κ ∧ M.mem y ξ := by
      rintro u y ⟨w, hCw, hwq⟩
      obtain_dep ⟨p, hpRng, hwp⟩ := (hqU w).mp hwq
      obtain_dep ⟨i, hip⟩ := (hRng p).mp hpRng
      exact ((hCol.1 p).mp (hf.1.output_mem_of_pairMember hip)).2.1 u y ⟨w, hCw, hwp⟩
    have hqB : M.mem q B := (hCol.1 q).mpr ⟨hqFun, hqPairs, hqLe⟩
    refine ⟨q, hqB, fun he => KP.mem_irrefl_d hKP B (he ▸ hqB), fun i p hip => ?_⟩
    exact (lcoll_pm_iff_l hZF.1 I R q p).mpr ((hCol.2.2 q p).mpr ⟨hqB, hf.1.output_mem_of_pairMember hip,
      fun x hx => (hqU x).mpr ⟨p, (hRng p).mpr ⟨i, hip⟩, hx⟩⟩)
  exact ⟨hClosed, closed_distributive_l O hZF (ZFC.dc_l I hZFC hω) hω hClosed,
    closed_proper_l ⟨O.refl, O.trans⟩ hZFC hω hClosed⟩

end Closure

section PreservationCollapse

/-- 任意指标集上的 Lévy 坍缩保持 `ZFC`、`ω`、`ω₁ = h(ω)` 以及地面 `ω₁`-平稳性与 `NS` 迹。 -/
theorem lcoll_on_preserves_omega1_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ B R b : M.Domain} (O : Cond_order_d M B R B) (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hc : Closed_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) B R B ω)
    {G : M.Domain → Prop} (hG : Generic_d M B R B G) (hb : G b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R B G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R B G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B R B G
    let hE := preserves_zfc_l O hZFC hG
    let J_E := kpair_interpretation_l E hE.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))
    E.Models ZFC ∧ E.IsOmega (e ω) ∧ E.IsHartogsNumber J_E (e κ) (e ω) ∧
      (∀ S, Oc_stationary_d (e κ) (e S) ↔ Oc_stationary_d κ S) ∧
      ∀ J_M J_E' A, Ns_ideal_d κ J_M → Ns_ideal_d (e κ) J_E' → M.MemberSubset A κ →
        (E.mem (e A) J_E' ↔ M.mem A J_M) := by
  let hZF := ZFC.models_zf_l hZFC
  let E := extension_l M hZF B R B G
  have hE : E.Models ZFC := preserves_zfc_l O hZFC hG
  let hEZF := ZFC.models_zf_l hE
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  have hPr : Proper_d I ω B R B := closed_proper_l ⟨O.refl, O.trans⟩ hZFC hω hc
  have hωE : E.IsOmega (e ω) := image_omega_l (hEN := hE.1) e hi he hZF (internal_foundation_l O hZF hG) hω
    (fun T => KP.difference_exists_d (ZF.modelsKP hEZF) T (e ω))
  have hκE := proper_omega_one_l O hZFC hG hω hPr hb e hi he hv hκ
  have hStat : ∀ S, Oc_stationary_d (e κ) (e S) ↔ Oc_stationary_d κ S := fun S =>
    closed_stationary_l O hZFC hG hω hκ hc hb e hi he hv S
  have hNsTrace : ∀ J_M J_E' A, Ns_ideal_d κ J_M → Ns_ideal_d (e κ) J_E' → M.MemberSubset A κ →
      (E.mem (e A) J_E' ↔ M.mem A J_M) := fun J_M J_E' A hJM hJE hA =>
    proper_ns_trace_l O hZFC hG hω hκ hPr hb e hi he hv hJM hJE hA
  exact ⟨hE, hωE, hκE, hStat, hNsTrace⟩

/-- `Lcoll_on_d` 将指标集 `J` 中的每个集合坍缩为大小至多 `e(κ)`。 -/
theorem lcoll_on_collapse_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ J B R b : M.Domain} (O : Cond_order_d M B R B) (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hCol : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ J B R)
    {G : M.Domain → Prop} (hG : Generic_d M B R B G) (hb : G b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R B G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R B G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    {ξ : M.Domain} (hξ : M.mem ξ J) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B R B G
    let hE := preserves_zfc_l O hZFC hG
    let J_E := kpair_interpretation_l E hE.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))
    E.CardinalLessOrEqual J_E (e ξ) (e κ) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R B G
  have hE : E.Models ZFC := preserves_zfc_l O hZFC hG
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J_E := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  by_cases hne : ∃ z₀, M.mem z₀ ξ
  · obtain ⟨z₀, hz₀⟩ := hne
    have hD_meets (γ : M.Domain) (hγ : M.mem γ κ) :
        ∃ p y u, G p ∧ M.mem y ξ ∧ KPair_d M u ξ γ ∧ M.PairMember I u y p := by
      let ρD : Env M 2 := (⟨fun _ => ξ, fun _ => ξ⟩ : Env M 1).push γ
      let φD : UnarySchema 2 := {
        code := closedₛ .existsE (.existsE (.conj (.mem (.bound 1) (.bound 4))
          (.conj (kpair_m .newest (.bound 4) (.bound 3))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2))))) }
      obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φD ρD B
      have specD p : M.mem p D ↔ M.mem p B ∧
          ∃ y u, M.mem y ξ ∧ KPair_d M u ξ γ ∧ M.PairMember I u y p := by
        refine (hD p).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φD, ρD, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, kpair_sat_l M hZF.1, Formula.satisfies_orderedPairMem_iff I,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      have hdD : Dense_d M B R B (fun p => M.mem p D) b := by
        intro p hp
        obtain_dep ⟨u, hCu⟩ := I.total ξ γ
        have hKu := (lcoll_kpair_iff_l hZF.1 I u ξ γ).mp hCu
        by_cases hdom : ∃ y, M.PairMember I u y p
        · obtain_dep ⟨y, hyu⟩ := hdom
          obtain_dep ⟨ξ', _, hKu', _, _, hyξ'⟩ := ((hCol.1 p).mp hp.1).2.1 u y hyu
          have hξeq := (kpair_injective_l M hKu hKu').1
          exact ⟨p, below_refl_l O hp.1 hp.2.1, (specD p).mpr ⟨hp.1, y, u, hξeq ▸ hyξ', hKu, hyu⟩⟩
        · have hFree : ∀ y, ¬ M.PairMember I u y p := fun y hy => hdom ⟨y, hy⟩
          obtain_dep ⟨q, hqB, hqp, hquy⟩ := lcoll_on_insert_l hZF hω hCol hp.1 hKu hξ hγ hz₀ hFree
          exact ⟨q, ⟨hqB, fun heq => KP.mem_irrefl_d hKP B (heq ▸ hqB), hqp⟩,
            (specD q).mpr ⟨hqB, z₀, u, hz₀, hKu, hquy⟩⟩
      obtain_dep ⟨p, hpG, hpD⟩ := hG.meets b hb D hdD
      obtain_dep ⟨_, y, u, hy, hKu, hpu⟩ := (specD p).mp hpD
      exact_pack ⟨p, y, u, hpG, hy, hKu, hpu⟩
    have hE_meets (y : M.Domain) (hy : M.mem y ξ) :
        ∃ p γ u, G p ∧ M.mem γ κ ∧ KPair_d M u ξ γ ∧ M.PairMember I u y p := by
      let ρE : Env M 3 := ((⟨fun _ => ξ, fun _ => ξ⟩ : Env M 1).push κ).push y
      let φE : UnarySchema 3 := {
        code := closedₛ .existsE (.existsE (.conj (.mem (.bound 1) (.bound 4))
          (.conj (kpair_m .newest (.bound 5) (.bound 1))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 3) (.bound 2))))) }
      obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φE ρE B
      have specD p : M.mem p D ↔ M.mem p B ∧
          ∃ γ u, M.mem γ κ ∧ KPair_d M u ξ γ ∧ M.PairMember I u y p := by
        refine (hD p).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φE, ρE, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, kpair_sat_l M hZF.1, Formula.satisfies_orderedPairMem_iff I,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      have hdE : Dense_d M B R B (fun p => M.mem p D) b := by
        intro p hp
        have hFreeEx : ∃ γ, M.mem γ κ ∧ ∀ z, ¬ ∃ u, KPair_d M u ξ γ ∧ M.PairMember I u z p := by
          apply Classical.byContradiction
          intro hNo
          have hAll : ∀ γ, M.mem γ κ → ∃ z u, KPair_d M u ξ γ ∧ M.PairMember I u z p := fun γ hγ =>
            Classical.byContradiction fun hNeg => hNo ⟨γ, hγ, fun z ⟨u, hKu, hpz⟩ => hNeg ⟨z, u, hKu, hpz⟩⟩
          let ρK : Env M 2 := (⟨fun _ => ξ, fun _ => ξ⟩ : Env M 1).push p
          let φK : BinarySchema 2 := {
            code := closedₛ .conj (.mem .newest (.bound 2))
              (.existsE (.existsE (.conj (kpair_m (.bound 1) (.bound 5) (.bound 3))
                (kpair_m (.bound 2) (.bound 1) .newest)))) }
          have hφK γ w : φK.denote ρK γ w ↔
              M.mem w p ∧ ∃ u z, KPair_d M u ξ γ ∧ KPair_d M w u z := by
            simp only [schema_eval, φK, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
              Formula.satisfies_exists_iff, kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
            rfl
          obtain_dep ⟨F, hFn, hF⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φK ρK
            (source := κ) (target := p)
            (fun γ hγ => by
              obtain_dep ⟨z, u, hKu, w, hCw, hwp⟩ := hAll γ hγ
              exact ⟨w, (hφK γ w).mpr ⟨hwp, u, z, hKu, (lcoll_kpair_iff_l hZF.1 I w u z).mp hCw⟩⟩)
            (fun γ _ w₁ w₂ h1 h2 => by
              obtain_dep ⟨hw₁, u₁, z₁, hKu1, hKw1⟩ := (hφK γ w₁).mp h1
              obtain_dep ⟨hw₂, u₂, z₂, hKu2, hKw2⟩ := (hφK γ w₂).mp h2
              have hu_eq := kpair_unique_l M hZF.1 hKu1 hKu2
              subst u₂
              have hFunp := ((hCol.1 p).mp hp.1).1
              have hz_eq := hFunp.2 u₁ z₁ z₂
                ⟨w₁, (lcoll_kpair_iff_l hZF.1 I w₁ u₁ z₁).mpr hKw1, hw₁⟩
                ⟨w₂, (lcoll_kpair_iff_l hZF.1 I w₂ u₁ z₂).mpr hKw2, hw₂⟩
              subst z₂
              exact kpair_unique_l M hZF.1 hKw1 hKw2)
            (fun _ w _ hw => ((hφK _ w).mp hw).1)
          have hInjK : M.IsSetInjectionFromTo I F κ p := by
            refine ⟨hFn, fun γ₁ γ₂ w h1 h2 => ?_⟩
            obtain_dep ⟨_, u₁, z₁, hKu1, hKw1⟩ := (hφK γ₁ w).mp ((hF γ₁ w).mp h1).2
            obtain_dep ⟨_, u₂, z₂, hKu2, hKw2⟩ := (hφK γ₂ w).mp ((hF γ₂ w).mp h2).2
            have hu_eq := (kpair_injective_l M hKw1 hKw2).1
            subst u₂
            exact (kpair_injective_l M hKu1 hKu2).2
          obtain_dep ⟨f_p, hf_p⟩ := ((hCol.1 p).mp hp.1).2.2
          exact hκ.not_cardinalLessOrEqual hKP
            (ZF.exists_compositionInjection hZF I hInjK hf_p)
        obtain_dep ⟨γ, hγ, hFree⟩ := hFreeEx
        obtain_dep ⟨u, hCu⟩ := I.total ξ γ
        have hKu := (lcoll_kpair_iff_l hZF.1 I u ξ γ).mp hCu
        have hFree' : ∀ z, ¬ M.PairMember I u z p := fun z hpz => hFree z ⟨u, hKu, hpz⟩
        obtain_dep ⟨q, hqB, hqp, hquy⟩ := lcoll_on_insert_l hZF hω hCol hp.1 hKu hξ hγ hy hFree'
        exact ⟨q, ⟨hqB, fun heq => KP.mem_irrefl_d hKP B (heq ▸ hqB), hqp⟩,
          (specD q).mpr ⟨hqB, γ, u, hγ, hKu, hquy⟩⟩
      obtain_dep ⟨p, hpG, hpD⟩ := hG.meets b hb D hdE
      obtain_dep ⟨_, γ, u, hγ, hKu, hpu⟩ := (specD p).mp hpD
      exact_pack ⟨p, γ, u, hpG, hγ, hKu, hpu⟩
    have hGnd : ∀ a, Gval_d M B R B G a (e a) := fun a =>
      let ⟨s, hs, _, _⟩ := zf_check_l M hZF (hG.proper b hb).1 a
      ⟨b, s, hb, hs, hv a s hs⟩
    obtain_dep ⟨G_set, hGset, _⟩ := hG.value_set_l hZF O e hGnd
    let ρC : Env E 2 := (⟨fun _ => e ξ, fun _ => e ξ⟩ : Env E 1).push G_set
    let φC : BinarySchema 2 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
        (.existsE (.existsE (.conj (kpair_m (.bound 1) (.bound 6) (.bound 4))
          (.conj (kpair_m .newest (.bound 1) (.bound 3)) (.mem .newest (.bound 2))))))) }
    have hφC γ' y' : φC.denote ρC γ' y' ↔
        ∃ p, E.mem p G_set ∧ ∃ u w, KPair_d E u (e ξ) γ' ∧ KPair_d E w u y' ∧ E.mem w p := by
      simp only [schema_eval, φC, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, kpair_sat_l E hE.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨F_col, hFCfn, hFCspec⟩ := ZF.exists_setFunctionFromTo_of_denote hEZF J_E φC ρC
      (source := e κ) (target := e ξ)
      (fun γ' hγ' => by
        obtain ⟨γ, hγ, rfl⟩ := (he κ γ').mp hγ'
        obtain_dep ⟨p, y, u, hpG, hyξ, hKu, w, hCw, hwp⟩ := hD_meets γ hγ
        have hKw := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
        exact ⟨e y, (hφC (e γ) (e y)).mpr ⟨e p, (hGset (e p)).mpr ⟨p, hpG, rfl⟩, e u, e w,
          image_kpair_l e he hKu, image_kpair_l e he hKw, (he p (e w)).mpr ⟨w, hwp, rfl⟩⟩⟩)
      (fun γ' hγ' y₁ y₂ h1 h2 => by
        obtain_dep ⟨p₁, hp₁G, u₁, w₁, hKu1, hKw1, hw₁⟩ := (hφC γ' y₁).mp h1
        obtain_dep ⟨p₂, hp₂G, u₂, w₂, hKu2, hKw2, hw₂⟩ := (hφC γ' y₂).mp h2
        have hu_eq := kpair_unique_l E hE.1 hKu1 hKu2
        subst u₂
        obtain ⟨q₁, hq₁G, rfl⟩ := (hGset p₁).mp hp₁G
        obtain ⟨q₂, hq₂G, rfl⟩ := (hGset p₂).mp hp₂G
        obtain_dep ⟨r, hrG, hrq₁, hrq₂⟩ := hG.directed q₁ q₂ hq₁G hq₂G
        have hq₁r := ((hCol.2.2 r q₁).mp hrq₁).2.2
        have hq₂r := ((hCol.2.2 r q₂).mp hrq₂).2.2
        obtain ⟨a₁, ha₁, rfl⟩ := (he q₁ w₁).mp hw₁
        obtain ⟨a₂, ha₂, rfl⟩ := (he q₂ w₂).mp hw₂
        obtain_dep ⟨u₀, y₁₀, hKa1, hu₀₁, hy₁₀⟩ := image_kpair_pull_l hKP hE.1 e hi he hKw1
        obtain_dep ⟨u₀', y₂₀, hKa2, hu₀₂, hy₂₀⟩ := image_kpair_pull_l hKP hE.1 e hi he hKw2
        have hu₀_eq := hi (hu₀₁.trans hu₀₂.symm)
        subst u₀'
        have hy_eq := ((hCol.1 r).mp (hG.proper r hrG).1).1.2 u₀ y₁₀ y₂₀
          ⟨a₁, (lcoll_kpair_iff_l hZF.1 I a₁ u₀ y₁₀).mpr hKa1, hq₁r a₁ ha₁⟩
          ⟨a₂, (lcoll_kpair_iff_l hZF.1 I a₂ u₀ y₂₀).mpr hKa2, hq₂r a₂ ha₂⟩
        exact hy₁₀.symm.trans (congrArg e hy_eq |>.trans hy₂₀))
      (fun _ y' _ hy => by
        obtain_dep ⟨p, hpG, u, w, hKu, hKw, hw⟩ := (hφC _ y').mp hy
        obtain ⟨q, hqG, rfl⟩ := (hGset p).mp hpG
        obtain ⟨w₀, hw₀q, rfl⟩ := (he q w).mp hw
        have hCondq := (hCol.1 q).mp (hG.proper q hqG).1
        obtain_dep ⟨u₀, y₀, hCw₀⟩ := hCondq.1.1 w₀ hw₀q
        have hKw₀ := (lcoll_kpair_iff_l hZF.1 I w₀ u₀ y₀).mp hCw₀
        have ⟨hequ, heqy⟩ := kpair_injective_l E (image_kpair_l e he hKw₀) hKw
        subst y'; subst u
        obtain_dep ⟨ξ₀, _, hKu₀, _, _, hy₀ξ₀⟩ := hCondq.2.1 u₀ y₀ ⟨w₀, hCw₀, hw₀q⟩
        have heqξ := hi (kpair_injective_l E (image_kpair_l e he hKu₀) hKu).1
        exact (he ξ (e y₀)).mpr ⟨y₀, heqξ ▸ hy₀ξ₀, rfl⟩)
    have hFCsurj : E.IsSetSurjectiveOnto J_E F_col (e κ) (e ξ) := fun y' hy' => by
      obtain ⟨y, hy, rfl⟩ := (he ξ y').mp hy'
      obtain_dep ⟨p, γ, u, hpG, hγ, hKu, w, hCw, hwp⟩ := hE_meets y hy
      have hKw := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
      exact ⟨e γ, (he κ (e γ)).mpr ⟨γ, hγ, rfl⟩, (hFCspec (e γ) (e y)).mpr
        ⟨(he κ (e γ)).mpr ⟨γ, hγ, rfl⟩, (hφC (e γ) (e y)).mpr
          ⟨e p, (hGset (e p)).mpr ⟨p, hpG, rfl⟩, e u, e w,
            image_kpair_l e he hKu, image_kpair_l e he hKw, (he p (e w)).mpr ⟨w, hwp, rfl⟩⟩⟩⟩
    exact ZFC.surjection_bound_l J_E hE hFCfn hFCsurj
  · exact ZF.exists_inclusionInjection hEZF J_E fun y hy => by
      obtain_dep ⟨x, hx, _⟩ := (he ξ y).mp hy
      exact False.elim (hne ⟨x, hx⟩)

end PreservationCollapse

section Factorization

private theorem lcoll_check_top_force_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) {b D V C T s₀ e₀ : M.Domain}
    (hb : M.mem b B) (hbz : b ≠ z) (hC : Check_d M b D C) (hT : Check_d M b V T)
    (hs₀ : Check_d M b e₀ s₀) (he₀ : M.mem e₀ D) (hTop : ∀ q, M.mem q D → Entry_d M q e₀ V) :
    Forces_d M B R z (top_m (.bound 1) (.bound 2) .newest) (top_env_l C T s₀) b := by
  let ρ₀ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b
  let ρ₁ : Env M 7 := ((ρ₀.push D).push V).push e₀
  let ρ : Env M 10 := ((ρ₁.push C).push T).push s₀
  let e : Fin 3 → Term 10 := Fin.cases (.bound 0) (Fin.cases (.bound 2) (fun _ => .bound 1))
  let φ : Formula 1 3 := top_m (.bound 1) (.bound 2) .newest
  let α : Formula 1 10 :=
    .conj (.mem (.bound 6) (.bound 9))
      (.conj (.neg (Formula.extensionalEq (.bound 6) (.bound 7)))
        (.conj (check_m (.bound 6) (.bound 5) (.bound 2))
          (.conj (check_m (.bound 6) (.bound 4) (.bound 1))
            (.conj (check_m (.bound 6) (.bound 3) (.bound 0))
              (.conj (.mem (.bound 3) (.bound 5))
                (.forallE (.imp (.mem .newest (.bound 6)) (entry_m .newest (.bound 4) (.bound 5)))))))))
  have hα : α.FreeClosed := by simp -implicitDefEqProofs [α, Definitional.Formula.FreeClosed]
  have raw (K : Structure.{u}) (hE : Extensional K) (η : Env K 10) : Formula.satisfies η α ↔
      K.mem (η.bound 6) (η.bound 9) ∧ η.bound 6 ≠ η.bound 7 ∧
      Check_d K (η.bound 6) (η.bound 5) (η.bound 2) ∧ Check_d K (η.bound 6) (η.bound 4) (η.bound 1) ∧
      Check_d K (η.bound 6) (η.bound 3) (η.bound 0) ∧ K.mem (η.bound 3) (η.bound 5) ∧
      ∀ q, K.mem q (η.bound 5) → Entry_d K q (η.bound 3) (η.bound 4) := by
    simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hE, check_sat_l K hE, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, entry_sat_l K hE, Definitional.Term.eval_newest]
    rfl
  have names : ∀ i, Name_d M B ((e i).eval ρ) :=
    Fin.cases (check_name_l M (check_range_l M hZF) hb hs₀)
      (Fin.cases (check_name_l M (check_range_l M hZF) hb hC)
        (fun _ => check_name_l M (check_range_l M hZF) hb hT))
  have hf := forces_of_generics_l φ (top_m_freeClosed _ _ _ rfl rfl rfl) α hα e
    (.bound 9) (.bound 8) (.bound 7) (.bound 6)
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
    (fun K hK η L _ _ _ hh U hU hpU ξ hξ => by
      obtain_dep ⟨_, _, hC', hT', hs', he', htop'⟩ := (raw K hK.1 η).mp hh
      obtain_dep ⟨f, hval, hmem, hinj⟩ := check_map_l L hK hU hpU
      have hCv := qval_unique_l (hval _ _ hC') (hξ 1)
      have hTv := qval_unique_l (hval _ _ hT') (hξ 2)
      have hsv := qval_unique_l (hval _ _ hs') (hξ 0)
      apply (top_sat_l (extension_ext_l L hK hU) ξ (.bound 1) (.bound 2) .newest).mpr
      change (extension_l K hK _ _ _ U).mem (ξ.bound 0) (ξ.bound 1) ∧
        ∀ q, (extension_l K hK _ _ _ U).mem q (ξ.bound 1) →
          Entry_d _ q (ξ.bound 0) (ξ.bound 2)
      rw [← hCv, ← hTv, ← hsv]
      refine ⟨(hmem (η.bound 5) (f (η.bound 3))).mpr ⟨η.bound 3, he', rfl⟩, fun q hq => ?_⟩
      obtain ⟨a, ha, rfl⟩ := (hmem (η.bound 5) q).mp hq
      exact (image_entry_iff_l f hinj hmem (KP.exists_pair (ZF.modelsKP hK))
        (extension_ext_l L hK hU) a (η.bound 3) (η.bound 4)).mp (htop' a ha))
    hZF ρ O names hb hbz ((raw M hZF.1 ρ).mpr ⟨hb, hbz, hC, hT, hs₀, he₀, hTop⟩)
  exact (forces_env_l hZF.1 φ (top_m_freeClosed _ _ _ rfl rfl rfl)
    ⟨fun i => (e i).eval ρ, ρ.free⟩ (top_env_l C T s₀)
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) b).mp hf

/-- `Coll(ω₁, < δ)` 因子分解的内部实现（附带 `G_α` 与 `G_δ` 在 `B_α` 上的一致性）。 -/
private theorem lcoll_factor_aux_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ α δ J_tail B_δ R_δ B_α R_α B_tail R_tail : M.Domain}
    (hω : M.IsOmega ω)
    (hSub : M.MemberSubset α δ)
    (hJ : ∀ ξ, M.mem ξ J_tail ↔ M.mem ξ δ ∧ ¬ M.mem ξ α)
    (hColδ : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColα : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ α B_α R_α)
    (hColT : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ J_tail B_tail R_tail)
    {G_δ : M.Domain → Prop} (hGδ : Generic_d M B_δ R_δ B_δ G_δ) :
    let hZF := ZFC.models_zf_l hZFC
    let E_δ := extension_l M hZF B_δ R_δ B_δ G_δ
    ∃ (G_α : M.Domain → Prop) (hGα : Generic_d M B_α R_α B_α G_α),
      let E_α := extension_l M hZF B_α R_α B_α G_α
      let hEα : E_α.Models ZFC := preserves_zfc_l (lcoll_on_order_l hZF hColα).1 hZFC hGα
      let J_α := kpair_interpretation_l E_α hEα.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEα)))
      ∃ (b_α : M.Domain) (_ : G_α b_α)
        (e_α : M.Domain → E_α.Domain)
        (_ : Function.Injective e_α)
        (_ : ∀ a y, E_α.mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
        (_ : ∀ a s, Check_d M b_α a s → Qval_d M B_α R_α B_α G_α s (e_α a))
        (_ : Cond_order_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail))
        (H_tail : E_α.Domain → Prop)
        (_ : Generic_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail),
        Lcoll_on_d J_α (e_α ω) (e_α κ) (e_α J_tail) (e_α B_tail) (e_α R_tail) ∧
        Closed_d J_α (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω) ∧
        Distributive_d (M := E_α) (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω) ∧
        Proper_d J_α (e_α ω) (e_α B_tail) (e_α R_tail) (e_α B_tail) ∧
        ∃ b_δ : M.Domain, G_δ b_δ ∧
          ∃ (e_δ : M.Domain → E_δ.Domain),
            (∀ a s, Check_d M b_δ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a)) ∧
            (∀ a y, E_δ.mem y (e_δ a) ↔ ∃ x, M.mem x a ∧ e_δ x = y) ∧
            Function.Injective e_δ ∧
            ∃ (b_T : E_α.Domain) (_ : H_tail b_T)
              (e_T : E_α.Domain → (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain),
              (∀ a s, Check_d E_α b_T a s →
                Qval_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail s (e_T a)) ∧
              (∀ a y, (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem y (e_T a) ↔
                ∃ x, E_α.mem x a ∧ e_T x = y) ∧
              Function.Injective e_T ∧
              ∃ φ : E_δ.Domain → (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain,
                (∀ x y, E_δ.mem x y ↔
                  (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem (φ x) (φ y)) ∧
                Function.Injective φ ∧ Function.Surjective φ ∧
                (∀ a, φ (e_δ a) = e_T (e_α a)) ∧
                (∀ q, M.mem q B_α → (G_α q ↔ G_δ q)) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨O_δ, e₀, he₀, he₀δ, hTopδ⟩ := lcoll_on_order_l hZF hColδ
  obtain_dep ⟨O_α, e₀α, he₀α', he₀αB, hTopα'⟩ := lcoll_on_order_l hZF hColα
  obtain_dep ⟨O_T, e₀T, he₀T', he₀TB, hTopT'⟩ := lcoll_on_order_l hZF hColT
  have heq_α : e₀α = e₀ := hZF.1.eq_of_same_members e₀α e₀ fun x => iff_of_false (he₀α' x) (he₀ x)
  have heq_T : e₀T = e₀ := hZF.1.eq_of_same_members e₀T e₀ fun x => iff_of_false (he₀T' x) (he₀ x)
  have he₀α : M.mem e₀ B_α := heq_α ▸ he₀αB
  have hTopα : ∀ p, M.mem p B_α → Entry_d M p e₀ R_α := fun p hp => heq_α ▸ hTopα' p hp
  have he₀T : M.mem e₀ B_tail := heq_T ▸ he₀TB
  have hTopT : ∀ p, M.mem p B_tail → Entry_d M p e₀ R_tail := fun p hp => heq_T ▸ hTopT' p hp
  obtain_dep ⟨C, R_prod, hProd, OP⟩ := product_order_l hZF O_α O_T
  let ρF : Env M 2 := (⟨fun _ => α, fun _ => α⟩ : Env M 1).push J_tail
  let φS : BinarySchema 2 := {
    code := closedₛ .existsE (.existsE (.conj (kpair_m (.bound 2) (.bound 1) .newest)
      (.conj (.forallE (.iff (.mem .newest (.bound 2))
          (.conj (.mem .newest (.bound 4))
            (.existsE (.existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
              (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 1) (.bound 10)))))))))))
        (.forallE (.iff (.mem .newest (.bound 1))
          (.conj (.mem .newest (.bound 4))
            (.existsE (.existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
              (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 1) (.bound 9)))))))))))))) }
  have hφS p c : φS.denote ρF p c ↔ ∃ p₁ p₂, KPair_d M c p₁ p₂ ∧
      (∀ w, M.mem w p₁ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α) ∧
      (∀ w, M.mem w p₂ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ J_tail) := by
    simp only [schema_eval, φS, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    dsimp only [ρF]
    rfl
  have hSplitCond p (hp : M.mem p B_δ) : ∃ p₁ p₂, M.mem p₁ B_α ∧ M.mem p₂ B_tail ∧
      (∀ w, M.mem w p₁ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α) ∧
      (∀ w, M.mem w p₂ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ J_tail) ∧
      (∀ w, M.mem w p ↔ M.mem w p₁ ∨ M.mem w p₂) := by
    let ψS : UnarySchema 2 := {
      code := closedₛ .existsE (.existsE (.existsE (.existsE
        (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
          (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 1) (.bound 5))))))) }
    obtain ⟨p₁, hp₁⟩ := ZF.separation_exists_d hZF ψS (⟨fun _ => α, fun _ => α⟩ : Env M 2) p
    obtain ⟨p₂, hp₂⟩ := ZF.separation_exists_d hZF ψS (⟨fun _ => J_tail, fun _ => J_tail⟩ : Env M 2) p
    have hψ (S : M.Domain) w : ψS.denote (⟨fun _ => S, fun _ => S⟩ : Env M 2) w ↔
        ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ S := by
      simp only [schema_eval, ψS, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair_sat_l M hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    have hp₁s w := (hp₁ w).trans (and_congr_right fun _ => hψ α w)
    have hp₂s w := (hp₂ w).trans (and_congr_right fun _ => hψ J_tail w)
    have hSubCond (S : M.Domain) {q} (hq : ∀ w, M.mem w q ↔ M.mem w p ∧
        ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ S) :
        Lcoll_on_cond_d I ω κ S q := by
      have hCondp := (hColδ.1 p).mp hp
      have hSubp : M.MemberSubset q p := fun w hw => ((hq w).mp hw).1
      let ⟨f_inc, hf_inc⟩ := ZF.exists_inclusionInjection hZF I hSubp
      let ⟨f_p, hf_p⟩ := hCondp.2.2
      refine ⟨⟨fun w hw => hCondp.1.1 w (hSubp w hw),
        fun u y₁ y₂ ⟨w₁, hC₁, hw₁⟩ ⟨w₂, hC₂, hw₂⟩ =>
          hCondp.1.2 u y₁ y₂ ⟨w₁, hC₁, hSubp w₁ hw₁⟩ ⟨w₂, hC₂, hSubp w₂ hw₂⟩⟩,
        fun u y ⟨w, hCw, hwq⟩ => ?_,
        ZF.exists_compositionInjection hZF I hf_inc hf_p⟩
      obtain_dep ⟨hwp, u', y', ξ, γ, hKw, hKu, hξS⟩ := (hq w).mp hwq
      have hKw' := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
      have ⟨hu_eq, _⟩ := kpair_injective_l M hKw hKw'
      obtain_dep ⟨ξ', γ', hKu', _, hγ, hyξ'⟩ := hCondp.2.1 u y ⟨w, hCw, hwp⟩
      have ⟨hξ_eq, _⟩ := kpair_injective_l M (hu_eq ▸ hKu) hKu'
      exact_pack ⟨ξ', γ', hKu', hξ_eq ▸ hξS, hγ, hyξ'⟩
    have hp₁B : M.mem p₁ B_α := (hColα.1 p₁).mpr (hSubCond α hp₁s)
    have hp₂B : M.mem p₂ B_tail := (hColT.1 p₂).mpr (hSubCond J_tail hp₂s)
    refine_pack ⟨p₁, p₂, hp₁B, hp₂B, hp₁s, hp₂s, fun w => ⟨fun hw => ?_, fun h => h.elim
      (fun h1 => ((hp₁s w).mp h1).1) (fun h2 => ((hp₂s w).mp h2).1)⟩⟩
    obtain_dep ⟨u, y, hCw⟩ := ((hColδ.1 p).mp hp).1.1 w hw
    obtain_dep ⟨ξ, γ, hKu, hξδ, _, _⟩ := ((hColδ.1 p).mp hp).2.1 u y ⟨w, hCw, hw⟩
    have hKw := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
    by_cases hξα : M.mem ξ α
    · exact Or.inl ((hp₁s w).mpr ⟨hw, u, y, ξ, γ, hKw, hKu, hξα⟩)
    · exact Or.inr ((hp₂s w).mpr ⟨hw, u, y, ξ, γ, hKw, hKu, (hJ ξ).mpr ⟨hξδ, hξα⟩⟩)
  obtain_dep ⟨F_split, hFs_fn, hFs_spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φS ρF
    (source := B_δ) (target := C)
    (fun p hp => by
      obtain_dep ⟨p₁, p₂, hp₁, hp₂, hs₁, hs₂, _⟩ := hSplitCond p hp
      obtain_dep ⟨c, hCc⟩ := I.total p₁ p₂
      exact ⟨c, (hφS p c).mpr ⟨p₁, p₂, (lcoll_kpair_iff_l hZF.1 I c p₁ p₂).mp hCc, hs₁, hs₂⟩⟩)
    (fun p _ c₁ c₂ h1 h2 => by
      obtain_dep ⟨p₁, p₂, hc1, hs1a, hs1b⟩ := (hφS p c₁).mp h1
      obtain_dep ⟨q₁, q₂, hc2, hs2a, hs2b⟩ := (hφS p c₂).mp h2
      have eq1 : p₁ = q₁ := hZF.1.eq_of_same_members p₁ q₁ fun w => (hs1a w).trans (hs2a w).symm
      have eq2 : p₂ = q₂ := hZF.1.eq_of_same_members p₂ q₂ fun w => (hs1b w).trans (hs2b w).symm
      subst q₁; subst q₂
      exact kpair_unique_l M hZF.1 hc1 hc2)
    (fun p c hp h => by
      obtain_dep ⟨p₁, p₂, hKc, hs₁, hs₂⟩ := (hφS p c).mp h
      obtain_dep ⟨q₁, q₂, hq₁, hq₂, hqs₁, hqs₂, _⟩ := hSplitCond p hp
      have eq1 : p₁ = q₁ := hZF.1.eq_of_same_members p₁ q₁ fun w => (hs₁ w).trans (hqs₁ w).symm
      have eq2 : p₂ = q₂ := hZF.1.eq_of_same_members p₂ q₂ fun w => (hs₂ w).trans (hqs₂ w).symm
      subst q₁; subst q₂
      exact (hProd.pair c).mpr ⟨p₁, hq₁, p₂, hq₂, hKc⟩)
  have hFs_entry p c : Entry_d M p c F_split ↔ M.mem p B_δ ∧ ∃ p₁ p₂, KPair_d M c p₁ p₂ ∧
      (∀ w, M.mem w p₁ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α) ∧
      (∀ w, M.mem w p₂ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ J_tail) :=
    (lcoll_pm_iff_l hZF.1 I F_split p c).symm.trans ((hFs_spec p c).trans (and_congr_right fun _ => hφS p c))
  have hFs_surj : M.IsSetSurjectiveOnto I F_split B_δ C := fun c hc => by
    obtain_dep ⟨p₁, hp₁, p₂, hp₂, hKc⟩ := (hProd.pair c).mp hc
    obtain_dep ⟨p, hp⟩ := KP.exists_unionOfTwo hKP p₁ p₂
    have hFun_p : M.IsSetFunction I p := by
      refine ⟨fun w hw => ?_, fun u y₁ y₂ h1 h2 => ?_⟩
      · rcases (hp w).mp hw with hw₁ | hw₂
        · exact ((hColα.1 p₁).mp hp₁).1.1 w hw₁
        · exact ((hColT.1 p₂).mp hp₂).1.1 w hw₂
      · obtain_dep ⟨w₁, hC₁, hw₁⟩ := h1
        obtain_dep ⟨w₂, hC₂, hw₂⟩ := h2
        rcases (hp w₁).mp hw₁ with hw₁₁ | hw₁₂ <;> rcases (hp w₂).mp hw₂ with hw₂₁ | hw₂₂
        · exact ((hColα.1 p₁).mp hp₁).1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁₁⟩ ⟨w₂, hC₂, hw₂₁⟩
        · obtain_dep ⟨ξ₁, _, hKu1, hξ₁, _, _⟩ := ((hColα.1 p₁).mp hp₁).2.1 u y₁ ⟨w₁, hC₁, hw₁₁⟩
          obtain_dep ⟨ξ₂, _, hKu2, hξ₂, _, _⟩ := ((hColT.1 p₂).mp hp₂).2.1 u y₂ ⟨w₂, hC₂, hw₂₂⟩
          have hξeq := (kpair_injective_l M hKu1 hKu2).1
          exact False.elim (((hJ ξ₂).mp hξ₂).2 (hξeq ▸ hξ₁))
        · obtain_dep ⟨ξ₁, _, hKu1, hξ₁, _, _⟩ := ((hColT.1 p₂).mp hp₂).2.1 u y₁ ⟨w₁, hC₁, hw₁₂⟩
          obtain_dep ⟨ξ₂, _, hKu2, hξ₂, _, _⟩ := ((hColα.1 p₁).mp hp₁).2.1 u y₂ ⟨w₂, hC₂, hw₂₁⟩
          have hξeq := (kpair_injective_l M hKu1 hKu2).1
          exact False.elim (((hJ ξ₁).mp hξ₁).2 (hξeq.symm ▸ hξ₂))
        · exact ((hColT.1 p₂).mp hp₂).1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁₂⟩ ⟨w₂, hC₂, hw₂₂⟩
    have hPairs_p : ∀ u y, M.PairMember I u y p →
        ∃ ξ γ, KPair_d M u ξ γ ∧ M.mem ξ δ ∧ M.mem γ κ ∧ M.mem y ξ := by
      rintro u y ⟨w, hCw, hwp⟩
      rcases (hp w).mp hwp with hw₁ | hw₂
      · obtain_dep ⟨ξ, γ, hKu, hξα, hγ, hy⟩ := ((hColα.1 p₁).mp hp₁).2.1 u y ⟨w, hCw, hw₁⟩
        exact_pack ⟨ξ, γ, hKu, hSub ξ hξα, hγ, hy⟩
      · obtain_dep ⟨ξ, γ, hKu, hξJ, hγ, hy⟩ := ((hColT.1 p₂).mp hp₂).2.1 u y ⟨w, hCw, hw₂⟩
        exact_pack ⟨ξ, γ, hKu, ((hJ ξ).mp hξJ).1, hγ, hy⟩
    have hpLe := lcoll_card_union_two_omega_l hZFC hω ((hColα.1 p₁).mp hp₁).2.2 ((hColT.1 p₂).mp hp₂).2.2 hp
    have hpB : M.mem p B_δ := (hColδ.1 p).mpr ⟨hFun_p, hPairs_p, hpLe⟩
    have hs₁ w : M.mem w p₁ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α := by
      constructor
      · intro hw₁
        obtain_dep ⟨u, y, hCw⟩ := ((hColα.1 p₁).mp hp₁).1.1 w hw₁
        obtain_dep ⟨ξ, γ, hKu, hξα, _, _⟩ := ((hColα.1 p₁).mp hp₁).2.1 u y ⟨w, hCw, hw₁⟩
        exact_pack ⟨(hp w).mpr (Or.inl hw₁), u, y, ξ, γ, (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw, hKu, hξα⟩
      · rintro ⟨hwp, u, y, ξ, γ, hKw, hKu, hξα⟩
        rcases (hp w).mp hwp with hw₁ | hw₂
        · exact hw₁
        · have hCw := (lcoll_kpair_iff_l hZF.1 I w u y).mpr hKw
          obtain_dep ⟨ξ', _, hKu', hξ', _, _⟩ := ((hColT.1 p₂).mp hp₂).2.1 u y ⟨w, hCw, hw₂⟩
          have hξeq := (kpair_injective_l M hKu hKu').1
          exact False.elim (((hJ ξ').mp hξ').2 (hξeq ▸ hξα))
    have hs₂ w : M.mem w p₂ ↔ M.mem w p ∧ ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ J_tail := by
      constructor
      · intro hw₂
        obtain_dep ⟨u, y, hCw⟩ := ((hColT.1 p₂).mp hp₂).1.1 w hw₂
        obtain_dep ⟨ξ, γ, hKu, hξJ, _, _⟩ := ((hColT.1 p₂).mp hp₂).2.1 u y ⟨w, hCw, hw₂⟩
        exact_pack ⟨(hp w).mpr (Or.inr hw₂), u, y, ξ, γ, (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw, hKu, hξJ⟩
      · rintro ⟨hwp, u, y, ξ, γ, hKw, hKu, hξJ⟩
        rcases (hp w).mp hwp with hw₁ | hw₂
        · have hCw := (lcoll_kpair_iff_l hZF.1 I w u y).mpr hKw
          obtain_dep ⟨ξ', _, hKu', hξ', _, _⟩ := ((hColα.1 p₁).mp hp₁).2.1 u y ⟨w, hCw, hw₁⟩
          have hξeq := (kpair_injective_l M hKu hKu').1
          exact False.elim (((hJ ξ).mp hξJ).2 (hξeq.symm ▸ hξ'))
        · exact hw₂
    exact ⟨p, hpB, (hFs_entry p c).mpr ⟨hpB, p₁, p₂, hKc, hs₁, hs₂⟩⟩
  have hFs_inj : ∀ p₁ p₂ c, Entry_d M p₁ c F_split → Entry_d M p₂ c F_split → p₁ = p₂ := by
    intro p₁ p₂ c h1 h2
    obtain_dep ⟨hp1B, a₁, b₁, hc1, hs1a, hs1b⟩ := (hFs_entry p₁ c).mp h1
    obtain_dep ⟨hp2B, a₂, b₂, hc2, hs2a, hs2b⟩ := (hFs_entry p₂ c).mp h2
    obtain_dep ⟨eqa, eqb⟩ := kpair_injective_l M hc1 hc2
    subst a₂; subst b₂
    obtain_dep ⟨q1a, q1b, _, _, hqs1a, hqs1b, hU1⟩ := hSplitCond p₁ hp1B
    obtain_dep ⟨q2a, q2b, _, _, hqs2a, hqs2b, hU2⟩ := hSplitCond p₂ hp2B
    have hq1a_eq : q1a = a₁ := hZF.1.eq_of_same_members q1a a₁ fun w => (hqs1a w).trans (hs1a w).symm
    have hq1b_eq : q1b = b₁ := hZF.1.eq_of_same_members q1b b₁ fun w => (hqs1b w).trans (hs1b w).symm
    have hq2a_eq : q2a = a₁ := hZF.1.eq_of_same_members q2a a₁ fun w => (hqs2a w).trans (hs2a w).symm
    have hq2b_eq : q2b = b₁ := hZF.1.eq_of_same_members q2b b₁ fun w => (hqs2b w).trans (hs2b w).symm
    rw [hq1a_eq, hq1b_eq] at hU1
    rw [hq2a_eq, hq2b_eq] at hU2
    exact hZF.1.eq_of_same_members p₁ p₂ fun w => (hU1 w).trans (hU2 w).symm
  have hFs_dom p c (hpc : Entry_d M p c F_split) :
      M.mem p B_δ ∧ p ≠ B_δ ∧ M.mem c C ∧ c ≠ C :=
    ⟨hFs_fn.input_mem_of_pairMember ((lcoll_pm_iff_l hZF.1 I F_split p c).mpr hpc),
     fun he => KP.mem_irrefl_d hKP B_δ (he ▸ hFs_fn.input_mem_of_pairMember ((lcoll_pm_iff_l hZF.1 I F_split p c).mpr hpc)),
     hFs_fn.output_mem_of_pairMember ((lcoll_pm_iff_l hZF.1 I F_split p c).mpr hpc),
     fun he => KP.mem_irrefl_d hKP C (he ▸ hFs_fn.output_mem_of_pairMember ((lcoll_pm_iff_l hZF.1 I F_split p c).mpr hpc))⟩
  have hFs_total : ∀ p, M.mem p B_δ → p ≠ B_δ → ∃ c, Entry_d M p c F_split :=
    fun p hp _ => (hFs_fn.2.2 p hp).imp fun _ h => (lcoll_pm_iff_l hZF.1 I F_split p _).mpr h.2
  have hFs_order : ∀ p q c₁ c₂, Entry_d M p c₁ F_split → Entry_d M q c₂ F_split →
      (Entry_d M c₁ c₂ R_prod ↔ Entry_d M p q R_δ) := by
    intro p q c₁ c₂ hpc hqc
    obtain_dep ⟨hpB, p₁, p₂, hc1, hp1a, hp1b⟩ := (hFs_entry p c₁).mp hpc
    obtain_dep ⟨hqB, q₁, q₂, hc2, hq1a, hq1b⟩ := (hFs_entry q c₂).mp hqc
    obtain_dep ⟨_, _, hp₁B, hp₂B, hs1a, hs1b, _⟩ := hSplitCond p hpB
    obtain_dep ⟨_, _, hq₁B, hq₂B, hs2a, hs2b, hUq⟩ := hSplitCond q hqB
    have heq_p1 := hZF.1.eq_of_same_members p₁ _ fun x => (hp1a x).trans (hs1a x).symm
    have heq_p2 := hZF.1.eq_of_same_members p₂ _ fun x => (hp1b x).trans (hs1b x).symm
    have heq_q1 := hZF.1.eq_of_same_members q₁ _ fun x => (hq1a x).trans (hs2a x).symm
    have heq_q2 := hZF.1.eq_of_same_members q₂ _ fun x => (hq1b x).trans (hs2b x).symm
    have hc1' := (hProd.pair c₁).mpr ⟨p₁, heq_p1 ▸ hp₁B, p₂, heq_p2 ▸ hp₂B, hc1⟩
    have hc2' := (hProd.pair c₂).mpr ⟨q₁, heq_q1 ▸ hq₁B, q₂, heq_q2 ▸ hq₂B, hc2⟩
    refine (hProd.pair_order_l hZF hc1' hc2' hc1 hc2).trans ?_
    refine ⟨fun ⟨h1, h2⟩ => (hColδ.2.2 p q).mpr ⟨hpB, hqB, fun w hw => ?_⟩,
      fun hpq => ⟨(hColα.2.2 p₁ q₁).mpr ⟨(hProd.components_l hZF hc1' hc1).1,
        (hProd.components_l hZF hc2' hc2).1, fun w hw => ?_⟩,
        (hColT.2.2 p₂ q₂).mpr ⟨(hProd.components_l hZF hc1' hc1).2,
        (hProd.components_l hZF hc2' hc2).2, fun w hw => ?_⟩⟩⟩
    · have hsub1 := ((hColα.2.2 p₁ q₁).mp h1).2.2
      have hsub2 := ((hColT.2.2 p₂ q₂).mp h2).2.2
      rcases (hUq w).mp hw with hw₁ | hw₂
      · exact ((hp1a w).mp (hsub1 w ((hq1a w).mpr ((hs2a w).mp hw₁)))).1
      · exact ((hp1b w).mp (hsub2 w ((hq1b w).mpr ((hs2b w).mp hw₂)))).1
    · obtain_dep ⟨hwq, hrest⟩ := (hq1a w).mp hw
      exact (hp1a w).mpr ⟨((hColδ.2.2 p q).mp hpq).2.2 w hwq, hrest⟩
    · obtain_dep ⟨hwq, hrest⟩ := (hq1b w).mp hw
      exact (hp1b w).mpr ⟨((hColδ.2.2 p q).mp hpq).2.2 w hwq, hrest⟩
  have hDense_split : Dense_embed_d M B_δ R_δ B_δ C R_prod C F_split := by
    refine ⟨{
      graph := hFs_fn.1.1
      total := hFs_total
      domain := hFs_dom
      functional := fun p c₁ c₂ h1 h2 =>
        hFs_fn.1.2 p c₁ c₂ ((lcoll_pm_iff_l hZF.1 I F_split p c₁).mpr h1) ((lcoll_pm_iff_l hZF.1 I F_split p c₂).mpr h2)
      injective := hFs_inj
      order := hFs_order
      compat := fun p q c₁ c₂ hpc hqc => by
        constructor
        · rintro ⟨r, hr, hrc⟩
          obtain_dep ⟨p₀, hp₀, hp₀r⟩ := hFs_surj r hr.1
          have hp₀r' := (lcoll_pm_iff_l hZF.1 I F_split p₀ r).mpr hp₀r
          exact ⟨p₀, ⟨hp₀, fun he => KP.mem_irrefl_d hKP B_δ (he ▸ hp₀),
            (hFs_order p₀ p r c₁ hp₀r' hpc).mp hr.2.2⟩, (hFs_order p₀ q r c₂ hp₀r' hqc).mp hrc⟩
        · rintro ⟨p₀, hp₀, hp₀q⟩
          obtain_dep ⟨r, hr⟩ := hFs_total p₀ hp₀.1 hp₀.2.1
          have hr_dom := hFs_dom p₀ r hr
          exact ⟨r, ⟨hr_dom.2.2.1, hr_dom.2.2.2, (hFs_order p₀ p r c₁ hr hpc).mpr hp₀.2.2⟩,
            (hFs_order p₀ q r c₂ hr hqc).mpr hp₀q⟩
      reduction := fun c hc _ => by
        obtain_dep ⟨p, hp, hpc⟩ := hFs_surj c hc
        have hpc' := (lcoll_pm_iff_l hZF.1 I F_split p c).mpr hpc
        refine ⟨p, hp, fun he => KP.mem_irrefl_d hKP B_δ (he ▸ hp), fun q d hqd hqp => ?_⟩
        have hd := hFs_dom q d hqd
        exact ⟨d, ⟨hd.2.2.1, hd.2.2.2, (hFs_order q p d c hqd hpc').mpr hqp⟩, OP.refl d hd.2.2.1⟩ },
      fun c hc hcz => by
        obtain_dep ⟨p, hp, hpc⟩ := hFs_surj c hc
        exact ⟨p, c, hp, fun he => KP.mem_irrefl_d hKP B_δ (he ▸ hp),
          (lcoll_pm_iff_l hZF.1 I F_split p c).mpr hpc, hc, hcz, OP.refl c hc⟩⟩
  let K_prod := Push_generic_d M F_split C R_prod G_δ
  have hPush_split := dense_push_generic_l O_δ OP hZF hDense_split hGδ
  have hK : Generic_d M C R_prod C K_prod := hPush_split.1
  have he₀Gδ : G_δ e₀ := by
    obtain_dep ⟨b, hb⟩ := hGδ.inhabited
    exact hGδ.upward b e₀ hb he₀δ (hTopδ b (hGδ.proper b hb).1)
  obtain ⟨c₀, hc₀_code⟩ := I.total e₀ e₀
  have hc₀_pair := (lcoll_kpair_iff_l hZF.1 I c₀ e₀ e₀).mp hc₀_code
  have hc₀_entry : Entry_d M e₀ c₀ F_split := (hFs_entry e₀ c₀).mpr
    ⟨he₀δ, e₀, e₀, hc₀_pair,
      fun w => ⟨fun h => False.elim (he₀ w h), fun h => False.elim (he₀ w h.1)⟩,
      fun w => ⟨fun h => False.elim (he₀ w h), fun h => False.elim (he₀ w h.1)⟩⟩
  have hc₀C : M.mem c₀ C := (hFs_dom e₀ c₀ hc₀_entry).2.2.1
  have he₀KC : K_prod c₀ := ⟨hc₀C, e₀, c₀, he₀Gδ, hc₀_entry, OP.refl c₀ hc₀C⟩
  obtain_dep ⟨e_δ, hv_δ, he_δ, hi_δ⟩ := check_map_l O_δ hZF hGδ he₀Gδ
  obtain_dep ⟨e_C, hv_C, he_C, hi_C⟩ := check_map_l OP hZF hK he₀KC
  have hK_eq : Pull_generic_d M F_split K_prod = G_δ := funext fun p => propext (hPush_split.2 p)
  have hIso₁_gen : ∀ (G' : M.Domain → Prop), G' = Pull_generic_d M F_split K_prod →
      let E' := extension_l M hZF B_δ R_δ B_δ G'
      ∃ φ₁ : E'.Domain → (extension_l M hZF C R_prod C K_prod).Domain,
        (∀ x y, E'.mem x y ↔ (extension_l M hZF C R_prod C K_prod).mem (φ₁ x) (φ₁ y)) ∧
        Function.Injective φ₁ ∧ Function.Surjective φ₁ ∧
        ∀ (eG : M.Domain → E'.Domain),
          (∀ a s, Check_d M e₀ a s → Qval_d M B_δ R_δ B_δ G' s (eG a)) →
          ∀ a, φ₁ (eG a) = e_C a := by
    intro G' hEq; subst hEq
    obtain_dep ⟨φ₁, _, hmem, hinj, hsurj, hgrd⟩ := dense_extension_iso_l O_δ OP hZF hDense_split hK
    exact ⟨φ₁, hmem, hinj, hsurj, fun eG hvG a =>
      hgrd e₀ c₀ ((hPush_split.2 e₀).mpr he₀Gδ) he₀KC hc₀_entry eG e_C hvG
        (check_map_change_l OP hZF hK he₀KC he₀KC e_C hv_C) a⟩
  obtain_dep ⟨φ₁, φ₁_mem, φ₁_inj, φ₁_surj, φ₁_grd⟩ := hIso₁_gen G_δ hK_eq.symm
  obtain_dep ⟨A_T, hA_chk, hA_name, _⟩ := zf_check_l M hZF he₀α B_tail
  obtain_dep ⟨ν_T, hν_chk, hν_name, _⟩ := zf_check_l M hZF he₀α R_tail
  obtain_dep ⟨s₀_T, hs₀_chk, hs₀_name, _⟩ := zf_check_l M hZF he₀α e₀
  have hne_α : e₀ ≠ B_α := fun he => KP.mem_irrefl_d hKP B_α (he ▸ he₀α)
  have hPre := check_preord_force_l O_α hZF he₀α hA_chk hν_chk ⟨O_T.refl, O_T.trans⟩
    (below_refl_l O_α he₀α hne_α)
  have hf_top := lcoll_check_top_force_l O_α hZF he₀α hne_α hA_chk hν_chk hs₀_chk he₀T hTopT
  obtain_dep ⟨W, D_two, E_two, hStep, OD, _, _, _, hxD_top, hTop_two⟩ :=
    two_step_pointed_l O_α hZF hA_name hν_name hs₀_name he₀α hne_α hPre hf_top
  obtain_dep ⟨F_step, _, hMap_spec, hMap_step⟩ :=
    hProd.step_map_l hZF O_α O_T he₀α hTopα hA_chk hν_chk hStep OD
  obtain_dep ⟨hK_two, hMiso_C_two⟩ := hMap_step.push_extension_l hZF OP OD hxD_top hTop_two hK
  let K_two := Model.Forcing.Internal.Push_generic_d D_two E_two F_step K_prod
  obtain_dep ⟨φ₂, φ₂_mem, φ₂_inj, φ₂_surj, hφ₂_val⟩ := hMiso_C_two
  have hGα : Generic_d M B_α R_α B_α (First_generic_d M B_α R_α K_two) :=
    two_step_generic_l O_α hZF hStep OD hν_name hK_two
  let G_α := First_generic_d M B_α R_α K_two
  have he₀Gα : G_α e₀ := by
    obtain_dep ⟨q, hq⟩ := hGα.inhabited
    exact hGα.upward q e₀ hq he₀α (hTopα q (hGα.proper q hq).1)
  obtain_dep ⟨e_α, hv_α, he_α, hi_α⟩ := check_map_l O_α hZF hGα he₀Gα
  let E_α := extension_l M hZF B_α R_α B_α G_α
  have hEα : E_α.Models ZFC := preserves_zfc_l O_α hZFC hGα
  let hEαZF := ZFC.models_zf_l hEα
  let hEαKP := ZF.modelsKP hEαZF
  let J_α := kpair_interpretation_l E_α hEα.1 (KP.exists_pair hEαKP)
  have hO_tail : Cond_order_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) :=
    image_cond_order_l hKP hEα.1 e_α hi_α he_α O_T
  let H_tail := Second_generic_d M hZF B_α R_α B_α G_α K_two (e_α B_tail) (e_α R_tail)
  have hH_tail : Generic_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail :=
    two_step_second_l O_α hZF hStep OD hPre hK_two (hv_α B_tail A_T hA_chk) (hv_α R_tail ν_T hν_chk)
  have he₀Htail : H_tail (e_α e₀) := by
    obtain_dep ⟨b, hb⟩ := hH_tail.inhabited
    obtain ⟨p, hp, rfl⟩ := (he_α B_tail b).mp (hH_tail.proper b hb).1
    have hTopE := (image_entry_iff_l e_α hi_α he_α (KP.exists_pair hKP) hEα.1 p e₀ R_tail).mp (hTopT p hp)
    exact hH_tail.upward (e_α p) (e_α e₀) hb ((he_α B_tail (e_α e₀)).mpr ⟨e₀, he₀T, rfl⟩) hTopE
  obtain_dep ⟨e_T, hv_T, he_T, hi_T⟩ := check_map_l hO_tail hEαZF hH_tail he₀Htail
  have hK_two_eq : K_two = Compose_generic_d M B_α R_α B_α D_two G_α H_tail := funext fun x =>
    propext (two_step_recover_l O_α hZF hStep OD hK_two (hv_α B_tail A_T hA_chk) (hv_α R_tail ν_T hν_chk) x)
  have hIso₃_gen : ∀ (K' : M.Domain → Prop), K' = Compose_generic_d M B_α R_α B_α D_two G_α H_tail →
      let E' := extension_l M hZF D_two E_two D_two K'
      let E_T := extension_l E_α hEαZF (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail
      ∃ φ₃ : E'.Domain → E_T.Domain,
        (∀ x y, E'.mem x y ↔ E_T.mem (φ₃ x) (φ₃ y)) ∧
        Function.Injective φ₃ ∧ Function.Surjective φ₃ ∧
        ∀ x a, Gval_d M D_two E_two D_two K' x a ↔
          Gval_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail (e_α x) (φ₃ a) := by
    intro K' hEq; subst hEq
    obtain_dep ⟨φ₃, hVal₃, hmem₃, hinj₃, hsurj₃⟩ :=
      two_step_iso_l O_α hZF hGα hStep OD (hv_α B_tail A_T hA_chk) (hv_α R_tail ν_T hν_chk)
        (fun _ _ _ _ => Iff.rfl) hO_tail hH_tail he₀Gα
    exact ⟨φ₃, hmem₃, hinj₃, hsurj₃,
      curry_ground_l O_α hZF hGα hStep hO_tail hH_tail (hK_two_eq ▸ hK_two) φ₃ hVal₃ hinj₃ he₀Gα e_α hv_α⟩
  obtain_dep ⟨φ₃, φ₃_mem, φ₃_inj, φ₃_surj, hφ₃_val⟩ := hIso₃_gen K_two hK_two_eq
  have hDist_α := (lcoll_on_closed_l hZFC hω hColα).2.1
  have hω_Eα : E_α.IsOmega (e_α ω) :=
    image_omega_l (hEN := hEα.1) e_α hi_α he_α hZF (internal_foundation_l O_α hZF hGα) hω
      (fun T => KP.difference_exists_d hEαKP T (e_α ω))
  obtain_dep ⟨UJ, hUJ⟩ := KP.exists_union hKP J_tail
  obtain ⟨PT₁, hPT₁⟩ := ZF.exists_cartesianProduct hZF I J_tail κ
  obtain ⟨PT₂, hPT₂⟩ := ZF.exists_cartesianProduct hZF I PT₁ UJ
  have hCol_tail_E : Lcoll_on_d J_α (e_α ω) (e_α κ) (e_α J_tail) (e_α B_tail) (e_α R_tail) := by
    refine ⟨fun p' => ⟨?_, ?_⟩, fun v' hv' => ?_, fun p' q' => ?_⟩
    · intro hp'
      obtain ⟨p, hp, rfl⟩ := (he_α B_tail p').mp hp'
      have hpCond := (hColT.1 p).mp hp
      refine ⟨⟨fun w' hw' => ?_, fun u' y₁' y₂' h1 h2 => ?_⟩,
        fun u' y' huy' => ?_,
        let ⟨f, hf⟩ := hpCond.2.2
        ⟨e_α f, image_injection_l (hEM := hZF.1) (hPM := KP.exists_pair hKP)
          (hEN := hEα.1) (hPN := KP.exists_pair hEαKP) e_α hi_α he_α hf⟩⟩
      · obtain ⟨w, hw, rfl⟩ := (he_α p w').mp hw'
        obtain_dep ⟨u, y, hCw⟩ := hpCond.1.1 w hw
        have hKw := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
        exact ⟨e_α u, e_α y, (lcoll_kpair_iff_l hEα.1 J_α (e_α w) (e_α u) (e_α y)).mpr (image_kpair_l e_α he_α hKw)⟩
      · obtain_dep ⟨u₁, y₁, h1', rfl, rfl⟩ :=
          (image_entries_l e_α he_α hpCond.1.1 u' y₁').mp ((lcoll_pm_iff_l hEα.1 J_α (e_α p) u' y₁').mp h1)
        obtain_dep ⟨u₂, y₂, h2', hu, rfl⟩ :=
          (image_entries_l e_α he_α hpCond.1.1 (e_α u₁) y₂').mp ((lcoll_pm_iff_l hEα.1 J_α (e_α p) (e_α u₁) y₂').mp h2)
        have hueq := hi_α hu
        subst u₂
        rw [hpCond.1.2 u₁ y₁ y₂ ((lcoll_pm_iff_l hZF.1 I p u₁ y₁).mpr h1') ((lcoll_pm_iff_l hZF.1 I p u₁ y₂).mpr h2')]
      · obtain_dep ⟨u, y, huy, rfl, rfl⟩ :=
          (image_entries_l e_α he_α hpCond.1.1 u' y').mp ((lcoll_pm_iff_l hEα.1 J_α (e_α p) u' y').mp huy')
        obtain_dep ⟨ξ, γ, hKu, hξ, hγ, hy⟩ := hpCond.2.1 u y ((lcoll_pm_iff_l hZF.1 I p u y).mpr huy)
        exact_pack ⟨e_α ξ, e_α γ, image_kpair_l e_α he_α hKu,
          (he_α J_tail (e_α ξ)).mpr ⟨ξ, hξ, rfl⟩,
          (he_α κ (e_α γ)).mpr ⟨γ, hγ, rfl⟩, (he_α ξ (e_α y)).mpr ⟨y, hy, rfl⟩⟩
    · intro hp'Cond
      have hSub_p' : E_α.MemberSubset p' (e_α PT₂) := fun w' hw' => by
        obtain_dep ⟨u', y', hCw'⟩ := hp'Cond.1.1 w' hw'
        obtain_dep ⟨ξ', γ', hKu', hξ', hγ', hy'⟩ := hp'Cond.2.1 u' y' ⟨w', hCw', hw'⟩
        obtain ⟨ξ, hξ, rfl⟩ := (he_α J_tail ξ').mp hξ'
        obtain ⟨γ, hγ, rfl⟩ := (he_α κ γ').mp hγ'
        obtain ⟨y, hy, rfl⟩ := (he_α ξ y').mp hy'
        obtain_dep ⟨u, hKu⟩ := I.total ξ γ
        have hKu₀ := (lcoll_kpair_iff_l hZF.1 I u ξ γ).mp hKu
        have hueq : e_α u = u' := kpair_unique_l E_α hEα.1 (image_kpair_l e_α he_α hKu₀) hKu'
        subst u'
        obtain_dep ⟨w, hCw⟩ := I.total u y
        have hKw := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
        have hweq : e_α w = w' := kpair_unique_l E_α hEα.1
          (image_kpair_l e_α he_α hKw) ((lcoll_kpair_iff_l hEα.1 J_α w' (e_α u) (e_α y)).mp hCw')
        subst w'
        have huPT₁ : M.mem u PT₁ := (hPT₁ u).mpr ⟨ξ, hξ, γ, hγ, hKu⟩
        have hyU : M.mem y UJ := (hUJ y).mpr ⟨ξ, hξ, hy⟩
        exact (he_α PT₂ (e_α w)).mpr ⟨w, (hPT₂ w).mpr ⟨u, huPT₁, y, hyU, hCw⟩, rfl⟩
      obtain_dep ⟨p, _, hpLe, rfl⟩ :=
        no_new_countable_l O_α hZF hGα hω hDist_α he₀Gα e_α hv_α he_α hSub_p' hp'Cond.2.2
      have hp_codes : ∀ w, M.mem w p → ∃ u y, I.Codes w u y := fun w hw => by
        obtain_dep ⟨u', y', hCw'⟩ := hp'Cond.1.1 (e_α w) ((he_α p (e_α w)).mpr ⟨w, hw, rfl⟩)
        obtain_dep ⟨u, y, hKw, _, _⟩ := image_kpair_pull_l hKP hEα.1 e_α hi_α he_α
          ((lcoll_kpair_iff_l hEα.1 J_α (e_α w) u' y').mp hCw')
        exact ⟨u, y, (lcoll_kpair_iff_l hZF.1 I w u y).mpr hKw⟩
      have hFun_p : M.IsSetFunction I p := by
        refine ⟨hp_codes, fun u y₁ y₂ h1 h2 => ?_⟩
        · have he1 := (lcoll_pm_iff_l hEα.1 J_α (e_α p) (e_α u) (e_α y₁)).mpr
            ((image_entries_l e_α he_α hp_codes (e_α u) (e_α y₁)).mpr
              ⟨u, y₁, (lcoll_pm_iff_l hZF.1 I p u y₁).mp h1, rfl, rfl⟩)
          have he2 := (lcoll_pm_iff_l hEα.1 J_α (e_α p) (e_α u) (e_α y₂)).mpr
            ((image_entries_l e_α he_α hp_codes (e_α u) (e_α y₂)).mpr
              ⟨u, y₂, (lcoll_pm_iff_l hZF.1 I p u y₂).mp h2, rfl, rfl⟩)
          exact hi_α (hp'Cond.1.2 (e_α u) (e_α y₁) (e_α y₂) he1 he2)
      have hPairs_p : ∀ u y, M.PairMember I u y p →
          ∃ ξ γ, KPair_d M u ξ γ ∧ M.mem ξ J_tail ∧ M.mem γ κ ∧ M.mem y ξ := by
        rintro u y ⟨w, hCw, hwp⟩
        have hKw := (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw
        have hCw' := (lcoll_kpair_iff_l hEα.1 J_α (e_α w) (e_α u) (e_α y)).mpr (image_kpair_l e_α he_α hKw)
        obtain_dep ⟨ξ', γ', hKu', hξ', hγ', hy'⟩ :=
          hp'Cond.2.1 (e_α u) (e_α y) ⟨e_α w, hCw', (he_α p (e_α w)).mpr ⟨w, hwp, rfl⟩⟩
        obtain ⟨ξ, hξ, rfl⟩ := (he_α J_tail ξ').mp hξ'
        obtain ⟨γ, hγ, rfl⟩ := (he_α κ γ').mp hγ'
        obtain_dep ⟨y₀, hy₀, heqy⟩ := (he_α ξ (e_α y)).mp hy'
        have rfly := hi_α heqy
        obtain_dep ⟨ξ₀, γ₀, hKu₀, eq₁, eq₂⟩ := image_kpair_pull_l hKP hEα.1 e_α hi_α he_α hKu'
        have rflξ := hi_α eq₁
        have rflγ := hi_α eq₂
        exact_pack ⟨ξ, γ, rflξ ▸ rflγ ▸ hKu₀, hξ, hγ, rfly ▸ hy₀⟩
      exact (he_α B_tail (e_α p)).mpr ⟨p, (hColT.1 p).mpr ⟨hFun_p, hPairs_p, hpLe⟩, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := (he_α R_tail v').mp hv'
      obtain_dep ⟨p, q, hKv⟩ := hColT.2.1 v hv
      exact ⟨e_α p, e_α q, image_kpair_l e_α he_α hKv⟩
    · constructor
      · intro hp'q'
        obtain_dep ⟨w, hKw, hwR⟩ := hp'q'
        obtain ⟨v, hvR, rfl⟩ := (he_α R_tail w).mp hwR
        obtain_dep ⟨p, q, hKv, rfl, rfl⟩ := image_kpair_pull_l hKP hEα.1 e_α hi_α he_α hKw
        have hpq := (hColT.2.2 p q).mp ⟨v, hKv, hvR⟩
        exact ⟨(he_α B_tail (e_α p)).mpr ⟨p, hpq.1, rfl⟩, (he_α B_tail (e_α q)).mpr ⟨q, hpq.2.1, rfl⟩,
          fun x' hx' => by
            obtain ⟨x, hx, rfl⟩ := (he_α q x').mp hx'
            exact (he_α p (e_α x)).mpr ⟨x, hpq.2.2 x hx, rfl⟩⟩
      · rintro ⟨hp'B, hq'B, hsub'⟩
        obtain ⟨p, hpB, rfl⟩ := (he_α B_tail p').mp hp'B
        obtain ⟨q, hqB, rfl⟩ := (he_α B_tail q').mp hq'B
        have hsub : M.MemberSubset q p := fun x hx => by
          obtain_dep ⟨x₀, hx₀, heqx⟩ := (he_α p (e_α x)).mp (hsub' (e_α x) ((he_α q (e_α x)).mpr ⟨x, hx, rfl⟩))
          exact hi_α heqx ▸ hx₀
        exact (image_entry_iff_l e_α hi_α he_α (KP.exists_pair hKP) hEα.1 p q R_tail).mp
          ((hColT.2.2 p q).mpr ⟨hpB, hqB, hsub⟩)
  obtain_dep ⟨hTail_closed, hTail_dist, hTail_proper⟩ := lcoll_on_closed_l hEα hω_Eα hCol_tail_E
  have hSplit_sub : ∀ q, M.mem q B_α → ∃ c_q, KPair_d M c_q q e₀ ∧ Entry_d M q c_q F_split := by
    intro q hqα
    obtain_dep ⟨c_q, hc_q⟩ := I.total q e₀
    have hc_pair := (lcoll_kpair_iff_l hZF.1 I c_q q e₀).mp hc_q
    have hqδ : M.mem q B_δ := by
      have hqc := (hColα.1 q).mp hqα
      exact (hColδ.1 q).mpr ⟨hqc.1, fun u y huy =>
        let ⟨ξ, γ, hKu, hξα, hγ, hy⟩ := hqc.2.1 u y huy
        ⟨ξ, γ, hKu, hSub ξ hξα, hγ, hy⟩, hqc.2.2⟩
    refine ⟨c_q, hc_pair, (hFs_entry q c_q).mpr ⟨hqδ, q, e₀, hc_pair, fun w => ?_, fun w => ?_⟩⟩
    · refine ⟨fun hw => ⟨hw, ?_⟩, And.left⟩
      have hqc := (hColα.1 q).mp hqα
      obtain_dep ⟨u, y, hCw⟩ := hqc.1.1 w hw
      obtain_dep ⟨ξ, γ, hKu, hξα, _, _⟩ := hqc.2.1 u y ⟨w, hCw, hw⟩
      exact_pack ⟨u, y, ξ, γ, (lcoll_kpair_iff_l hZF.1 I w u y).mp hCw, hKu, hξα⟩
    · exact ⟨fun h => (he₀ w h).elim, fun hw => by
        obtain_dep ⟨hwq, u, y, ξ, γ, hKw, hKu, hξJ⟩ := hw
        have hqc := (hColα.1 q).mp hqα
        have hCw := (lcoll_kpair_iff_l hZF.1 I w u y).mpr hKw
        obtain_dep ⟨ξ', _, hKu', hξ', _, _⟩ := hqc.2.1 u y ⟨w, hCw, hwq⟩
        have hEq := (kpair_injective_l M hKu hKu').1
        exact False.elim (((hJ ξ).mp hξJ).2 (hEq ▸ hξ'))⟩
  have hGα_agree : ∀ q, M.mem q B_α → (G_α q ↔ G_δ q) := by
    intro q hqα
    have hTo : ∀ r, M.mem r B_α → G_δ r → G_α r := by
      intro r hrα hrG
      obtain_dep ⟨c_r, hc_pair, hr_split⟩ := hSplit_sub r hrα
      have hc_C : M.mem c_r C := (hProd.pair c_r).mpr ⟨r, hrα, e₀, he₀T, hc_pair⟩
      have hc_K : K_prod c_r := ⟨hc_C, r, c_r, hrG, hr_split, OP.refl c_r hc_C⟩
      obtain_dep ⟨t, ht⟩ := I.total r s₀_T
      have hct : Entry_d M c_r t F_step := (hMap_spec c_r t).mpr ⟨hc_C, r, e₀, s₀_T, hc_pair, hs₀_chk, ht⟩
      have htD : M.mem t D_two := (hMap_step.domain c_r t hct).2.1
      have htK : K_two t := ⟨htD, c_r, t, hc_K, hct, OD.refl t htD⟩
      exact_pack ⟨hrα, t, r, s₀_T, htK, ht, O_α.refl r hrα⟩
    constructor
    · intro hqGα
      let ρD : Env M 4 := (((⟨fun _ => B_δ, fun _ => B_δ⟩ : Env M 1).push R_δ).push B_δ).push q
      let φD : UnarySchema 4 := {
        code := closedₛ .disj (entry_m .newest (.bound 1) (.bound 3))
          (.neg (.existsE (.conj (below_m (.bound 5) (.bound 4) (.bound 3) .newest (.bound 1))
            (entry_m .newest (.bound 2) (.bound 4))))) }
      obtain_dep ⟨Dq, hDq'⟩ := ZF.separation_exists_d hZF φD ρD B_δ
      have hDq p : M.mem p Dq ↔ M.mem p B_δ ∧
          (Entry_d M p q R_δ ∨ ¬ ∃ r, Below_d M B_δ R_δ B_δ r p ∧ Entry_d M r q R_δ) := by
        refine (hDq' p).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φD, ρD, Formula.satisfies_disj_iff, entry_sat_l M hZF.1,
          Formula.satisfies_neg_iff, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          below_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      have hDq_dense : Dense_d M B_δ R_δ B_δ (fun p => M.mem p Dq) e₀ := by
        intro p hp
        by_cases h : ∃ r, Below_d M B_δ R_δ B_δ r p ∧ Entry_d M r q R_δ
        · obtain_dep ⟨r, hr, hrq⟩ := h
          exact ⟨r, hr, (hDq r).mpr ⟨hr.1, Or.inl hrq⟩⟩
        · exact ⟨p, below_refl_l O_δ hp.1 hp.2.1, (hDq p).mpr ⟨hp.1, Or.inr h⟩⟩
      obtain_dep ⟨p, hpG, hpDq⟩ := hGδ.meets e₀ he₀Gδ Dq hDq_dense
      obtain ⟨hpδ, hpBranch⟩ := (hDq p).mp hpDq
      rcases hpBranch with hpq | hNo
      · exact hGδ.upward p q hpG (hSplit_sub q hqα |> fun ⟨c_q, _, hqs⟩ => (hFs_dom q c_q hqs).1) hpq
      · obtain_dep ⟨p₁, p₂, hp₁α, hp₂T, hp₁s, hp₂s, hpU⟩ := hSplitCond p hpδ
        have hpp₁ : Entry_d M p p₁ R_δ := (hColδ.2.2 p p₁).mpr ⟨hpδ,
          (hSplit_sub p₁ hp₁α |> fun ⟨c₁, _, hqs⟩ => (hFs_dom p₁ c₁ hqs).1), fun x hx => (hpU x).mpr (Or.inl hx)⟩
        have hp₁Gα : G_α p₁ := hTo p₁ hp₁α (hGδ.upward p p₁ hpG
          (hSplit_sub p₁ hp₁α |> fun ⟨c₁, _, hqs⟩ => (hFs_dom p₁ c₁ hqs).1) hpp₁)
        obtain_dep ⟨r, hrGα, hrp₁, hrq⟩ := hGα.directed p₁ q hp₁Gα hqGα
        have hrα := (hGα.proper r hrGα).1
        obtain_dep ⟨c_r, hc_r⟩ := I.total r p₂
        have hc_rC : M.mem c_r C := (hProd.pair c_r).mpr ⟨r, hrα, p₂, hp₂T, (lcoll_kpair_iff_l hZF.1 I c_r r p₂).mp hc_r⟩
        obtain_dep ⟨w, hwδ, hwc_r⟩ := hFs_surj c_r hc_rC
        have hwc_r' := (lcoll_pm_iff_l hZF.1 I F_split w c_r).mpr hwc_r
        obtain_dep ⟨c_p, hc_p⟩ := I.total p₁ p₂
        have hpc_p : Entry_d M p c_p F_split := (hFs_entry p c_p).mpr ⟨hpδ, p₁, p₂,
          (lcoll_kpair_iff_l hZF.1 I c_p p₁ p₂).mp hc_p, hp₁s, hp₂s⟩
        obtain_dep ⟨c_q, hc_q, hqc_q⟩ := hSplit_sub q hqα
        have hc_pC : M.mem c_p C := (hProd.pair c_p).mpr ⟨p₁, hp₁α, p₂, hp₂T, (lcoll_kpair_iff_l hZF.1 I c_p p₁ p₂).mp hc_p⟩
        have hc_qC : M.mem c_q C := (hProd.pair c_q).mpr ⟨q, hqα, e₀, he₀T, hc_q⟩
        have hcr_cp : Entry_d M c_r c_p R_prod := (hProd.pair_order_l hZF hc_rC hc_pC
          ((lcoll_kpair_iff_l hZF.1 I c_r r p₂).mp hc_r) ((lcoll_kpair_iff_l hZF.1 I c_p p₁ p₂).mp hc_p)).mpr
          ⟨hrp₁, O_T.refl p₂ hp₂T⟩
        have hcr_cq : Entry_d M c_r c_q R_prod := (hProd.pair_order_l hZF hc_rC hc_qC
          ((lcoll_kpair_iff_l hZF.1 I c_r r p₂).mp hc_r) hc_q).mpr
          ⟨hrq, hTopT p₂ hp₂T⟩
        have hwp := (hFs_order w p c_r c_p hwc_r' hpc_p).mp hcr_cp
        have hwq := (hFs_order w q c_r c_q hwc_r' hqc_q).mp hcr_cq
        exact False.elim (hNo ⟨w, ⟨hwδ, fun he => KP.mem_irrefl_d hKP B_δ (he ▸ hwδ), hwp⟩, hwq⟩)
    · exact hTo q hqα
  refine_pack ⟨G_α, hGα, e₀, he₀Gα, e_α, hi_α, he_α, hv_α, hO_tail, H_tail, hH_tail,
    hCol_tail_E, hTail_closed, hTail_dist, hTail_proper, e₀, he₀Gδ, e_δ, hv_δ, he_δ, hi_δ,
    e_α e₀, he₀Htail, e_T, hv_T, he_T, hi_T, fun x => φ₃ (φ₂ (φ₁ x)), ?_, ?_, ?_, ?_, hGα_agree⟩
  · intro x y
    exact (φ₁_mem x y).trans ((φ₂_mem (φ₁ x) (φ₁ y)).trans (φ₃_mem (φ₂ (φ₁ x)) (φ₂ (φ₁ y))))
  · exact φ₃_inj.comp (φ₂_inj.comp φ₁_inj)
  · intro z
    obtain ⟨w, rfl⟩ := φ₃_surj z
    obtain ⟨y, rfl⟩ := φ₂_surj w
    obtain ⟨x, rfl⟩ := φ₁_surj y
    exact ⟨x, rfl⟩
  · intro a
    have hG1 : Gval_d M C R_prod C K_prod a (e_C a) :=
      (gval_check_map_l OP hZF hK he₀KC e_C hv_C a (e_C a)).mpr rfl
    have hG2 : Gval_d M D_two E_two D_two K_two a (φ₂ (e_C a)) :=
      (hφ₂_val a (e_C a)).mp hG1
    have hG3 : Gval_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail (e_α a) (φ₃ (φ₂ (e_C a))) :=
      (hφ₃_val a (φ₂ (e_C a))).mp hG2
    dsimp only
    rw [φ₁_grd e_δ hv_δ a]
    exact ((gval_check_map_l hO_tail hEαZF hH_tail he₀Htail e_T hv_T (e_α a)
      (φ₃ (φ₂ (e_C a)))).mp hG3).symm

/-- `Coll(ω₁, < δ)` 对任意中间序数 `α ⊆ δ` 精确分裂为两步扩张 `Coll(ω₁, < α) * Coll(ω₁, [α, δ))`，
且尾部在中间扩张中保持为可数闭、分配、proper 的 `Lcoll_on_d` 偏序。 -/
theorem lcoll_factor_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ α δ J_tail B_δ R_δ B_α R_α B_tail R_tail : M.Domain}
    (hω : M.IsOmega ω)
    (hSub : M.MemberSubset α δ)
    (hJ : ∀ ξ, M.mem ξ J_tail ↔ M.mem ξ δ ∧ ¬ M.mem ξ α)
    (hColδ : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColα : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ α B_α R_α)
    (hColT : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ J_tail B_tail R_tail)
    {G_δ : M.Domain → Prop} (hGδ : Generic_d M B_δ R_δ B_δ G_δ) :
    let hZF := ZFC.models_zf_l hZFC
    let E_δ := extension_l M hZF B_δ R_δ B_δ G_δ
    ∃ (G_α : M.Domain → Prop) (hGα : Generic_d M B_α R_α B_α G_α),
      let E_α := extension_l M hZF B_α R_α B_α G_α
      let hEα : E_α.Models ZFC := preserves_zfc_l (lcoll_on_order_l hZF hColα).1 hZFC hGα
      let J_α := kpair_interpretation_l E_α hEα.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEα)))
      ∃ (b_α : M.Domain) (_ : G_α b_α)
        (e_α : M.Domain → E_α.Domain)
        (_ : Function.Injective e_α)
        (_ : ∀ a y, E_α.mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
        (_ : ∀ a s, Check_d M b_α a s → Qval_d M B_α R_α B_α G_α s (e_α a))
        (_ : Cond_order_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail))
        (H_tail : E_α.Domain → Prop)
        (_ : Generic_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail),
        Lcoll_on_d J_α (e_α ω) (e_α κ) (e_α J_tail) (e_α B_tail) (e_α R_tail) ∧
        Closed_d J_α (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω) ∧
        Distributive_d (M := E_α) (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω) ∧
        Proper_d J_α (e_α ω) (e_α B_tail) (e_α R_tail) (e_α B_tail) ∧
        ∃ b_δ : M.Domain, G_δ b_δ ∧
          ∃ (e_δ : M.Domain → E_δ.Domain),
            (∀ a s, Check_d M b_δ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a)) ∧
            (∀ a y, E_δ.mem y (e_δ a) ↔ ∃ x, M.mem x a ∧ e_δ x = y) ∧
            Function.Injective e_δ ∧
            ∃ (b_T : E_α.Domain) (_ : H_tail b_T)
              (e_T : E_α.Domain → (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain),
              (∀ a s, Check_d E_α b_T a s →
                Qval_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail s (e_T a)) ∧
              (∀ a y, (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem y (e_T a) ↔
                ∃ x, E_α.mem x a ∧ e_T x = y) ∧
              Function.Injective e_T ∧
              ∃ φ : E_δ.Domain → (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain,
                (∀ x y, E_δ.mem x y ↔
                  (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem (φ x) (φ y)) ∧
                Function.Injective φ ∧ Function.Surjective φ ∧
                ∀ a, φ (e_δ a) = e_T (e_α a) := by
  obtain_dep ⟨G_α, hGα, b_α, hbα, e_α, hi_α, he_α, hv_α, O_T, H_tail, hHtail,
    hCol', hCl', hDist', hProp', b_δ, hbδ, e_δ, hv_δ, he_δ, hi_δ,
    b_T, hbT, e_T, hv_T, he_T, hi_T, φ, φ_mem, φ_inj, φ_surj, φ_grd, _⟩ :=
    lcoll_factor_aux_l hZFC hω hSub hJ hColδ hColα hColT hGδ
  exact_pack ⟨G_α, hGα, b_α, hbα, e_α, hi_α, he_α, hv_α, O_T, H_tail, hHtail,
    hCol', hCl', hDist', hProp', b_δ, hbδ, e_δ, hv_δ, he_δ, hi_δ,
    b_T, hbT, e_T, hv_T, he_T, hi_T, φ, φ_mem, φ_inj, φ_surj, φ_grd⟩

/-- 带首段泛型滤子一致性的 `lcoll_factor_l` 强化版，用于名称按 `α` 截断后的同步求值。 -/
theorem lcoll_factor_agree_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ α δ J_tail B_δ R_δ B_α R_α B_tail R_tail : M.Domain}
    (hω : M.IsOmega ω)
    (hSub : M.MemberSubset α δ)
    (hJ : ∀ ξ, M.mem ξ J_tail ↔ M.mem ξ δ ∧ ¬ M.mem ξ α)
    (hColδ : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColα : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ α B_α R_α)
    (hColT : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ J_tail B_tail R_tail)
    {G_δ : M.Domain → Prop} (hGδ : Generic_d M B_δ R_δ B_δ G_δ) :
    let hZF := ZFC.models_zf_l hZFC
    let E_δ := extension_l M hZF B_δ R_δ B_δ G_δ
    ∃ (G_α : M.Domain → Prop) (hGα : Generic_d M B_α R_α B_α G_α),
      let E_α := extension_l M hZF B_α R_α B_α G_α
      let hEα : E_α.Models ZFC := preserves_zfc_l (lcoll_on_order_l hZF hColα).1 hZFC hGα
      let J_α := kpair_interpretation_l E_α hEα.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEα)))
      ∃ (b_α : M.Domain) (_ : G_α b_α)
        (e_α : M.Domain → E_α.Domain)
        (_ : Function.Injective e_α)
        (_ : ∀ a y, E_α.mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
        (_ : ∀ a s, Check_d M b_α a s → Qval_d M B_α R_α B_α G_α s (e_α a))
        (_ : Cond_order_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail))
        (H_tail : E_α.Domain → Prop)
        (_ : Generic_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail),
        Lcoll_on_d J_α (e_α ω) (e_α κ) (e_α J_tail) (e_α B_tail) (e_α R_tail) ∧
        Closed_d J_α (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω) ∧
        Distributive_d (M := E_α) (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω) ∧
        Proper_d J_α (e_α ω) (e_α B_tail) (e_α R_tail) (e_α B_tail) ∧
        ∃ b_δ : M.Domain, G_δ b_δ ∧
          ∃ (e_δ : M.Domain → E_δ.Domain),
            (∀ a s, Check_d M b_δ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a)) ∧
            (∀ a y, E_δ.mem y (e_δ a) ↔ ∃ x, M.mem x a ∧ e_δ x = y) ∧
            Function.Injective e_δ ∧
            ∃ (b_T : E_α.Domain) (_ : H_tail b_T)
              (e_T : E_α.Domain → (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain),
              (∀ a s, Check_d E_α b_T a s →
                Qval_d E_α (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail s (e_T a)) ∧
              (∀ a y, (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem y (e_T a) ↔
                ∃ x, E_α.mem x a ∧ e_T x = y) ∧
              Function.Injective e_T ∧
              ∃ φ : E_δ.Domain → (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain,
                (∀ x y, E_δ.mem x y ↔
                  (extension_l E_α (ZFC.models_zf_l hEα) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem (φ x) (φ y)) ∧
                Function.Injective φ ∧ Function.Surjective φ ∧
                (∀ a, φ (e_δ a) = e_T (e_α a)) ∧
                (∀ q, M.mem q B_α → (G_α q ↔ G_δ q)) :=
  lcoll_factor_aux_l hZFC hω hSub hJ hColδ hColα hColT hGδ

end Factorization

end YesMetaZFC.SetTheory.Pmax.Prep
