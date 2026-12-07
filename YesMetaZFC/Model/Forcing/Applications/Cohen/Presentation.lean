import YesMetaZFC.Model.Forcing.CCC.Basic
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 参数化 Cohen 偏序的原公式规格

偏序的有限函数条件、反向包含关系及二元值集均由实际原公式定义。
同一规格用于模型内构造及后继名称装配，不依赖预先选取的泛型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Fn_order_formula_d / fn_order_m (ω X Y Q D) in M using I :=
  ⟪(∀ p, p ∈ Q ↔ fn_sat_l(ω, X, Y, p)) ∧ (∀ v ∈ D, ∃ p q, kpair_sat_l(v, p, q)) ∧
    (∀ p q, entry_sat_l(p, q, D) ↔ p ∈ Q ∧ q ∈ Q ∧ q ⊆ p)⟫

set_predicate Cohen_spec_d / cohen_m (κ Q D) in M using I :=
  ⟪∃ ω o l Y X, Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isEmpty_iff(o) ∧
    Formula.satisfies_isSuccessor_iff(l, o) ∧ pair_sat_l(Y, o, l) ∧
    Formula.satisfies_isCartesianProduct_iff(X, κ, ω) ∧ Fn_order_formula_d(ω, X, Y, Q, D)⟫

/-- 原 ZF 已足以构造全部 Cohen 条件与序关系，选择公理仅用于其 CCC 结论。 -/
theorem cohen_spec_exists_l (hZF : M.Models ZF) (κ : M.Domain) :
    ∃ Q D, Cohen_spec_d I κ Q D := by
  obtain ⟨ω, hω⟩ := ZF.exists_omega hZF
  obtain_dep ⟨o, ho, _⟩ := hω.1.1
  obtain_dep ⟨l, hl⟩ := KP.exists_successor (ZF.modelsKP hZF) o
  obtain_dep ⟨Y, hY⟩ := KP.exists_pair (ZF.modelsKP hZF) o l
  obtain_dep ⟨X, hX⟩ := ZF.exists_cartesianProduct hZF I κ ω
  obtain_dep ⟨Q, hQ⟩ := ZF.fn_set_l I hZF ω X Y
  obtain_dep ⟨D, hD, _, hGraph⟩ := subset_order_l M hZF Q
  exact_pack ⟨Q, D, ω, o, l, Y, X, hω, ho, hl, hY, hX, hQ, hGraph, hD⟩

/-- 规格直接给出非空预序；空函数是最大条件。 -/
theorem cohen_spec_top_l (hZF : M.Models ZF) {κ Q D} (h : Cohen_spec_d I κ Q D) :
    Preord_d M Q D ∧ ∃ o, M.mem o Q ∧ ∀ p, M.mem p Q → Entry_d M p o D := by
  obtain_dep ⟨ω, o, l, Y, X, hω, ho, _, _, _, hQ, _, hD⟩ := h
  have hoQ := (hQ o).mpr (ZF.fn_empty_l I hZF hω ho)
  refine ⟨⟨fun p hp => (hD p p).mpr ⟨hp, hp, fun _ h => h⟩, ?_⟩,
    o, hoQ, fun p hp => (hD p o).mpr ⟨hp, hoQ, fun a ha => False.elim (ho a ha)⟩⟩
  intro p q r hp hq hr hpq hqr
  exact (hD p r).mpr ⟨hp, hr, fun a ha => ((hD p q).mp hpq).2.2 a (((hD q r).mp hqr).2.2 a ha)⟩

/-- 固定添加量后，Cohen 条件集和完整关系图唯一；只需外延性。 -/
theorem cohen_spec_unique_l (hE : Extensional M) {κ Q D Q' D'}
    (h : Cohen_spec_d I κ Q D) (h' : Cohen_spec_d I κ Q' D') : Q = Q' ∧ D = D' := by
  obtain_dep ⟨ω, o, l, Y, X, hω, ho, hl, hY, hX, hQ, hG, hD⟩ := h
  obtain_dep ⟨ω', o', l', Y', X', hω', ho', hl', hY', hX', hQ', hG', hD'⟩ := h'
  have he := hE.eq_of_same_members ω ω' (fun x => ⟨hω.2 ω' hω'.1 x, hω'.2 ω hω.1 x⟩)
  subst ω'
  have he := hE.eq_of_same_members o o' (fun x => iff_of_false (ho x) (ho' x))
  subst o'
  have he := hE.eq_of_same_members l l' (fun x => (hl x).trans (hl' x).symm)
  subst l'
  have he := hE.eq_of_same_members Y Y' (fun x => (hY x).trans (hY' x).symm)
  subst Y'
  have he := hE.eq_of_same_members X X' (fun x => (hX x).trans (hX' x).symm)
  subst X'
  have he := hE.eq_of_same_members Q Q' (fun x => (hQ x).trans (hQ' x).symm)
  subst Q'
  exact ⟨rfl, entry_ext_l M hE hG hG' (fun p q => (hD p q).trans (hD' p q).symm)⟩

theorem cohen_spec_top_unique_l (hE : Extensional M) {κ Q D s t} (h : Cohen_spec_d I κ Q D)
    (hs : M.mem s Q ∧ ∀ p, M.mem p Q → Entry_d M p s D)
    (ht : M.mem t Q ∧ ∀ p, M.mem p Q → Entry_d M p t D) : s = t := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, hD⟩ := h
  exact hE.eq_of_same_members s t (fun x =>
    ⟨((hD t s).mp (hs.2 t ht.1)).2.2 x, ((hD s t).mp (ht.2 s hs.1)).2.2 x⟩)

end YesMetaZFC.Model.Forcing.Internal
