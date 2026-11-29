import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.SetTheory.Cumulative
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部序数可定义性的公式

定义码为 (层高度，公式自然数码，有限序数参数列的规范码)。量化的公式、长度、
序列和满足表全部属于原模型；候选值占零号变量，列外赋值固定为空集。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Od_local_d / od_local_m (ω X e a s x) in M using I :=
  ⟪Ssk_mem_d(ω, X, e, a, e, s, x) ∧
    (∀ y, Ssk_mem_d(ω, X, e, a, e, s, y) → Formula.satisfies_extensionalEq_iff_eq(y, x))⟫

set_predicate Od_code_d / od_code_m (θ z p x) in M using I :=
  ⟪∃ ω X e a s, Formula.satisfies_isOmega_iff(ω) ∧ v_sat_l(θ, X) ∧
    Formula.satisfies_isEmpty_iff(e) ∧ e ∈ X ∧ Sc_num_d(ω, a, z) ∧ oc_seq_sat_l(ω, s, p) ∧
    Od_local_d(ω, X, e, a, s, x)⟫

set_predicate Od_in_d / od_in_m (x) in M using I :=
  ⟪∃ θ z p, Od_code_d(θ, z, p, x)⟫

theorem od_code_unique_l (hZF : M.Models ZF) {θ z p x y}
    (hx : Od_code_d I θ z p x) (hy : Od_code_d I θ z p y) : x = y := by
  obtain ⟨ω, X, e, a, s, hω, hX, he, _, ha, hs, hx⟩ := hx
  obtain ⟨ω', Y, f, b, t, hω', hY, hf, _, hb, ht, hy⟩ := hy
  have eq := hZF.1.eq_of_same_members ω' ω (fun i =>
    ⟨hω'.2 ω hω.1 i, hω.2 ω' hω'.1 i⟩)
  subst ω'
  have eq := ZF.v_unique_l I hZF hY hX; subst Y
  have eq := hZF.1.eq_of_same_members f e (fun i => iff_of_false (hf i) (he i)); subst f
  have eq := sc_num_injective_l I hZF hω hb ha; subst b
  have eq := oc_seq_injective_l I hZF hω ht hs; subst t
  exact hy.2 x hx.1

theorem od_code_types_l (hZF : M.Models ZF) {θ z p x} (h : Od_code_d I θ z p x) :
    M.IsOrdinal θ ∧ M.IsOrdinal z ∧ M.IsOrdinal p := by
  obtain ⟨ω, _, _, _, _, hω, hX, _, _, ha, hs, _⟩ := h
  exact ⟨v_ordinal_l I hX, hω.members_areOrdinals (ZF.modelsKP hZF) z (sc_num_natural_l I hZF hω ha),
    oc_seq_ordinal_l I hZF hs⟩

end YesMetaZFC.SetTheory.InnerModel
