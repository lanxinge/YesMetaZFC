import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.Cumulative

/-! # Ω 逻辑的秩层满足关系

采用现有一阶语义的非空载体约定。内部理论是公式代码的集合，
满足关系对每条公式取全称闭包，因而也适用于闭句理论。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ol_rank_d / ol_rank_m[𝒞] (ω α T) in M using I :=
  ⟪∃ X c R, v_sat_l(α, X) ∧ Smem_d(c, X, R) ∧ Smodels_d(ω, c, T)⟫

set_predicate Ol_sentence_d / ol_sentence_m[𝒞] (ω α a) in M using I :=
  ⟪∃ T, (∀ x, x ∈ T ↔ Formula.satisfies_extensionalEq_iff_eq(x, a)) ∧ Ol_rank_d(ω, α, T)⟫

/-- 累积层和诱导隶属结构唯一，故可直接在已构造的秩层上读取。 -/
theorem ol_rank_l (hZF : M.Models ZF) {ω α X c R T : M.Domain}
    (hV : V_d I α X) (hX : Smem_d I c X R) :
    Ol_rank_d I ω α T ↔ Smodels_d I ω c T := by
  constructor
  · rintro ⟨Y, d, S, hY, hd, hT⟩
    have e := ZF.v_unique_l I hZF hY hV
    subst Y
    exact (smem_unique_l I hZF.1 hd hX).1 ▸ hT
  · exact fun hT => ⟨X, c, R, hV, hX, hT⟩

theorem ol_rank_codes_l (hZF : M.Models ZF) {ω α X c R E T : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d I α X) (hX : Smem_d I c X R)
    (hE : M.IsFunctionSpace I E ω X) :
    Ol_rank_d I ω α T ↔ ∀ a, M.mem a T →
      (∃ n F k, Sformula_d I ω a n F k) ∧ ∀ f, M.mem f E → Satisfies_d I ω c a f := by
  rw [ol_rank_l I hZF hV hX]
  constructor
  · rintro ⟨Y, S, D, C, hY, hD, hC, hsub, ht⟩
    obtain ⟨rfl, rfl⟩ := smdl_unique_l I hY hX.1
    have e := hZF.1.eq_of_same_members D E (fun f => (hD f).trans (hE f).symm)
    subst D
    exact fun a ha => ⟨(hC a).mp (hsub a ha), ht a ha⟩
  · intro hT
    obtain ⟨C, hC⟩ := scode_exists_l I hZF hω
    exact_pack ⟨X, R, E, C, hX.1, hE, hC, fun a ha => (hC a).mpr (hT a ha).1,
      fun a ha => (hT a ha).2⟩

theorem ol_sentence_codes_l (hZF : M.Models ZF) {ω α X c R E a : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d I α X) (hX : Smem_d I c X R)
    (hE : M.IsFunctionSpace I E ω X) :
    Ol_sentence_d I ω α a ↔ (∃ n F k, Sformula_d I ω a n F k) ∧
      ∀ f, M.mem f E → Satisfies_d I ω c a f := by
  constructor
  · rintro ⟨T, hT, h⟩
    exact (ol_rank_codes_l I hZF hω hV hX hE).mp h a ((hT a).mpr rfl)
  · intro h
    obtain ⟨T, hT⟩ := KP.exists_singleton (ZF.modelsKP hZF) a
    exact ⟨T, hT, (ol_rank_codes_l I hZF hω hV hX hE).mpr (fun x hx => (hT x).mp hx ▸ h)⟩

end YesMetaZFC.SetTheory.OmegaLogic
