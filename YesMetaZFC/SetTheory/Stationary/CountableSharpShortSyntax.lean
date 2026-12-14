import YesMetaZFC.SetTheory.Stationary.CountableSharp

/-! # 短层 sharp 证书的统一原公式 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Ideal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

set_predicate cr_sharp_club_native_d / cr_sharp_club_m (ω A δ D) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) satisfies cr_sharp_club_native_sat_l :=
  ⟪∃ S X c R J H g,
    Formula.satisfies_isOmega_iff(ω) ∧ ω ∈ δ ∧ Tc_d(A, S) ∧
    (∀ x ∈ A, fn0_sat_l(ω, ω, x)) ∧ (∃ x ∈ A, x ∈ A) ∧
    Relative.ja_value_sat_l(S, δ, X) ∧ Smem_d(c, X, R) ∧
    cr_tasks_sat_l(ω, A, J) ∧ Oc_club_d(δ, H) ∧
    Formula.satisfies_isFunctionFromTo_iff(g, δ, H) ∧
    Formula.satisfies_isIncreasingOrdinalSequence_iff(g, δ) ∧
    bp_set_sat_l(ω, c, X, A, A, H, J, D) ∧
    cr_ind_sat_l(ω, c, X, A, H)⟫

end

theoremₛ cr_sharp_club_sat_l (Z : M.Models ZF) {n} (ρ : Env M n) (ω A δ D : Term n) :
    Formula.satisfies ρ (cr_sharp_club_m ω A δ D) ↔ Cr_sharp_club_d Z (ω.eval ρ) (A.eval ρ) (δ.eval ρ) (D.eval ρ) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  simp only [cr_sharp_club_m,Cr_sharp_club_d,Cr_sharp_at_d,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_isOmega_iff,Formula.satisfies_mem_iff,tc_sat_l,fn0_sat_l Z.1,Relative.ja_value_sat_l,
    smem_sat_l I,cr_tasks_sat_l Z,oc_club_sat_l,Formula.satisfies_isFunctionFromTo_iff I Z.1,
    Formula.satisfies_isIncreasingOrdinalSequence_iff I Z.1,bp_set_sat_l I Z.1,cr_ind_sat_l Z,
    Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨S,X,c,R,J,H,g,hw,wh,tc,re,ne,cl,src,task,club,en,inc,bp,ind⟩
    exact_pack ⟨H,g,S,X,c,R,J,hw,wh,tc,re,ne.imp fun _ hx => hx.1,cl,src,task,club,en,inc,bp,ind⟩
  · rintro ⟨H,g,S,X,c,R,J,hw,wh,tc,re,ne,cl,src,task,club,en,inc,bp,ind⟩
    exact_pack ⟨S,X,c,R,J,H,g,hw,wh,tc,re,ne.imp fun _ hx => ⟨hx,hx⟩,cl,src,task,club,en,inc,bp,ind⟩

end YesMetaZFC.SetTheory.Stationary
