import YesMetaZFC.Model.Forcing.Boolean.NameHomData
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 名字诱导图的有限参数反射公式 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

set_predicate Nh_formula_d / nh_m (B R z b p Q T w 𝒟 τ K S e C L V d F) in M using I, hZF, hZF.1 satisfies nh_formula_l :=
  ⟪cond_order_sat_l(B, R, z) ∧ cond_order_sat_l(Q, T, w) ∧ b ∈ B ∧ p ∈ B ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧ entry_sat_l(p, b, R) ∧
    Formula.satisfies_isPowerSet_iff(𝒟, Q) ∧ gn_sat_l(B, R, z, b, Q, T, w, 𝒟, τ, p) ∧ (∀ U, U ∈ K ↔
    ropen_sat_l(Q, T, w, U)) ∧ (∀ q, ¬ q ∈ e) ∧ (∀ U, ∀ W, entry_sat_l(U, W, S) ↔ (U ∈ K ∧ W ∈ K ∧ U ⊆ W)) ∧
    BooleanZF.cba_sat_l(K, S, e) ∧ ropen_sat_l(B, R, z, C) ∧ p ∈ C ∧ (∀ U, ropen_sat_l(B, R, z, U) → p ∈ U →
    C ⊆ U) ∧ (∀ X, X ∈ L ↔ (ropen_sat_l(B, R, z, X) ∧ X ⊆ C)) ∧ (∀ q, ¬ q ∈ d) ∧
    (∀ X ∈ L, ∀ Y ∈ L, entry_sat_l(X, Y, V) ↔ X ⊆ Y) ∧ BooleanZF.cba_sat_l(L, V, d) ∧
    Formula.satisfies_isFunctionFromTo_iff(F, K, L) ∧ (∀ U, ∀ X, entry_sat_l(U, X, F) →
    ∃ W, bv_hit_sat_l(B, R, z, b, τ, U, W) ∧ (∀ q, q ∈ X ↔ (q ∈ W ∧ q ∈ C)))⟫

theorem nh_sat_l {n} (ρ : Env M n) (B R z b p Q T w 𝒟 τ K S e C L V d F : Term n) :
    Formula.satisfies ρ (nh_m B R z b p Q T w 𝒟 τ K S e C L V d F) ↔
      Nh_d hZF (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (p.eval ρ) (Q.eval ρ) (T.eval ρ) (w.eval ρ)
        (𝒟.eval ρ) (τ.eval ρ) (K.eval ρ) (S.eval ρ) (e.eval ρ) (C.eval ρ) (L.eval ρ) (V.eval ρ) (d.eval ρ) (F.eval ρ) := by
  simp only [nh_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1,cond_order_sat_l hZF.1,
    Formula.satisfies_isPowerSet_iff,gn_sat_l hZF.1,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_subset_iff,entry_sat_l M hZF.1,ropen_sat_l hZF,BooleanZF.cba_sat_l I hZF.1,
    Formula.satisfies_isFunctionFromTo_iff I hZF.1,bv_hit_sat_l hZF,Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨big,small,base,hp,hz,pb,power,name,family,empty,order,source,cone,point,minimal,
      localFamily,localEmpty,localOrder,target,fn,graph⟩
    exact ⟨big,small,base,⟨hp,hz⟩,pb,power,name,family,empty,order,source,cone,point,minimal,
      localFamily,localEmpty,(fun X Y hx hy => localOrder X hx Y hy),target,fn,graph⟩
  · intro h
    exact ⟨h.big,h.small,h.base,h.positive.1,h.positive.2,h.below,h.power,h.name,h.family,h.empty,h.order,
      h.source,h.cone,h.point,h.minimal,h.localFamily,h.localEmpty,
      (fun X hx Y hy => h.localOrder X Y hx hy),h.target,h.function,h.graph⟩

end YesMetaZFC.Model.Forcing.Internal
