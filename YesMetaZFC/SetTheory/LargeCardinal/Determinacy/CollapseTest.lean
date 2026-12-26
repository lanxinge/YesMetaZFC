import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseRegular
open scoped YesMetaZFC.Tactic.Slim

/-! # 逐坐标双树判据及可数性消去 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
attribute [local simp] td_cover0_closed_l
variable (hE : Extensional M) in
set_predicate Tc_at_native_d / tc_at_m (ω Y F T S Q U p) in M
    using hE, td_cover0_m, td_cover0_closed_l satisfies tc_at_read_l :=
  ⟪∃ a b c d e f g h, td_checks_sat_l(p, rowₛ[ω,ω,Y,F,T,Y,F,S] , rowₛ[a,b,c,d,e,f,g,h]) ∧
    force_at_anchor_sat_l(rowₛ[a,b,c,d,e,f,g,h] ,Q,U,Q,p,p)⟫
end

noncomputable def Tc_at_d (ω Y F T S Q U p : M.Domain) : Prop :=
  ∃ η : Env M 8, (∀ i, Check_d M p ([ω,ω,Y,F,T,Y,F,S].get i) (η.bound i)) ∧
    Forces_d M Q U Q td_cover0_m η p

theoremₛ tc_at_iff_l (hE : Extensional M) (ω Y F T S Q U p : M.Domain) :
    Tc_at_native_d ω Y F T S Q U p ↔ Tc_at_d ω Y F T S Q U p := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,names,forced⟩
    let ρ : Env M 8 := ⟨[a,b,c,d,e,f,g,h].get,fun _ => p⟩
    refine ⟨ρ,?_,?_⟩
    · change ∀ i : Fin 8, Check_d M p ([ω,ω,Y,F,T,Y,F,S].get i) (ρ.bound i)
      rowₛ [names 0,names 1,names 2,names 3,names 4,names 5,names 6,names 7]
    · exact (forces_env_l hE td_cover0_m td_cover0_closed_l _ ρ (by rowₛ) p).mp forced
  · rintro ⟨ρ,names,forced⟩
    refine ⟨ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,ρ.bound 6,ρ.bound 7,?_,?_⟩
    · rowₛ [names 0,names 1,names 2,names 3,names 4,names 5,names 6,names 7]
    · exact (forces_env_l hE td_cover0_m td_cover0_closed_l ρ _ (by rowₛ) p).mp forced

theoremₛ tc_at_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω Y F T S Q U p : Term n) :
    Formula.satisfies ρ (tc_at_m ω Y F T S Q U p) ↔
      Tc_at_d (ω.eval ρ) (Y.eval ρ) (F.eval ρ) (T.eval ρ) (S.eval ρ) (Q.eval ρ) (U.eval ρ) (p.eval ρ) :=
  (tc_at_read_l hE ..).trans (tc_at_iff_l hE ..)

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate existing Tc_forced_d / tc_forced_m (ω α Y F T S) in M using J, hE :=
  ⟪∀ Q U p, Fseq_space_d(ω,α,Q) → co_subset_sat_l(Q,U) → p ∈ Q → ¬ esp_eq(p,Q) →
    tc_at_sat_l(ω,Y,F,T,S,Q,U,p)⟫

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate existing Tc_all_d / tc_all_m (ω η Y F T S) in M using J, hE :=
  ⟪∀ i δ α, Formula.satisfies_orderedPairMem_iff(i,δ,η) → α ⊆ δ → tc_forced_sat_l(ω,α,Y,F,T,S)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Tc_trees_native_d / tc_trees_m (ω Γ Y F T S) in M using J satisfies tc_trees_read_l :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Y,ω,Γ) ∧ Fseq_space_d(ω,Y,F) ∧ Tree_d(F,T) ∧ Tree_d(F,S)⟫

theoremₛ tc_trees_sat_l (J : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {n} (ρ : Env M n) (ω Γ Y F T S : Term n) :
    Formula.satisfies ρ (tc_trees_m ω Γ Y F T S) ↔
      Tc_trees_d J (ω.eval ρ) (Γ.eval ρ) (Y.eval ρ) (F.eval ρ) (T.eval ρ) (S.eval ρ) := by
  rw [tc_trees_read_l J hE,Tc_trees_native_d]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.letters,h.sequences,h.pos,h.neg⟩⟩

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate existing Tc_stage_d / tc_stage_m (ω δ X) in M using J, hE :=
  ⟪∃ Γ Y F T S, tc_trees_sat_l(ω,Γ,Y,F,T,S) ∧
    (∀ x, tp_projection_sat_l(ω,ω,Y,F,T,x) → x ∈ X) ∧
    (∀ x, tp_projection_sat_l(ω,ω,Y,F,S,x) → x ∉ X) ∧ tc_forced_sat_l(ω,δ,Y,F,T,S)⟫

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate existing Tc_each_d / tc_each_m (ω η B X) in M using J, hE :=
  ⟪X ⊆ B ∧ ∀ i δ, Formula.satisfies_orderedPairMem_iff(i,δ,η) → tc_stage_sat_l(ω,δ,X)⟫

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate existing Tc_set_d / tc_set_m (ω η B X) in M using J, hE :=
  ⟪X ⊆ B ∧ ∃ Γ Y F T S, tc_trees_sat_l(ω,Γ,Y,F,T,S) ∧
    (∀ x, tp_projection_sat_l(ω,ω,Y,F,T,x) → x ∈ X) ∧
    (∀ x, tp_projection_sat_l(ω,ω,Y,F,S,x) → x ∉ X) ∧ tc_all_sat_l(ω,η,Y,F,T,S)⟫

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Tc_hyp_d / tc_hyp_m (A) bound in M using J :=
  ⟪∃ ω η κ B, Baire_d(ω,B) ∧ wd_sequence_sat_l(ω,η) ∧
    Formula.satisfies_isFunctionFromTo_iff(η,ω,κ) ∧ measurable_sat_l(κ) ∧ tc_each_sat_l(ω,η,B,A)⟫

/-- 每个 Woodin 坐标分别有覆盖树，就能推出原模型中的 AD。 -/
theoremₛ wd_tc_lar_ad_l {ω η κ B A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (base : Baire_d I ω B) (set : Tc_each_d I ω η B A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_axiom := by
  have valid (N : Structure.{u}) (z : N.Models ZFC) (s : Nat → N.Domain) (onto : Function.Surjective s)
      (ρ : Env N 1) (hyp : Formula.satisfies ρ tc_hyp_m) : Formula.satisfies ρ lar_ad_m := by
    have hN := ZFC.models_zf_l z
    obtain ⟨_,_,_,_,space,chain,fn,measure,trees⟩ := (tc_hyp_sat_l (kp_pair_l (ZF.modelsKP hN)) hN.1 ρ).mp hyp
    exact (lar_ad_sat_l hN ρ).mpr (wd_regular_lar_ad_l z space.1 chain fn measure
      (trees.regular_countable_l z s onto chain space))
  let ρ : Env M 1 := envₛ[A]
  exact (lar_ad_sat_l Z ρ).mp (FirstOrderSemantics.countable_consequence_l _ _ tc_hyp_m_freeClosed
    lar_ad_closed_l valid hZFC ρ ((tc_hyp_sat_l I Z.1 ρ).mpr ⟨ω,η,κ,B,base,seq,bound,meas,set⟩))

end YesMetaZFC.SetTheory.LargeCardinal
