import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Choice

/-! # 含单点与包含全部内部有限子集等价 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open SetTheory.Ideal
variable (I : kpair_convention_l.Interpretation M) {ω J : M.Domain}

/-- 单点与有限并的要求对模型自己的全部有限集成立，长度可能外部非标准。 -/
theorem contains_finite_iff_l (z : M.Models ZF) (o : M.IsOmega ω) (j : Id_ideal_d ω J) :
    Id_nonprincipal_d ω J ↔ ∀ A, A ⊑ ω → Finite_d I ω A → M.mem A J := by
  constructor
  · intro single A sub fin
    let ρ : Env M 2 := (⟨fun _ => J,fun _ => J⟩ : Env M 1).push ω
    let φ : UnarySchema 2 := {code := closedₛ set! (X ω J) ⟪X ⊆ ω → X ∈ J⟫}
    have sat X : φ.denote ρ X ↔ (X ⊑ ω → M.mem X J) := by
      simp only [schema_eval,φ,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,
        Formula.satisfies_mem_iff]
      rfl
    apply (sat _).mp (ZF.finite_ind_l I z o φ ρ _ _ A fin) sub
    · intro E empty
      obtain ⟨e,_,m⟩ := j.1.2.1
      exact (sat _).mpr fun _ => j.1.2.2.1 _ _ m (fun x h => (empty x h).elim)
    · intro X a Y _ prev h
      apply (sat _).mpr
      intro y
      have old := (sat X).mp prev (fun i u => y i ((h i).mpr (Or.inl u)))
      obtain ⟨s,m,g⟩ := single a (y a ((h a).mpr (Or.inr rfl)))
      obtain ⟨T,v,e⟩ := j.1.2.2.2 X s old m
      exact j.1.2.2.1 T Y v fun i u => (e i).mpr (((h i).mp u).imp_right (g i).mpr)
  · intro h x m
    letₛ S := ⟪{x}⟫
    obtain ⟨e,empty,_⟩ := o.1.1
    have fin := ZF.finite_insert_l I z o (ZF.finite_empty_l I z o empty) (a := x) (Y := S)
      (fun y => (hS y).trans (or_iff_right (empty y)).symm)
    exact ⟨S,h _ (fun i u => ((hS i).mp u).symm ▸ m) fin,hS⟩

end YesMetaZFC.Model.Forcing.Internal.Laver
