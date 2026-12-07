import YesMetaZFC.SetTheory.InnerModel.Relative.Hierarchy
import YesMetaZFC.SetTheory.InnerModel.Separation.Definable
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 相对 Jensen 层包含其指标的全部前序数 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 在下一 rud 闭包分离上一层的序数截口，由成员归纳读出每个前序数。 -/
theorem ja_ordinal_subset_l (hM : M.Models KPi) {S a X : M.Domain}
    (hS : M.TransitiveSet S) (oa : M.IsOrdinal a) (hx : Ja_value_d S a X) : M.MemberSubset a X := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let φ : UnarySchema 1 := { code := closedₛ .imp (KP.ord0_m .newest) (.forallE
    (.imp (ja_value_m (.bound 2) (.bound 1) .newest) (Formula.subset (.bound 1) .newest))) }
  have sat b : φ.denote (ja_env_l S) b ↔ (M.IsOrdinal b → ∀ Y, Ja_value_d S b Y → M.MemberSubset b Y) := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,KP.ord0_sat_l hKP,
      Formula.satisfies_forall_iff,ja_value_sat_l,Formula.satisfies_subset_iff]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp hM).2 φ (ja_env_l S) ?_ a) oa X hx
  intro a ih
  apply (sat a).mpr
  intro oa A ha b hba
  have ob := oa.mem hba
  obtain ⟨B,hB⟩ := ja_value_exists_l S hM b
  obtain ⟨C,hC⟩ := jh_step_exists_l hM B
  obtain_dep ⟨closed,BC,bC⟩ := jh_step_spec_l hM hC
  have sub : M.MemberSubset b B := (sat b).mp (ih b hba) ob B hB
  apply (ja_equation_l S hM ha b).mpr
  refine Or.inr ⟨b,hba,B,hB,C,hC,?_⟩
  by_cases ne : ∃ x, M.mem x B
  · obtain ⟨x,hx⟩ := ne
    let nb : Nonempty {x // M.mem x B} := ⟨⟨x,hx⟩⟩
    have tr := ja_transitive_l S hM hS hB
    let ψ : UnarySchema 0 := { code := closedₛ KP.ord0_m .newest }
    let z : Env (rt_model_l B nb) 0 := ⟨Fin.elim0,fun _ => ⟨x,hx⟩⟩
    obtain_dep ⟨D,hD,read⟩ := rt_definable_l hKP closed bC BC tr nb ψ z
    have members v : M.mem v D ↔ M.mem v B ∧ M.IsOrdinal v := by
      refine (read v).trans ?_
      have holds (hv : M.mem v B) : ψ.denote z ⟨v,hv⟩ ↔ M.IsOrdinal v :=
        (rt_model_delta_l tr nb (KP.ord0_delta_l (.newest : Term 1)) (z.push ⟨v,hv⟩)).trans
          (KP.ord0_sat_l hKP ..)
      exact ⟨fun ⟨hv,h⟩ => ⟨hv,(holds hv).mp h⟩,fun ⟨hv,h⟩ => ⟨hv,(holds hv).mpr h⟩⟩
    have oD : M.IsOrdinal D := KP.ordinal_of_transitive_l hKP
      (fun i hi j hj => (members j).mpr ⟨tr i ((members i).mp hi).1 j hj,((members i).mp hi).2.mem hj⟩)
      (fun i hi => ((members i).mp hi).2)
    rcases Structure.IsOrdinal.trichotomy hKP.1 ob oD (KP.difference_exists_d hKP)
        (KP.intersection_exists_d hKP b D) with same | lt | gt
    · exact (hKP.1.eq_of_same_members _ _ same).symm ▸ hD
    · exact BC b ((members b).mp lt).1
    · exact (KP.mem_irrefl_d hKP D ((members D).mpr ⟨sub D gt,ob.mem gt⟩)).elim
  · have eq : b = B := hKP.1.eq_of_same_members _ _ fun x =>
      ⟨fun hx => sub x hx,fun hx => (ne ⟨x,hx⟩).elim⟩
    exact eq.symm ▸ bC

end YesMetaZFC.SetTheory.InnerModel.Relative
