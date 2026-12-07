import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveFormula
import YesMetaZFC.Model.Forcing.Truth.CheckGroundExistence
import YesMetaZFC.Model.Forcing.Extension.WeakOperations

/-! # 只用原集合参数的地面档案谓词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def il_archive_test_m {n} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n)) : Formula 1 n :=
  il_param_archive_m (.bound ω) (.bound P) (.bound θ) (.bound A)
    (want.map (fun q => (q.1,.bound q.2)))

theorem il_archive_test_closed_l {n} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n)) :
    (il_archive_test_m ω P θ A want).FreeClosed := by
  apply il_param_archive_closed_l _ _ _ _ _ rfl rfl rfl rfl
  intro q hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  rfl

noncomputable def il_ground_archive_m {n d} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n))
    (a : Fin n → Term d) (B R z : Term d) : Formula 1 d :=
  some_check_forces_m (il_archive_test_m ω P θ A want) a B R z

theorem il_ground_archive_closed_l {n d} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n))
    (a : Fin n → Term d) (B R z : Term d) (ha : ∀ i, (a i).freeSupport = [])
    (hb : B.freeSupport = []) (hr : R.freeSupport = []) (hz : z.freeSupport = []) :
    (il_ground_archive_m ω P θ A want a B R z).FreeClosed :=
  some_check_forces_closed_l _ _ _ _ _ (il_archive_test_closed_l ω P θ A want) ha hb hr hz

theorem il_ground_archive_sat_l (ext : Extensional M) {n d}
    (ρ : Env M d) (ω P θ A : Fin n) (want : List (Fin 22 × Fin n))
    (a : Fin n → Term d) (B R z : Term d) :
    Formula.satisfies ρ (il_ground_archive_m ω P θ A want a B R z) ↔
      Some_check_forces_d (B.eval ρ) (R.eval ρ) (z.eval ρ) (il_archive_test_m ω P θ A want)
        (fun i => (a i).eval ρ) :=
  some_check_forces_sat_l ext ρ _ (il_archive_test_closed_l ω P θ A want) a B R z

/-- 任何真实滤子接受地面见证时，其解释扩张出现对应档案。反向从档案取得
    滤子内的实际地面见证。原参数按检查像读出，副本及坐标在正文内量化。 -/
theorem il_ground_archive_generic_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {B R z : M.Domain} (O : Cond_order_d M B R z) (empty : ∃ t, Name_d M B t)
    {n} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → M.Domain)
    (hw : M.IsOmega (a ω)) {U : M.Domain → Prop} (g : Generic_d M B R z U) :
    let W := name_domain_l M wf (ground_setlike_l M) B empty
    let E := ext_structure_l W U
    ∀ (e : M.Domain → E.Domain), (∀ x, (e x).val = ground_map_l M wf x) →
      ((∃ q, U q ∧ Check_forces_at_d B R z q (il_archive_test_m ω P θ A want) a) ↔
        Il_param_archive_d (kpair_interpretation_l E (ext_extensional_l W U)
          (val_pair_l kp wf (ground_setlike_l M) empty g)) (e (a ω)) (e (a P)) (e (a θ)) (e (a A))
            (want.map (fun q => (q.1,e (a q.2))))) := by
  let W := name_domain_l M wf (ground_setlike_l M) B empty
  let E := ext_structure_l W U
  dsimp only
  intro e emap
  let η : Env E n := ⟨e ∘ a,fun _ => e B⟩
  let K := kpair_interpretation_l E (ext_extensional_l W U) (val_pair_l kp wf (ground_setlike_l M) empty g)
  have nonempty : ∃ x, E.mem x (e (a ω)) := by
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    refine ⟨e o,?_⟩
    change (e o).val ∈ (e (a ω)).val
    rw [emap o,emap (a ω)]
    exact (ground_map_full_l M wf (a ω) (ground_map_l M wf o)).mpr ⟨o,ho,rfl⟩
  refine (check_forces_generic_l O kp sep wf empty _ (il_archive_test_closed_l ω P θ A want)
    a g e emap).trans ?_
  have h := il_param_archive_sat_l (ext_extensional_l W U) K η (.bound ω) (.bound P) (.bound θ) (.bound A)
    (want.map (fun q => (q.1,.bound q.2)))
  exact h.trans (by simpa only [Definitional.Term.eval,η,List.map_map,Function.comp_def]
    using! (and_iff_right nonempty : ((∃ x, E.mem x (e (a ω))) ∧ _) ↔ _))

end YesMetaZFC.SetTheory.Pmax
