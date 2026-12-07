import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.Model.Forcing.Ground.Graph

/-! # 在 ZFC 地面识别实际解释扩张的原理论 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 原名的实际求值与内部名商使用同一个力迫判据。
    对任意原句子据此转移真值，将名商的完整 ZFC 保持送到实际求值结构。 -/
theorem val_extension_zfc_l {B R z : M.Domain} (O : Cond_order_d M B R z) (h : M.Models ZFC)
    (wf : _root_.WellFounded M.mem) (empty : ∃ t, Name_d M B t)
    {U : M.Domain → Prop} (g : Generic_d M B R z U) :
    (ext_structure_l (name_domain_l M wf (ground_setlike_l M) B empty) U).Models ZFC := by
  let Z := ZFC.models_zf_l h
  let W := name_domain_l M wf (ground_setlike_l M) B empty
  let F := ext_structure_l W U
  let Q := extension_l M Z B R z U
  have zfc : Q.Models ZFC := preserves_zfc_l O h g
  obtain ⟨t,ht⟩ := id empty
  obtain_dep ⟨x,hx,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B U ht
  let x' : F.Domain := ⟨x,(ext_iff_l M wf (ground_setlike_l M) B empty U x).mpr ⟨t,hx⟩⟩
  obtain ⟨y,_⟩ := name_value_l (R := R) (z := z) (U := U) ht
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => t⟩
  let η : Env F 0 := ⟨Fin.elim0,fun _ => x'⟩
  let ξ : Env Q 0 := ⟨Fin.elim0,fun _ => y⟩
  have values : Val_env_d (E := F) (fun s v => Val_d M B U s v.val) ρ η := by
    intro s
    cases s with
    | bound i => exact Fin.elim0 i
    | free _ => exact hx
  refine ⟨ext_extensional_l W U,fun s hs => (Structure.satisfiesSentence_iff F s).mpr fun free => ?_⟩
  have hQ : Formula.satisfies ξ s.formula := (Structure.satisfiesSentence_iff Q s).mp (zfc.2 s hs) _
  have forced := (forcing_closed_truth_l Z O g s.formula s.freeClosed ρ ξ (fun i => Fin.elim0 i)).mpr hQ
  have actual := (val_formula_eval_l O (ZF.modelsKP Z) (ZF.separates_l Z) g
    wf (ground_setlike_l M) empty s.formula s.freeClosed ρ η values).2.mp forced
  exact (Formula.closed_env_l s.formula s.freeClosed (show η.bound = Fin.elim0 from rfl)).mp actual

end YesMetaZFC.Model.Forcing.Internal
