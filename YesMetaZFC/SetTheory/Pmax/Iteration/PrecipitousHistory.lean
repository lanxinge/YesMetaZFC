import YesMetaZFC.SetTheory.Pmax.Iteration.PrecipitousCut
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionSyntax

/-! # 实际全长迭代各行的内部 precipitousness -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原关系初等箭头搬运源内的分割判据。 -/
theorem il_native_precipitous_image_l {ω N d R C b T q κ J w k j : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I d N R) (dst : Smdl_d I b C T)
    (map : Smap_d I ω d b N C q) (kpN : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (ww : Rd_entry_d ω w q) (kk : Rd_entry_d κ k q) (jj : Rd_entry_d J j q)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1)
      ⟨ω,map.1.1.input_mem_of_pairMember ww⟩ ⟨κ,map.1.1.input_mem_of_pairMember kk⟩
      ⟨J,map.1.1.input_mem_of_pairMember jj⟩) :
    Id_precipitous_d (M := smdl_structure_l I (R := T) dst.2.1)
      ⟨w,map.1.1.output_mem_of_pairMember ww⟩ ⟨k,map.1.1.output_mem_of_pairMember kk⟩
      ⟨j,map.1.1.output_mem_of_pairMember jj⟩ := by
  have kpC := map.native_models_l Z hw src dst kpN
  let A := smdl_structure_l I (R := R) src.2.1
  let B := smdl_structure_l I (R := T) dst.2.1
  let ρ : Env A 3 := ⟨fun n => [⟨ω,map.1.1.input_mem_of_pairMember ww⟩,⟨κ,map.1.1.input_mem_of_pairMember kk⟩,⟨J,map.1.1.input_mem_of_pairMember jj⟩].get n,
    fun _ => ⟨ω,map.1.1.input_mem_of_pairMember ww⟩⟩
  let η : Env B 3 := ⟨fun n => [⟨w,map.1.1.output_mem_of_pairMember ww⟩,⟨k,map.1.1.output_mem_of_pairMember kk⟩,
    ⟨j,map.1.1.output_mem_of_pairMember jj⟩].get n,fun _ => ⟨w,map.1.1.output_mem_of_pairMember ww⟩⟩
  let f := id_precipitous_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have tr := smap_source_l I Z hw src dst map f (id_precipitous_m_freeClosed _ _ _ rfl rfl rfl) ρ η
    (Fin.cases ww (Fin.cases kk (Fin.cases jj (fun i => Fin.elim0 i))))
  exact (id_precipitous_sat_l kpC.1 η ..).mp (tr.mp ((id_precipitous_sat_l kpN.1 ρ ..).mpr prec))

/-- 根小模型的分割判据经成员截面转移到大根，再沿实际根箭头传到任意大行。 -/
theorem il_lifted_precipitous_l {ω z κ J V c m D d N R S P i q b C T w k j : M.Domain}
    {v : Fin 8 → M.Domain} (hw : M.IsOmega ω) (h : Il_lifted_d Z ω z κ J V c m D v)
    (sub : Ssub_d I c d N R D S) (mN : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (wD : M.mem ω D) (kD : M.mem κ D) (jD : M.mem J D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) sub.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ kD⟩ ⟨m,mN⟩ ⟨P,pN⟩)
    (wm : (smdl_structure_l I (R := S) sub.target.2.1).IsOmega ⟨ω,wD⟩)
    (wk : (smdl_structure_l I (R := S) sub.target.2.1).MemberSubset ⟨ω,wD⟩ ⟨κ,kD⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := S) sub.target.2.1) ⟨ω,wD⟩ ⟨κ,kD⟩ ⟨J,jD⟩)
    (bi : Rd_entry_d i b (v 4)) (dst : Smdl_d I b C T)
    (zi : It_map_d (v 5) z i q) (ww : Rd_entry_d ω w q) (kk : Rd_entry_d κ k q) (jj : Rd_entry_d J j q) :
    let map := h.1.elementary z i q c N R b C T zi h.2.2.1.1 bi sub.source dst
    Id_precipitous_d (M := smdl_structure_l I (R := T) dst.2.1)
      ⟨w,map.1.1.output_mem_of_pairMember ww⟩ ⟨k,map.1.1.output_mem_of_pairMember kk⟩
      ⟨j,map.1.1.output_mem_of_pairMember jj⟩ := by
  dsimp only
  have root := (il_cut_precipitous_l Z sub mN cut wD kD jD pN kpD kpN budget wm wk).mp prec
  have map := h.1.elementary z i q c N R b C T zi h.2.2.1.1 bi sub.source dst
  exact il_native_precipitous_image_l Z hw sub.source dst map kpN ww kk jj root

end YesMetaZFC.SetTheory.Pmax
