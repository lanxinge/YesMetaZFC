import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleSeed
import YesMetaZFC.SetTheory.Pmax.Iteration.UniformTransport
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorBudget
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 后继所需的理论、理想及相对幂集沿实际根箭头运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 传递行的精确参数。可数性来自所在阶段的构造，独立于这些可运输性质。 -/
structure Co_row_d (ω c X R κ J P : M.Domain) : Prop where
  transitive : M.TransitiveSet X
  model : Smem_d I c X R
  kappa_mem : M.mem κ X
  ideal_mem : M.mem J X
  power_mem : M.mem P X
  kp : (smdl_structure_l I (R := R) model.1.2.1).Models KP
  limit : M.IsLimitOrdinal κ
  bounded : Id_bounded_d κ J
  theory : Sc_theory_d I ω X R
  uniform : Sc_uniform_d I ω X R κ
  power : FilterZF.Source_d X κ P
  ideal : Id_ideal_d (M := smdl_structure_l I (R := R) model.1.2.1) ⟨κ,kappa_mem⟩ ⟨J,ideal_mem⟩
  normal : Id_normal_d (M := smdl_structure_l I (R := R) model.1.2.1) ⟨κ,kappa_mem⟩ ⟨J,ideal_mem⟩

theorem Co_row_d.proper_l {ω c X R κ J P : M.Domain} (src : Co_row_d Z ω c X R κ J P) : ¬ M.mem κ J :=
  fun kj => src.ideal.2 ((src.model.2 κ J).mpr ⟨src.kappa_mem,src.ideal_mem,kj⟩)

/-- 给定传递目标，根箭头运送实际参数，目标的相对幂集覆盖目标内全部 κ 子集。 -/
theorem Co_row_d.image_l {ω c X R κ J P d Y S f : M.Domain}
    (hw : M.IsOmega ω) (src : Co_row_d Z ω c X R κ J P)
    (trans : M.TransitiveSet Y) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y f) :
    ∃ a B C, Rd_entry_d κ a f ∧ Rd_entry_d J B f ∧ Rd_entry_d P C f ∧ Co_row_d Z ω d Y S a B C := by
  obtain_dep ⟨a,aY,ka⟩ := map.1.1.2.2 κ src.kappa_mem
  obtain_dep ⟨B,BY,jb⟩ := map.1.1.2.2 J src.ideal_mem
  obtain_dep ⟨C,CY,pc⟩ := map.1.1.2.2 P src.power_mem
  have kp := map.native_models_l Z hw src.model.1 dst.1 src.kp
  have bound : Id_bounded_d a B := by
    let φ : Formula 1 2 := id_bounded_m (.bound 0) (.bound 1)
    let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => J),fun _ => κ⟩
    let η : Env M 2 := ⟨Fin.cases a (fun _ => B),fun _ => a⟩
    exact (id_bounded_sat_l η (.bound 0) (.bound 1)).mp
      ((smap_delta_l I Z hw src.transitive trans src.model dst map φ
        (id_bounded_m_freeClosed _ _ rfl rfl) (id_bounded_delta_l ..) ρ η (Fin.cases ka (fun _ => jb))).mp
        ((id_bounded_sat_l ρ (.bound 0) (.bound 1)).mpr src.bounded))
  have normal : Id_normal_d (M := smdl_structure_l I (R := S) dst.1.2.1) ⟨a,aY⟩ ⟨B,BY⟩ := by
    let L := smdl_structure_l I (R := R) src.model.1.2.1
    let N := smdl_structure_l I (R := S) dst.1.2.1
    let ρ : Env L 2 := ⟨Fin.cases ⟨κ,src.kappa_mem⟩ (fun _ => ⟨J,src.ideal_mem⟩),fun _ => ⟨κ,src.kappa_mem⟩⟩
    let η : Env N 2 := ⟨Fin.cases ⟨a,aY⟩ (fun _ => ⟨B,BY⟩),fun _ => ⟨a,aY⟩⟩
    let φ : Formula 1 2 := id_normal_m (.bound 0) (.bound 1)
    exact (id_normal_sat_l kp.1 η (.bound 0) (.bound 1)).mp
      ((smap_source_l I Z hw src.model.1 dst.1 map φ (id_normal_m_freeClosed _ _ rfl rfl)
        ρ η (Fin.cases ka (fun _ => jb))).mp ((id_normal_sat_l src.kp.1 ρ (.bound 0) (.bound 1)).mpr src.normal))
  exact_pack ⟨a,B,C,ka,jb,pc,trans,dst,aY,BY,CY,kp,
    (map.limit_l Z hw src.transitive trans src.model dst ka).mp src.limit,bound,
    src.theory.map_l I Z hw src.model.1 dst.1 map,
    il_uniform_image_l Z hw src.model.1 dst.1 (rf_ext_mem_l I Z.1 src.transitive src.model)
      (rf_ext_mem_l I Z.1 trans dst) map ka src.uniform,
    map.power_l Z hw src.transitive trans src.model dst ka pc src.power,
    il_native_ideal_image_l Z hw src.model.1 dst.1 map ka jb src.ideal,normal⟩

end YesMetaZFC.SetTheory.Pmax
