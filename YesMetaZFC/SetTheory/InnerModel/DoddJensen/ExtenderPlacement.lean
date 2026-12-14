import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderShiftLayer
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRaise
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ShiftPlacement

/-! # 扩张的传递坍塌仍是最大可迭代层的一个元素
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G T F : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
open Ideal

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q L D W p : M.Domain} (pool : Dj_pool_d Λ κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → M.mem R Λ → M.mem R X)
  (choice : Dj_choice_d κ X G) (origin : ∀ a, M.mem a U → M.MemberSubset a κ)
  (target : ∀ a, M.mem a V → M.MemberSubset a δ) (pres : Dj_present_d k Λ κ L U δ D W p A)
include s pool sq full choice origin target pres

/-- 所有 δ 子集已在低迭代中，故其 club 迹与完整 club 谓词在新层上一致。
提升后的支撑移位又使紧邻的后继可迭代，给出严格的层高界。 -/
theoremₛ placed_l {b B P H S}
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ) (club : Oc_club_filter_d δ P)
    (top : Dj_club_top_d k δ P b Λ B) (cut : Ra_cut_d P Y V) (cl : Rd_closed_d Y)
    (sys : Fs_layer_d k ω δ Y H S)
    (root : ∀ ⦃i l f g⦄, Ot_shift_d I δ i l f → Rd_entry_d f g H →
      Dj_base_d k δ Y V δ Y V g ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d y y g) :
    M.mem T Λ := by
  have crit := pres.critical_l Z s.limit.1
  obtain ⟨base, _, cd, _, _, ran⟩ := pres.base_l Z
  have sub : M.MemberSubset A D := fun y ya => ((ran y).mp ya).elim fun _ xy =>
    (base.inject_l Z).1.output_mem_of_pairMember xy
  obtain_dep ⟨m, main⟩ := s.principal_map_l Z (fun x xa => (pool.stock_l Z).constant_l Z cd sub (pool.1.trans_l Z _ cd x (sub x xa)) xa)
  obtain_dep ⟨v, vt, dv⟩ := main.1.2.1 δ crit.hit
  have eq := s.constant_subset_l Z pool sq full crit s.move (fun _ h => h) (fun _ h => h)
    (fun i ik => iff_of_true ik (crit.above i ik)) ((main.2 _ _).mp dv).2
  obtain_dep ⟨g, gg, _, coords⟩ := s.identity_l Z pool sq full crit
  obtain_dep ⟨_, _, shift⟩ := s.shift_layer_l Z sys root choice
    (s.rud_l Z pres pool choice) (eq ▸ vt) ⟨g, gg, coords⟩
  obtain_dep ⟨a, oa, lt⟩ := s.level_l Z pool sq full choice origin target pres
  have same x (xt : M.mem x T) : M.mem x V ↔ M.mem x P := ⟨fun xv => (cut.1 x xv).2, fun xp =>
    cut.2 x (s.subset_landing_l Z pool sq full crit cl xt ((club x).mp xp).1) xp⟩
  obtain_dep ⟨R, trace⟩ := ra_cut_exists_l k P T
  exact (top.place_l C s.omega wd reg club oa (ja_value_congr_l K oa lt same) trace shift).2.1

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
