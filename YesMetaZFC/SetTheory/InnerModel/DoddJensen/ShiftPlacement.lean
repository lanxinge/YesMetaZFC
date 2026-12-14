import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftLayer

/-! # 有限支撑层及其测度迹均属于最大可迭代层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y W F a b D V : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
open Ideal
variable (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
  (club : Oc_club_filter_d δ F) (top : Dj_club_top_d k δ F b D V)
include hw wd reg club top

theoremₛ Dj_club_top_d.place_l {H S} (oa : M.IsOrdinal a)
    (ly : Ja_value_d F a Y) (cut : Ra_cut_d F Y W) (s : Fs_layer_d k ω δ Y H S) :
    M.mem a b ∧ M.mem Y D ∧ M.mem W D := by
  obtain_dep ⟨c, oc, ac⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨T, lt⟩ := ja_value_exists_l K F c
  have step := ja_successor_l K oa ac ly lt
  obtain_dep ⟨P, trace, it⟩ := fs_step_iterable_l C hw wd reg club s oa ly step
  obtain_dep ⟨ob, ld, _, _, max⟩ := top
  have cb := max c ⟨oc,T,P,it,trace,lt,(it.stage_l Z).index⟩
  have ab := cb a ac.predecessor_mem
  have yd := ja_value_mem_l K ab ly ld
  exact ⟨ab,yd,(ja_value_closed_l K ob ld).2 Y yd W cut⟩

theoremₛ Dj_iterate_d.placed_l (ux : M.MemberSubset U X) (p : Dj_iterate_d k κ X U δ δ Y W)
    (oa : M.IsOrdinal a) (ly) (cut) : M.mem a b ∧ M.mem Y D ∧ M.mem W D := by
  obtain_dep ⟨_,_,_,_,shift,_⟩ := p.shift_l Z hw wd reg ux
  exact top.place_l C hw wd reg club oa ly cut shift

end YesMetaZFC.SetTheory.InnerModel
