import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveShifts

/-! # 活动商的下一宏层真实可迭代

若商已含 θ，商移位决定下一层的全部平稳集。若商的高度恰为 θ，
则它的下一层是共同正则终点的初段，两者取同一 club 滤子迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ F T V b X Y d U η B j W P a : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z

/-- θ 是 X 的序数高度，任一以 θ 为临界点的同谓词阶段都含 X 为成员。 -/
theoremₛ Dj_iterable_d.height_step_l (it : Dj_iterable_d k θ T V) (cut : Ra_cut_d F T V)
    (ob : M.IsOrdinal b) (lx : Ja_value_d F b X) (height : Ra_height_d θ X) (step : Ja_step_d F X Y) :
    ∃ A, Ra_cut_d F Y A ∧ Dj_iterable_d k θ Y A := by
  have st := it.stage_l Z
  obtain_dep ⟨c,oc,lt⟩ := st.level
  have top := ja_value_congr_l K oc lt fun x xt => (ra_cut_iff_l.mp cut x).trans (and_iff_right xt)
  have out : ¬ M.mem θ X := fun tx => KP.mem_irrefl_d k θ ((height θ).mpr ⟨tx,st.ordinal⟩)
  have bc : M.mem b c := by
    rcases KP.ordinal_trichotomy_l k ob oc with rfl | lt | gt
    · exact (out (ja_value_unique_l K top lx ▸ st.index)).elim
    · exact lt
    · exact (out (ja_value_mono_l K (ob.transitive c gt) top lx θ st.index)).elim
  obtain_dep ⟨e,oe,be⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨Y',ly⟩ := ja_value_exists_l K F e
  obtain rfl := ja_step_unique_l K step (ja_successor_l K ob be lx ly)
  have ec : M.MemberSubset e c := by
    intro i ie
    exact ((be i).mp ie).elim (oc.transitive b bc i) (fun eq => Z.1.eq_of_same_members i b eq ▸ bc)
  obtain_dep ⟨A,trace⟩ := ra_cut_exists_l k F Y
  have hit := ja_endpoint_l Z oe ly (ja_step_spec_l K step).2.2 (ja_value_trans_l K lx) st.ordinal
    (fun i hi => ((height i).mp hi).1)
  exact ⟨A,trace,it.initial_l Z (dj_initial_of_cut_l Z oe oc ec ly top trace cut) hit⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable {h : Dj_active_lift_m k ω η B j θ V W Y P} (r : Dj_regular_lift_d F h)
  (gap : Dj_active_gap_d η B θ T V a W Y) (ed : M.MemberSubset η d)
  (sub : M.MemberSubset U X) (run : Dj_iterate_d k d X U θ θ T V)
  (it : Dj_iterable_d k θ T V) (cut : Ra_cut_d F T V)
include r gap ed sub run it cut

/-- 在同一个实际可迭代层中计算目标端的全部程序。 -/
theoremₛ Dj_regular_lift_d.iterable_l :
    ∃ X' V' P', Dj_iterable_d k θ X' V' ∧ Ra_cut_d F X' V' ∧
      ∃ u : Ra_measured_m k ω θ V' h.target.U X' P', u.V = h.predicate := by
  obtain_dep ⟨b,ob,lt⟩ := h.lift.level
  have src := ja_value_congr_l K ob lt fun z zu => (ra_cut_iff_l.mp r.trace z).trans (and_iff_right zu)
  obtain_dep ⟨Y',step⟩ := ja_step_exists_l K F h.target.U
  have real : ∃ A, Ra_cut_d F Y' A ∧ Dj_iterable_d k θ Y' A := by
    rcases r.shape with tt | bounds
    · obtain_dep ⟨_,_,sys⟩ := r.shifts_l Z gap ed sub run tt
      exact fs_step_iterable_l C h.omega r.uncountable r.regular r.club sys ob src step
    · exact it.height_step_l Z cut ob src bounds.2 step
  obtain_dep ⟨A,trace,active⟩ := real
  have st := active.stage_l Z
  have tw := ja_value_trans_l K lt
  have ty := ja_step_trans_l K tw step
  have eq z zy := ((ra_cut_iff_l.mp trace z).trans (and_iff_right zy)).symm
  have la := ja_value_congr_l K ob src fun z zu => eq z ((ja_step_spec_l K step).2.1 z zu)
  have next := ja_step_congr_l K step fun x xy z zx => eq z (ty x xy z zx)
  obtain_dep ⟨E,ce,fix⟩ := r.fixed
  have tall := h.target.contains_l Z ce fix
  have meet D H (da : M.mem D A) (ha : M.mem H A) : ∃ i, M.mem i D ∧ M.mem i H := by
    obtain_dep ⟨Q,qa,qd,qh⟩ := st.ultra.base.meet D H da ha
    obtain_dep ⟨i,iq⟩ := st.ultra.proper Q qa
    exact ⟨i,qd i iq,qh i iq⟩
  obtain_dep ⟨P',⟨u⟩⟩ := ra_measured_l Z h.omega (tall ω r.uncountable)
    st.ordinal tall meet ob la next
  refine ⟨Y',A,P',active,trace,u,ra_cut_unique_l Z.1 u.cut ?_⟩
  exact ra_cut_iff_l.mpr fun z => (ra_cut_iff_l.mp r.trace z).trans
    (and_congr_right fun zu => eq z ((ja_step_spec_l K step).2.1 z zu))

end YesMetaZFC.SetTheory.InnerModel
