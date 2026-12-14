import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerRudimentary

/-! # 编码沿相对 Jensen 微后继保持
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {D : M.Domain} (t : Dj_tower_d k ω κ L U δ V j X Y H) (cd : Dj_coded_d k ω L δ j H D)

variable (l : M.Models KP) in
private set_predicate Dj_micro_member_d / dj_micro_member_m (S W y) in M using l, l.1 :=
  ⟪y ∈ S ∨ rd_value_sat_l(S,y) ∨ ∃ x ∈ S, Ra_cut_d(W,x,y)⟫

private theoremₛ dj_micro_member_delta_l {n} (S W y : Term n) : (dj_micro_member_m S W y).IsDelta0 :=
  .disj (.mem ..) (.disj (rd_value_delta_l ..) (.existsMem _ (ra_cut_delta_l ..)))

namespace Dj_coded_d
include t cd

/-- 先收集有限基的所有输出，再同时加入每个输入的谓词截面。
最后由有界分离加入完整的后继集，作为下轮的单个参数。 -/
theoremₛ step_l {S W T} (sd : M.mem S D) (wd : M.mem W D) (st : Ra_step_d W S T) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.mem T E := by
  obtain_dep ⟨B, cb, db, vals⟩ := cd.values_l Z t
  have sb := db S sd
  have wb := db W wd
  let cut : Formula 1 4 := .conj (.mem (.bound 3) (.bound 0)) (.mem (.bound 3) (.bound 1))
  obtain_dep ⟨C, cc, bc, trace⟩ := cb.form_l Z t (φ := cut) (.conj (.mem ..) (.mem ..))
    ⟨⟨rfl,rfl⟩,rfl,rfl⟩ (fun x y _ u => M.mem u x ∧ M.mem u y)
    (fun _ => by simp only [cut, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]; rfl)
  have tc : M.MemberSubset T C := by
    intro y yt
    rcases (st y).mp yt with ys | ⟨r, a, b, c, ha, hb, hc, val⟩ | ⟨x, xs, xy⟩
    · exact bc _ (cb.1 S sb _ ys)
    · exact bc _ (vals y ⟨r, a, b, c, cd.1 S sd _ ha, cd.1 S sd _ hb, cd.1 S sd _ hc, val⟩)
    · have xb := cb.1 S sb x xs
      exact trace x W W y xb wb wb (fun u uy => cb.1 x xb u (xy.1 u uy).1) (fun _ _ => ra_cut_iff_l.mp xy _)
  let φ : Formula 1 4 := dj_micro_member_m (.bound 0) (.bound 1) (.bound 3)
  obtain_dep ⟨E, ce, _, add⟩ := cc.form_l Z t (φ := φ) (dj_micro_member_delta_l ..)
    (dj_micro_member_m_freeClosed _ _ _ rfl rfl rfl) (fun s w _ y => Dj_micro_member_d s w y)
    (fun ρ => dj_micro_member_sat_l k ρ _ _ _)
  exact ⟨E, ce, add S W S T (bc _ sb) (bc _ wb) (bc _ sb) tc (fun y _ => st y)⟩

theoremₛ micro_l {A S T} (bound : ∀ z, M.mem z A → M.MemberSubset z κ)
    (cut : Ra_cut_d A X U) (sd) (tr : M.TransitiveSet S) (st : Ra_micro_d A S T) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.mem T E := by
  obtain_dep ⟨R, rs, step⟩ := (ra_micro_iff_l k).mp st
  obtain_dep ⟨B, cb, _, rb⟩ := cd.successor_l Z t sd rs
  obtain_dep ⟨W, trace⟩ := ra_cut_exists_l k A R
  obtain_dep ⟨C, cc, bc, wc⟩ := cb.cut_l Z t bound cut rb trace
  refine cc.step_l Z t (bc _ rb) wc ?_
  have rt := ra_succ_trans_l Z.1 tr rs
  intro y
  refine (step y).trans (or_congr_right (or_congr_right (exists_congr fun x => and_congr_right fun xr => ?_)))
  rw [ra_cut_iff_l, ra_cut_iff_l]
  exact forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun zx =>
    ((ra_cut_iff_l.mp trace z).trans (and_iff_right (rt x xr z zx))).symm)

end Dj_coded_d

end YesMetaZFC.SetTheory.InnerModel
