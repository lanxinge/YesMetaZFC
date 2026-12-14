import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationRudimentary

/-! # 编码沿相对 Jensen 微后继保持
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ L : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {D : M.Domain} (t : Rj_algebra_d κ L G) (cd : Rj_coded_d L G D)

variable (l : M.Models KP) in
private set_predicate Rj_micro_member_d / rj_micro_member_m (S W y) in M using l, l.1 :=
  ⟪y ∈ S ∨ rd_value_sat_l(S,y) ∨ ∃ x ∈ S, Ra_cut_d(W,x,y)⟫

private theoremₛ rj_micro_member_delta_l {n} (S W y : Term n) : (rj_micro_member_m S W y).IsDelta0 :=
  .disj (.mem ..) (.disj (rd_value_delta_l ..) (.existsMem _ (ra_cut_delta_l ..)))

namespace Rj_coded_d
include Z t cd

/-- 先收集有限基的所有输出，再同时加入每个输入的谓词截面。
最后由有界分离加入完整的后继集，作为下轮的单个参数。 -/
theoremₛ step_l {S W T} (sd : M.mem S D) (wd : M.mem W D) (st : Ra_step_d W S T) :
    ∃ E, Rj_coded_d L G E ∧ M.mem T E := by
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
  let φ : Formula 1 4 := rj_micro_member_m (.bound 0) (.bound 1) (.bound 3)
  obtain_dep ⟨E, ce, _, add⟩ := cc.form_l Z t (φ := φ) (rj_micro_member_delta_l ..)
    (rj_micro_member_m_freeClosed _ _ _ rfl rfl rfl) (fun s w _ y => Rj_micro_member_d s w y)
    (fun ρ => rj_micro_member_sat_l k ρ _ _ _)
  exact ⟨E, ce, add S W S T (bc _ sb) (bc _ wb) (bc _ sb) tc (fun y _ => st y)⟩

theoremₛ micro_l {A S T}
    (read : ∀ {E} (h : Rj_chart_m L G E), Rj_rel_d L G (fun x _ => M.mem (h.π x) A)) (sd) (tr : M.TransitiveSet S) (st : Ra_micro_d A S T) :
    ∃ E, Rj_coded_d L G E ∧ M.mem T E := by
  obtain_dep ⟨R, rs, step⟩ := (ra_micro_iff_l k).mp st
  obtain_dep ⟨B, cb, _, rb⟩ := cd.successor_l Z t sd rs
  obtain_dep ⟨W, trace⟩ := ra_cut_exists_l k A R
  obtain_dep ⟨C, cc, bc, wc⟩ := cb.cut_l Z t read rb trace
  refine cc.step_l Z t (bc _ rb) wc ?_
  have rt := ra_succ_trans_l Z.1 tr rs
  intro y
  refine (step y).trans (or_congr_right (or_congr_right (exists_congr fun x => and_congr_right fun xr => ?_)))
  rw [ra_cut_iff_l, ra_cut_iff_l]
  exact forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun zx =>
    ((ra_cut_iff_l.mp trace z).trans (and_iff_right (rt x xr z zx))).symm)

end Rj_coded_d

include Z in
/-- 归纳对象是模型内的自然数，归纳性质为「整层属于某个可编码传递集」。
取并时只需逐个元素有一个这样的容器。 -/
theoremₛ Rj_algebra_d.successor_l {ω A T x} (hw : M.IsOmega ω) (alg : Rj_algebra_d κ L G)
    (trace : ∀ {E} (h : Rj_chart_m L G E), Rj_rel_d L G (fun a _ => M.mem (h.π a) A))
    (sep : ∀ F, ∃ B, ∀ i, M.mem i B ↔ M.mem i ω ∧
      ∀ S, Rd_entry_d i S F → ∃ D, Rj_coded_d L G D ∧ M.mem S D)
    (step : Ja_step_d A L T) (xt : M.mem x T) : ∃ D, Rj_coded_d L G D ∧ M.mem x D := by
  obtain_dep ⟨_, F, fn, start, next, tr, _, cover⟩ := ja_step_finite_l Z hw alg.trans step
  have all := hw.induction (fun i => ∀ S, Rd_entry_d i S F → ∃ D, Rj_coded_d L G D ∧ M.mem S D)
    (sep F) (by
      intro o zero S os
      have eq := fn.1.2 o L S (start o zero) os
      exact eq ▸ (alg.coded_l Z).self_l Z alg) (by
      intro i iw ih l li S ls
      obtain_dep ⟨R, _, ir⟩ := fn.2.2 i iw
      obtain_dep ⟨D, cd, rd⟩ := ih R ir
      exact Rj_coded_d.micro_l Z alg cd trace rd (tr i R ir).2 (next i l R S li ir ls))
  obtain_dep ⟨i, S, is', xs⟩ := (cover x).mp xt
  obtain_dep ⟨D, cd, sd⟩ := all i (fn.input_mem_of_pairMember is') S is'
  exact ⟨D, cd, cd.1 S sd x xs⟩

end YesMetaZFC.SetTheory.InnerModel
