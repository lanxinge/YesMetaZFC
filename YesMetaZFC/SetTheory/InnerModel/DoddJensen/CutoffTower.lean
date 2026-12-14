import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTower

/-! # 从截断层的实际迭代得到整条扩张序列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

namespace Dj_cutoff_d
variable {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (cut : Dj_cutoff_d k ω d.val U V b Y)
include hw wk card cut

variable {δ T P j X : M.Domain} (cc : Dj_cc_d ω d.val V) (leg : Dj_leg_d k d.val Y V δ T P j)
  (orig : ∀ a, M.mem a V → M.MemberSubset a d.val)
  (target : ∀ a, M.mem a P → M.MemberSubset a δ) (cp : Dj_core_d k ω P)
include cc leg orig target cp

theoremₛ pass_l (a : M.Domain) (r : Dj_station_d k ω d.val X V δ a) :
    ∃ t e, Dj_pass_d k ω d.val X V δ P j t a e := by
  obtain_dep ⟨B, R, p, A, code, pres⟩ := r
  obtain_dep ⟨G, H, F, pool, ext⟩ := cut.extend_l C hw wk card cc leg pres
  obtainₛ Q, sq := ⟪d.val ×ₖ d.val⟫
  have choice := pres.choice_l Z hw ext.limit.1 pool (fun _ sub => (cut.power_l C hw wk card sub).mpr)
  have fix := (leg.base_l Z (fun x xv => (cut.trace.1 x xv).1)).2.2.2
  obtain_dep ⟨m, W', q, E, main, trace, next, comp⟩ := ext.raise_l Z pool sq
    (fun _ sub => (cut.relation_l C hw wk card sq sub).mpr) choice orig target pres cp fix
  obtain_dep ⟨e, dst⟩ := rd_quad_exists_l k H W' q E
  obtain_dep ⟨z, zm⟩ := I.total F m
  obtain_dep ⟨c, gc⟩ := I.total G z
  obtain_dep ⟨u, ec⟩ := I.total e c
  obtain_dep ⟨t, at'⟩ := I.total a u
  exact ⟨t, e, c, B, R, p, A, H, W', q, E, G, F, m, ⟨u, ec, at'⟩, code, dst,
    ⟨z, zm, gc⟩, pres, next, pool, ext.raw, main, trace, comp⟩

theoremₛ tower_l {B R p A} (src : Dj_present_d k ω d.val X V δ B R p A) :
    ∃ H, Dj_tower_d k ω d.val X V δ P j Y T H := by
  obtain_dep ⟨a, code⟩ := rd_quad_exists_l k B R p A
  obtain_dep ⟨H, log⟩ := dj_log_l Z C hw ⟨a, B, R, p, A, code, src⟩
    (cut.pass_l C hw wk card cc leg orig target cp)
  refine ⟨H, hw, (leg.base_l Z (fun x xv => (cut.trace.1 x xv).1)).1, (cut.iterable.stage_l Z).limit_l,
    fun _ sub => (cut.power_l C hw wk card sub).mpr,
    fun sq _ sub => (cut.relation_l C hw wk card sq sub).mpr, orig, target, log, ?_⟩
  intro r s rs
  obtain ⟨pres, pool⟩ := log.left_l Z r
  obtain ⟨raw, main, trace, comp⟩ := log.right_l Z r s rs
  exact ⟨cut.extension_l C hw wk card leg pres pool raw, main, trace, comp⟩

end Dj_cutoff_d

/-- 上层迭代的目标和谓词一旦落入 K，即可在固定的底层迭代上任意有限次扩大代表族。 -/
theoremₛ Dj_break_d.tower_l {d} {Q a X i δ L P}
    (wk : M.mem ω d.val) (card : D.IsCardinal J d) (cut : Dj_cutoff_d k ω d.val U V b Y)
    (br : Dj_break_d k ω d.val Q U a X V) (cc : Dj_cc_d ω d.val V)
    (p : Dj_iterate_d k d.val X V i δ L P) (cl : Dj_core_d k ω L) (cp : Dj_core_d k ω P) :
    ∃ T j H, Dj_tower_d k ω d.val X V δ P j Y T H := by
  obtain_dep ⟨T, t, _⟩ := br.cutoff_iterate_l C hw wk card cut p
  obtain_dep ⟨j, leg⟩ := t.leg_l Z
  obtain_dep ⟨f, big⟩ := p.leg_l Z
  obtain_dep ⟨A, present⟩ := big.present_l Z (fun x xv => (br.cut.1 x xv).1) cl cp
  exact ⟨T, j, cut.tower_l C hw wk card cc leg br.stage.ultra.base.bounds
    t.stage_l.ultra.base.bounds cp present⟩

end YesMetaZFC.SetTheory.InnerModel
