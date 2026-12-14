import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffRelations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreNumeric

/-! # 以 K 中的遗传大小刻画测度极限层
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

/-- 在 K 中给传递集作 κ 以内的编号。把成员矩阵送进极限层后，
背景里的良基性和层内收集一起保证实际坍塌属于该层。 -/
theoremₛ enumeration_l {T} (tr : M.TransitiveSet T) (sm : Dj_small_d k ω d.val T) :
    ∃ A g, M.mem T Y ∧ M.mem A Y ∧ M.MemberSubset A d.val ∧ M.mem g Y ∧
      M.IsSetBijectionFromTo I g A T := by
  obtainₛ Q, sq := ⟪d.val ×ₖ d.val⟫
  obtain_dep ⟨A, R, g, ca, cr, _, ad, rq, out⟩ := sm.numeric_l Z hw sq tr
  have ay := (cut.power_l C hw wk card ad).mpr ca
  have ry := (cut.relation_l C hw wk card sq rq).mpr cr
  have coll : Ra_collect_d Y A := by
    intro X xy _ n φ η
    exact cut.collect_l C hw wk xy φ η
  have graph := out.graph_l
  obtain ⟨ty, gy⟩ := coll.collapse_l Z cut.limit.1 cut.layer ay ry (wf_of_collapse_l Z out.function graph)
    out.function graph (fun x hx => (out.onto x hx).imp fun _ h => h.2)
  exact ⟨A, g, ty, ay, ad, gy, out.bijection_l k⟩

/-- 极限层等于 K 自己计算的 H(κ⁺)。 -/
theoremₛ hereditary_l {σ H} (next : D.IsHartogsNumber J σ d) (hh : H_d J σ H) :
    Y = H.val := by
  have dt := (next.2 d card.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xy
    obtain_dep ⟨T, tr, sm, xt⟩ := cut.member_l C xy
    let t : D.Domain := ⟨T, sm.1⟩
    let a : D.Domain := ⟨x, sm.1.transitive_l Z xt⟩
    have tt : D.TransitiveSet t := fun z hz y hy => tr z.val hz y.val hy
    exact (hh a).mpr (ZF.hmem_of_transitive_l J W tt xt dt (dj_small_core_l Z hw sm))
  · intro xh
    let a : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
    obtain_dep ⟨T, μ, tc, ms, _, f⟩ := (hh a).mp xh
    obtain_dep ⟨_, g⟩ := (next.2 μ (next.1.mem ms)).mp ms
    have sm := dj_core_small_l Z hw (a := T) (d := d) (ZF.exists_compositionInjection W J f g)
    have tr : M.TransitiveSet T.val := by
      intro z zt y yz
      have cz := T.property.transitive_l Z zt
      exact tc.1 ⟨z, cz⟩ zt ⟨y, cz.transitive_l Z yz⟩ yz
    obtain_dep ⟨_, _, ty, _⟩ := cut.enumeration_l C hw wk card tr sm
    exact ja_value_trans_l K cut.layer T.val ty x tc.2.1

end Dj_cutoff_d

end YesMetaZFC.SetTheory.InnerModel
