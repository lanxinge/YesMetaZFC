import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFinite
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRange

/-! # Dodd–Jensen 覆盖定理的不可数正则情形

最小反例给出同一个反射壳。局部底集已由固定谓词提升排除。
在剩下的活动分支，生成性和程序保持在同一首个遗漏等级相遇，
因而可以在 K 中用一份小壳覆盖整个逐点像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ τ H a X : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (no : ¬ Im_measurable_d Z)
include hw wm reg no

theoremₛ Dj_failure_d.impossible_l (bad : Dj_failure_d k ω μ τ H) : False := by
  let φ : Lr_formula := ⟨1,dj_tail_rules_m .newest,by closedₛ⟩
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  obtain_dep ⟨δ,hd⟩ := ZF.exists_hartogsNumber Z I μ
  obtain_dep ⟨κ,η,B,j,A,S,s,g,_⟩ := fillₛ bad.mouse_hull_l via [bad.size, [φ]]
  obtain_dep ⟨m,d,D,U,move⟩ := g.moved
  obtain_dep ⟨θ,F,T,V,b,W,Y,P,tt,run,it,cut,gap,h,r⟩ := fillₛ g.regular_lift_l via []
  obtain_dep ⟨v,p,_,ve,gen⟩ := fillₛ g.generated_l via
    [show φ ∈ [φ] from List.mem_singleton.mpr rfl, r.regular, r.low, r.club, h.toRa_measured_m, h.degree]
  have sub := (move.station.stage_l Z g.first.1.mouse_l).2
  obtain_dep ⟨_,_,_,it',cut',u,eq⟩ := fillₛ r.iterable_l via [move.above]
  exact g.large (fillₛ r.cover_l via [run.stage_l, gap.inside, g.toDj_lift_d])

/-- X 是序数集，大小至多为不可数正则基数 μ。覆盖集在 K 内，大小界在背景中计算。 -/
theoremₛ dj_regular_cover_l (oa : M.IsOrdinal a) (sub : M.MemberSubset X a)
    (small : M.CardinalLessOrEqual I X μ) : Dj_cover_d k ω μ X := by
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨_,_,bad⟩ := dj_first_failure_l Z oa (show Dj_uncovered_d k ω μ a from ⟨X,sub,small,fail⟩)
  balance [bad.impossible_l]

end YesMetaZFC.SetTheory.InnerModel
