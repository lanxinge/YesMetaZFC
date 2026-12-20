import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateLift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestTarget

/-! # 最小覆盖反例给出的高阶商

代表函数取自最小测试等级的前一级。其限制图均属于宏后继，因此早期壳对
宏后继的统一预留直接适用，不必在早期壳内给测试等级另作绝对性证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ η τ B j A i R L N a X Y : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_lift_d.high_target_l (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (lift : Dj_lift_d k ω μ δ κ τ η B j A Φ) (gap : Dj_predicate_gap_d i R κ η j L N a X Y)
    (rel : M.IsSetRelationOn I R i) (prep : Dj_prepared_d k ω μ B j)
    (high : Dj_high_test_d k ω i R η L X) :
    ∃ r, M.IsRestrictionOf I r j L ∧ ∃ h : Dj_test_m k ω R η L a X Y N r,
      Nonempty (Dj_target_m h) ∧ ∃ u s p, M.mem u η ∧ M.SuccessorOf s u ∧ Ra_thull_d X h.G s R p X := by
  obtain_dep ⟨r,res,base⟩ := gap.restrict_l Z hw lift.toLr_map_d
  obtain_dep ⟨c,P,β,O,n,G,H,m,S,T,src,ob,ord,d,mn,g,jump,u,s,p,_,_,ue,_,us,gen⟩ := high
  obtain_dep ⟨Ξ,stock⟩ := ra_stock_exists_l Z X Y S
  let h : Dj_test_m k ω R η L a X Y N r := ⟨base,c,P,β,O,n,G,H,m,S,T,Ξ,src,ob,ord,d,mn,g,jump,stock⟩
  obtain_dep ⟨D,E,raw⟩ := dj_gap_raw_l Z η X Ξ r
  have wf := prep.well_founded_l C hw wm reg lift.toLr_map_d lift.image gap.fixed gap.move
    gap.source gap.gap res stock.sub_l raw
  have ie := lift.height.transitive κ lift.above i gap.support
  have fix x (xk : M.mem x κ) := (res.2 x x).mpr
    ⟨((gap.height x).mp (lift.height.transitive κ lift.above x xk)).1,lift.fixed x xk⟩
  exact ⟨r,res,h,h.target_l Z raw wf ie rel (fix i gap.support)
    (fun x xi => fix x (lift.limit.1.transitive i gap.support x xi)),u,s,p,ue,us,gen⟩

end YesMetaZFC.SetTheory.InnerModel
