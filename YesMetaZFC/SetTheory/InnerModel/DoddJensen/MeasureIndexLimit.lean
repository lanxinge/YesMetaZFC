import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation

/-! # 迭代箭头保持极限层号
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_leg_d.cofinal_l (hw : M.IsOmega ω) (leg : Dj_leg_d k κ X U δ Y V j) :
    Ra_cofinal_d Y j := by
  haveₛ⟨_, _, _, _, _, _, _, _, _, _, _, _, hist, _, so, si, map⟩ := leg
  exact ((dj_history0_iff_l k).mp hist).cofinal_l Z hw map so si

/-- 把源层中包住给定代表的真初段一并送过去。目标中的每个集合都落入某个真初段，
因此目标的宏层号也是极限。 -/
theoremₛ Dj_iterate_d.limit_level_l {d i a b}
    (hw) (ux : M.MemberSubset U X) (lim : M.IsLimitOrdinal a)
    (lx : Ja_value_d U a X) (p : Dj_iterate_d k d X U i δ Y V)
    (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y) : M.IsLimitOrdinal b := by
  haveₛ⟨j, leg⟩ := p.leg_l Z
  have cof := leg.cofinal_l Z hw
  haveₛ⟨s, _⟩ := leg.base_l Z ux
  haveₛ⟨_, _, _, _, src, dst, g⟩ := s.graph
  have tx := ja_value_trans_l K lx
  have cover y (hy : M.mem y Y) : ∃ t B, M.mem t b ∧ Ja_value_d V t B ∧ M.mem y B := by
    haveₛ⟨x, z, xz, yz⟩ := cof y hy
    haveₛ⟨r, ra, A, la, xa⟩ := (ja_limit_l K lim lx x).mp (g.inject.1.input_mem_of_pairMember xz)
    haveₛ⟨t, _, rt⟩ := g.inject.1.2.2 r (ja_value_ordinals_l K lim.1 lx r ra)
    haveₛ⟨B, by', ab⟩ := g.inject.1.2.2 A (ja_value_mem_l K ra la lx)
    obtain ⟨ot, lb⟩ := g.level_l I Z src dst tx s.trans (ja_value_closed_l K lim.1 lx)
      rt ab (lim.1.mem ra) la
    exact ⟨t, B, ra_level_lt_l K ob ot ly lb by', lb,
      ja_value_trans_l K lb z ((g.mem_l k src dst xz ab).mp xa) y yz⟩
  haveₛ⟨t, _, tb, _⟩ := cover δ p.stage_l.index
  refine ⟨ob, ⟨t, tb⟩, ?_⟩
  intro r rb
  haveₛ⟨A, la⟩ := ja_value_exists_l K V r
  haveₛ⟨u, _, ub, lb, ab⟩ := cover A (ja_value_mem_l K rb la ly)
  exact ⟨u, ub, ra_level_lt_l K (ob.mem ub) (ob.mem rb) lb la ab⟩

end YesMetaZFC.SetTheory.InnerModel
