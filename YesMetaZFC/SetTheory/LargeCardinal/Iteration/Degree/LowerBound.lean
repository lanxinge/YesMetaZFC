import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FixedEntry

/-! # 各站投射的像不越过极限投射
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i a b A V n t H D q p v : M.Domain}
variable {β E B T U G ρ τ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (hw : M.IsOmega ω) (sy : Spred_d I e Y B S)
    (ht : Ra_height_d β Y) (dst : Rth_level_d k ω e Y β n E τ)
    (stable : Ild_stable_d k ω G H P n) (tabs : Ild_tables_d k ω H P n E)
include hw sy ht dst stable tabs

/-- 设 a 低于原站的本行投射。对任一极限参数 p，在共同后站有一份
关于 p 的原像的真表，再用投影取得极限里的整表。 -/
theoremₛ Ild_limit_d.lower_l (wy : M.mem ω Y)
    (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (ab : Rd_entry_d a b f) (ar : M.mem a ρ) : M.mem b τ := by
  haveₛ⟨_,ob,ly⟩ := sys.level
  haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
  have ax := (sys.elementary_l Z src.1 src.2.1 sy).inject.1.input_mem_of_pairMember ab
  have ot := (src.2.2.1.nonempty_limit_l Z oa lx ax).1
  have at' := src.2.2.2.unfold_l.2.1.sub_l ot _ ar
  have bt := (sys.ordinal_l Z src sy ht ab).mp at'
  refine dst.above_full_l Z hw ob ly ht wy bt fun p py => ?_
  haveₛ⟨t,U,C,g,j,q,later,edge,qp⟩ := sys.later src.1 p py
  haveₛ⟨_,_,_,_,_,row⟩ := sys.row_l Z hw dst.unfold_l.1 later
  have map := sys.elementary_l Z later row.2.1 sy
  have step := sys.arrow_l Z src row edge
  haveₛ⟨v,_,av⟩ := step.inject.1.2.2 _ ax
  have inside := (stable.move_l src row edge _ _ av).1.mp ar
  haveₛ⟨T,tu,hit⟩ := row.2.2.2.unfold_l.2.1.2 _ inside q (map.inject.1.input_mem_of_pairMember qp)
  haveₛ⟨V,vy,tv⟩ := map.inject.1.2.2 _ tu
  exact ⟨V,vy,(tabs.table_l row (sys.commutes_l Z src.1 later edge av ab) qp tv).mp hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
