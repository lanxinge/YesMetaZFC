import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformPrevious

/-! # 代表语言在指定行上的读法
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c d A V n h D m ρ σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 行号与真实行固定后，语言所用的低表及其读法都由该行确定。
只需已有的代表语言，不要求本行的投射满足额外下界。 -/
theoremₛ Ru_at_d.row_l (hw : M.IsOmega ω) (lx : Ra_level_d A X) {g : Ru_kind M}
    (ready : Ru_ready_d k ω c X d g) (tag : Ru_at_d k ω c X θ n g)
    (lev : Rth_level_d k ω c X θ n D ρ) : g.low X ∧ Ru_row_d k ω c X θ D g := by
  cases g with
  | one => exact ⟨trivial,lev.zero_l tag⟩
  | step _ m V σ =>
    obtain ⟨rfl,su,prev⟩ := tag
    obtain ⟨_,oa,ax⟩ := lx
    haveₛ⟨ht,stage⟩ := ready
    haveₛ⟨_,_,_,_,_,height,sub⟩ := stage.layer.initial
    have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
    have ot := (ht.nonempty_limit_l Z oa ax (sx _ stage.layer.wide)).1
    haveₛ⟨_,_,other,next⟩ := lev.prev_l hw su
    obtain ⟨rfl,rfl⟩ := other.unique_l Z hw ot prev
    exact ⟨sx,next⟩

end YesMetaZFC.SetTheory.InnerModel
