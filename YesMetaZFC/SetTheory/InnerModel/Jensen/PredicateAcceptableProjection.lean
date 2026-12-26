import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStableProjection

/-! # 可接受的极限层中原载体与压扁层的共同投射计算 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R d i b A V h H D β B T U W ρ : M.Domain}
variable {ν K τ n χ κ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (ck : M.IsCardinal I κ)
    (lt : M.IsLimitOrdinal τ) (acc : Ra_acceptable_d k A τ)
    (bt : M.mem β τ) (lx : Ja_value_d A β X) (step : Ja_step_d A X T)
    (low : Ra_layer_d A ν U) (kn : M.mem κ ν)
    (level : Ra_layer_d B χ W) (uw : M.MemberSubset U W)
    (model : Spred_d I e W H R) (wt : M.mem W T) (ht : M.mem H T)
include hw wk ck lt acc bt lx step low kn level uw model wt ht

/-- 构造到一个极限层可接受，且解释结构的载体和谓词在某个更早的宏后继内。
实际载体 W 可以是这一宏后继的直接前驱，也可以是压扁后的更小层。 -/
theoremₛ Ra_acceptable_d.floor_l : Rth_floor_d k ω e W χ κ := by
  haveₛ⟨Y,ly⟩ := ja_value_exists_l K A τ
  haveₛ⟨c,oc,next⟩ := KP.ordinal_successor_l k (lt.1.mem bt)
  haveₛ⟨d,dt,bd⟩ := lt.2.2 _ bt
  have ct : M.mem c τ := by
    have sub : M.MemberSubset c d := fun i ic =>
      ((next i).mp ic).elim ((lt.1.mem dt).transitive _ bd _) (fun h => Z.1.eq_of_same_members i β h ▸ bd)
    exact KP.ordinal_mem_transitive_of_subset_l k oc (lt.1.mem dt) sub lt.1.transitive dt
  haveₛ⟨V,lv⟩ := ja_value_exists_l K A c
  obtain rfl := ja_step_unique_l K (ja_successor_l K (lt.1.mem bt) next lx lv) step
  have ty := ja_value_mem_l K ct lv ly
  haveₛ⟨_,_,_,hu⟩ := id low
  have ky := ja_value_trans_l K ly _ ty _ (ja_value_trans_l K lv _ wt _ (uw _ ((hu _).mp kn).1))
  have card := ra_card_l Z ck ky
  haveₛ⟨b,ob,lw,h⟩ := level
  exact card.outer_floor_l Z hw lt.1 ly acc wk ob lw h low kn uw model oc lv wt ht ty

/-- 第一处小投射等于 κ，也是余下所有内部有限行的投射。 -/
theoremₛ Rth_drop_d.acceptable_l (drop : Rth_drop_d k ω e W χ κ n D ρ) :
    ρ = κ ∧ Rth_tail_d k ω e W χ n κ := by
  haveₛ floor := acc.floor_l via []
  haveₛ⟨b,ob,lw,h⟩ := level
  exact ⟨floor.exact_l Z drop,floor.tail_l Z hw ob lw h model drop⟩

end YesMetaZFC.SetTheory.InnerModel
