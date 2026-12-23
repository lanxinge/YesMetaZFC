import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstNewPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompleteReflection

/-! # 首个新谓词元素之前的内部后继层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y R d γ P x b δ A V H D α η B T W G N P₀ κ θ : M.Domain}
variable {K O C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若首层已把 η 以下的序数都压到 κ，它不可能恰是共同载体。
在 κ 以上取塔的一个内部基数即可。 -/
theoremₛ Itv_first_d.total_l (tr : M.TransitiveSet N)
    (tower : Ek_tower_d ω δ C) (lc : InnerModel.Ja_value_d P δ C)
    (pass : ∀ x, M.mem x N → M.mem x Y → Ek_check_d ω δ C x)
    (first : Itv_first_d P γ Y δ C D N b η V W x)
    (oe : M.IsOrdinal η) (ke : M.mem κ η) (small : Ra_local_size_d κ η V) :
    M.mem δ η ∧ Ek_total_d ω δ C V := by
  have de : M.mem δ η := by
    rcases KP.ordinal_trichotomy_l k tower.limit.1 oe with eq | lt | gt
    · have same := ja_value_unique_l K (show InnerModel.Ja_value_d P η C from eq ▸ lc) first.level
      subst η V
      haveₛ⟨d,θ,H,level,kd,td⟩ := tower.above_l k ke
      exact (level.index.2.2 _ kd (small _ (tower.limit.1.transitive _ td _ level.lt))).elim
    · exact lt
    exact (KP.mem_irrefl_d k η (first.after _ gt)).elim
  refine ⟨de,tower,ja_value_ordinals_l K oe first.level _ de,
    ja_value_mem_l K de lc first.level,?_⟩
  exact fun A av _ => pass A (tr _ first.inside _ av)
    (first.sub _ ((ja_step_spec_l K first.step).2.1 _ av))

end YesMetaZFC.SetTheory.LargeCardinal
