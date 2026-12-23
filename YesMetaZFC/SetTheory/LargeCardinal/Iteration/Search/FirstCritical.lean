import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Pullback

/-! # 从首个新元素直接反射到根序列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y γ f P x y b δ A V D β η χ μ W N K C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include CM

/-- 首个新谓词迫使根中出现一条无法读取的记录或一条带反例的真实行。
末层只用给定的变化点，不要求在那里重建索引超幂。 -/
theoremₛ Itv_first_d.root_l (tower : Ek_tower_d ω δ C)
    (lc : InnerModel.Ja_value_d P δ C) (pass : ∀ x, M.mem x N → M.mem x Y → Ek_check_d ω δ C x)
    (tr : M.TransitiveSet N) (og : M.IsOrdinal γ)
    (first : Itv_first_d P γ Y δ C D N b η V W x)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (co : Ra_cofinal_d Y f) (fin : Ra_fin_map_d k X A Y P f) (ty : M.TransitiveSet Y)
    (none : ¬ Im_woodin_d Z) : Eg_obstruction_d k ω A β := by
  haveₛ⟨μ,lm,ly,_⟩ := fin.limit_level_l Z co lim lx ty
  have oe := og.mem first.below
  have em := ra_level_lt_l K lm.1 oe ly first.level first.visible
  have fresh : Ra_change_d P η V :=
    ⟨first.level,W,x,first.step,first.fresh.2.1,first.fresh.1,first.fresh.2.2⟩
  have nv : Nonempty {y // M.mem y V} :=
    ⟨⟨ω,first.old _ ((tower.height _).mp (tower.omega_lt_l k)).1⟩⟩
  rcases eg_change_model_l Z tower.omega lim.1 acc fin co lx lm ly em fresh nv with
    bad | ⟨⟨χ,ce,small⟩,model⟩
  · exact .inl bad
  haveₛ⟨_,total⟩ := first.total_l Z tr tower lc pass oe ce small
  exact eg_change_counter_l CM fin co lim.1 lx acc lm ly em fresh nv
    (ZFCMinus.models_kp_l model) total none

end YesMetaZFC.SetTheory.LargeCardinal
