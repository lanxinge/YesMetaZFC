import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompatibleCardinal

/-! # 两个保留基数给出活动行的生成支撑下界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R S j d A h F α χ L N ρ τ K : M.Domain}

variable {K₁ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (source : Ep_source_d I ω d K N S) (target : Ep_source_d I ω d K₁ X R)
include source target

/-- 若行的所属模型把 ρ < τ ≤ L 都看作基数，则 ρ 不超过生成支撑。
否则该行自己的限制表会把两个基数都认成 d 的后继。 -/
theoremₛ Eg_edge_d.two_cards_l (step : Eg_edge_d k ω X Y j d L F)
    (supp : Eg_support_d ω X j d L χ) (same : Ea_agree_d ω d N X)
    (fn : M.mem F N) (oa : M.IsOrdinal α) (ln : InnerModel.Ja_value_d A α N)
    (acc : Ra_acceptable_d k A α) (first : Ra_card_d ρ N) (second : Ra_card_d τ N)
    (rt : M.mem ρ τ) (tl : M.MemberSubset τ L) : M.MemberSubset ρ χ := by
  rcases KP.ordinal_trichotomy_l k first.2.1 supp.ordinal with eq | lt | cr
  · exact eq ▸ fun _ h => h
  · exact supp.ordinal.transitive _ lt
  have ct := second.2.1.transitive _ rt _ cr
  have self : Eg_compatible_d ω X χ χ F F :=
    ⟨χ,.inl rfl,fun _ h => h,fun _ h => h,fun _ _ _ _ _ _ => Iff.rfl⟩
  have small := self.first_cardinal_l Z source target step step supp supp same fn ct tl tl oa ln acc second
  exact (first.2.2 d (first.2.1.transitive _ cr _ supp.critical) (small _ rt)).elim

end YesMetaZFC.SetTheory.LargeCardinal
