import YesMetaZFC.SetTheory.LargeCardinal.Extender.TowerPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateBound

/-! # 共同层自己的谓词给出低反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y f P δ A n t h B C θ K : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 若共同载体已是 Jδ[P] 且谓词没有越过它，直接用 P 作内模型参数。
所有 δ 上的有限列都是 C 的成员，所以 P 和反例本身共用同一个传递大小界。
不要求谓词是序数上的关系。 -/
theoremₛ Ek_tower_d.passive_l (tower : Ek_tower_d ω δ C)
    (lc : InnerModel.Ja_value_d P δ C) (pc : M.MemberSubset P C)
    (card : M.IsCardinal I θ) (dt : M.mem δ θ) (ly : InnerModel.Ja_value_d P θ Y) :
    Im_woodin_d Z ∨ ∃ A, M.mem A Y ∧ (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧
      ¬ Ek_check_d ω δ C A := by
  have hc : Ja_member_d P C := ⟨θ,Y,card.1,ly,ja_value_mem_l K dt lc ly⟩
  rcases tower.jensen_l Z hc with wd | ⟨A,build,words,bad⟩
  · exact .inl wd
  have hw := tower.omega
  have wt := card.1.transitive _ dt _ (tower.omega_lt_l k)
  have inf : M.IsInfiniteCardinal I ω θ := ⟨card,ZF.exists_inclusionInjection Z I (card.1.transitive _ wt)⟩
  haveₛ lt := ZF.infiniteCardinal_isLimitOrdinal via [Z,ZF.omega_cardinal_l I Z hw]
  have wc := ((tower.height _).mp (tower.omega_lt_l k)).1
  have sub : M.MemberSubset δ C := fun _ h => ((tower.height _).mp h).1
  have ac : M.MemberSubset A C := by
    intro t ta
    haveₛ⟨n,nw,ft⟩ := words _ ta
    exact rd_finite_seq_mem_l Z hw (tower.closed_l k) wc nw (fn0_function_l k (ft.mono_target_l sub))
  haveₛ⟨f,bij⟩ := (tower.enumeration_l CM).symm Z I
  have small {B} (bc : M.MemberSubset B C) : Hmem_d I θ B :=
    ZF.hmem_of_subset_l I Z lt tower.transitive bc dt ⟨f,bij.1⟩
  exact .inr ⟨A,(ja_predicate_bound_l CM hw wt card (small pc) ly).mpr ⟨small ac,build⟩,words,bad⟩

end YesMetaZFC.SetTheory.LargeCardinal
