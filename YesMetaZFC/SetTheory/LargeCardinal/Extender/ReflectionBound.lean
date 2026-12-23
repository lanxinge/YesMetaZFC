import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionClass
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences

/-! # 在不可数基数层读出反射反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y R S d x a δ A n t C θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 当谓词是有界序数关系时，取反例所需的高度有明确的基数上界。
只要求谓词并类含有载体。θ 在背景中为基数，允许 θ 奇异。 -/
theoremₛ Ek_tower_d.bounded_failure_l (tower : Ek_tower_d ω δ C) (hc : Ja_member_d R C)
    (dt : M.mem δ θ) (card : M.IsCardinal I θ) (at' : M.mem a θ)
    (rel : M.IsSetRelationOn I R a) (ly : InnerModel.Ja_value_d R θ Y) :
    Im_woodin_d Z ∨ ∃ A, M.mem A Y ∧ (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧
      ¬ Ek_check_d ω δ C A := by
  rcases tower.jensen_l Z hc with wd | ⟨A,build,words,bad⟩
  · exact .inl wd
  have hw := tower.omega
  have wt := card.1.transitive _ dt _ (tower.omega_lt_l k)
  have ht := ja_uncountable_height_l Z hw wt card ly
  have wy := ((ht ω).mp wt).1
  have lt := ht.nonempty_limit_l Z card.1 ly wy
  haveₛ⟨S,sy,space⟩ := ja_fseq_space_l Z hw lt ly wy ((ht δ).mp dt).1
  have sub : M.MemberSubset A S := by
    intro t ta
    haveₛ⟨n,nw,ft⟩ := words _ ta
    exact (space _).mpr ⟨n,nw,fn0_function_l k ft⟩
  exact .inr ⟨A,build.bounded_subset_l Z hw wt card ly at' rel sy sub,words,bad⟩

end YesMetaZFC.SetTheory.LargeCardinal
