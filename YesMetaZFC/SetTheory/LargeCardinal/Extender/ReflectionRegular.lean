import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShortCofinality
import YesMetaZFC.SetTheory.Card.Properties.Basic

/-! # 反射失败或共同载体的高度正则
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω d f x δ A n t H C ξ θ : M.Domain}

variable (k₀ : M.Models KP) in
/-- 明确给出一族有限列作为失败参数。 -/
set_predicate Ek_failure_d / ek_failure_m (ω δ C) in M using k₀,k₀.1 :=
  ⟪∃ A, (∀ t ∈ A, Eg_tuple_d(ω,δ,t)) ∧ ¬ Ek_check_d(ω,δ,C,A)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tower : Ek_tower_d ω δ C)
include Z tower

theoremₛ Ek_tower_d.regular_l :
    M.IsRegularCardinal I δ ∨ Ek_failure_d ω δ C := by
  haveₛ⟨ξ,cf⟩ := ZF.cofinality_exists_l I Z tower.limit
  rcases cf.2.2 δ (tower.limit.hasCofinalOrdinalSequence_self Z I) with eq | lt
  · exact .inl (eq ▸ cf)
  haveₛ⟨f,seq⟩ := cf.2.1
  haveₛ⟨n,A,nw,ar,bad⟩ := tower.counter_l Z lt seq
  exact .inr ⟨A,fun t ta => ⟨n,nw,ar _ ta⟩,bad⟩

theoremₛ Ek_tower_d.short_l (cf : M.IsCofinality I ω δ) :
    Ek_failure_d ω δ C := by
  have wd := tower.omega_lt_l k
  haveₛ⟨f,seq⟩ := cf.2.1
  haveₛ⟨n,A,nw,ar,bad⟩ := tower.counter_l Z wd seq
  exact ⟨A,fun t ta => ⟨n,nw,ar _ ta⟩,bad⟩

end YesMetaZFC.SetTheory.LargeCardinal
