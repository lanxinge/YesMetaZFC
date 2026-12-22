import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal

/-! # 旧幂集不变时的后继高度

旧高度 ν 以下已由 κ 编号。若在幂集尚未变化的较高层中有一个基数 χ < ν，
且该层全部较小层号能单射到 χ，则层号已等于 ν。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {ν χ : M.Domain}

include Z in
theoremₛ Ra_power_cut_d.end_l (hw : M.IsOmega ω) (ln : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (small : Ra_local_size_d κ ν U) (s : Ra_power_cut_d A ν U κ β X)
    (cn : M.mem χ ν) (cc : Ra_card_d χ X) (low : Ra_local_size_d χ β X) :
    M.MemberSubset χ κ ∧ ν = β := by
  have inc := ja_value_mono_l K s.above lu s.level
  have ck : M.MemberSubset χ κ := by
    rcases ln.1.compare_eq_l Z.1 cn kn with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact (ln.1.mem kn).transitive χ lt
    · obtain_dep ⟨f,fu,num⟩ := small χ cn
      exact (cc.2.2 κ gt ⟨f,inc f fu,num⟩).elim
  refine ⟨ck,?_⟩
  rcases KP.ordinal_trichotomy_l k ln.1 s.ordinal with eq | nb | bn
  · exact eq
  · obtain_dep ⟨f,fx,num⟩ := low ν nb
    have inj : M.IsSetInjectionFromTo I f ν κ :=
      ⟨fn0_function_l k (num.1.mono_target_l ck),((co_inj0_iff_l k).mp num).2⟩
    obtain_dep ⟨g,gx,fn,onto,_⟩ := ja_retract_l Z s.ordinal s.level (inc _ ((ht κ).mp kn).1)
      (ja_value_ordinals_l K s.ordinal s.level ν nb) ⟨κ,kn⟩ fx inj
    exact (s.no_collapse_l Z hw ln.1 lu ln ht kn gx fn onto).elim
  · exact (KP.mem_irrefl_d k β (s.above _ bn)).elim

end YesMetaZFC.SetTheory.InnerModel
