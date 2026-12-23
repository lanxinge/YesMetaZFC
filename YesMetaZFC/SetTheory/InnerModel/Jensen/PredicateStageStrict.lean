import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageVerdict

/-! # 首次成功的严格比较是本级正问题
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x y A n h D p v α η B ξ σ θ K l : M.Domain}

/-- 一个问题已经成功，另一个尚未成功。等价于严格比较第一次成功的阶段，
永不成功视为晚于一切成功阶段。 -/
def Rst_before_d (l : M.Models KP) (ω X D σ : M.Domain)
    (Φ Ψ : M.Domain → M.Domain → Prop) (x y : M.Domain) : Prop :=
  ∃ η, M.mem η σ ∧ Rst_seen_d l ω X D σ Φ Ψ η x ∧ ¬ Rst_seen_d l ω X D σ Φ Ψ η y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    (prior : Rk_prev_d k ω c X θ D g)
    (px : M.mem p X)
    (name : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rz_form_d hs ω p (l := 2) (fun v => Ψ (v 0) (v 1)))
include Z hw oa lx hs cl ht layer prior px name matrix

/-- 两项判决使用同一阶段界，各自量化一份准确的表。合并两次查询不升阶。 -/
theoremₛ Rk_prev_d.before_l :
    Rz_gate_d hs ω p D σ (n := 2) (fun v => Rst_before_d k ω X D σ Φ Ψ (v 0) (v 1)) := by
  have rules := layer.fixed_rules_l Z hw oa lx hs cl ht p
  have yes := rules.rename (prior.verdict_l Z hw oa lx hs cl ht layer px name matrix true)
    (fun i => ([0,1] : List (Fin 3)).get i)
  have no := rules.rename (prior.verdict_l Z hw oa lx hs cl ht layer px name matrix false)
    (fun i => ([0,2] : List (Fin 3)).get i)
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  refine rules.congr (rules.ex (rules.conj yes no)) fun v _ => ⟨?_,?_⟩
  · rintro ⟨η,_,⟨es,h⟩,_,bad⟩
    exact ⟨η,es,h,bad⟩
  rintro ⟨η,es,h,bad⟩
  exact ⟨η,sub _ ((height _).mp es).1,⟨es,h⟩,es,bad⟩

omit hw oa lx hs cl ht layer prior px name matrix in
/-- 一个更早的成功必须在对方成功的每个阶段都已经出现。 -/
theoremₛ Rst_before_d.down_l (os : M.IsOrdinal σ) (lt : Rst_before_d k ω X D σ Φ Ψ x y)
    (es : M.mem η σ) (seen : Rst_seen_d k ω X D σ Φ Ψ η y) :
    ∃ ξ, M.mem ξ η ∧ Rst_seen_d k ω X D σ Φ Ψ ξ x := by
  haveₛ⟨ξ,xs,ok,no⟩ := lt
  rcases KP.ordinal_trichotomy_l k (os.mem xs) (os.mem es) with eq | le | ge
  · exact (no (eq.symm ▸ seen)).elim
  · exact ⟨ξ,le,ok⟩
  exact (no (seen.mono_l ((os.mem xs).transitive _ ge))).elim

end YesMetaZFC.SetTheory.InnerModel
