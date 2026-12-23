import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedAsk

/-! # 四张表的固定参数定义
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j i a b A n t D p v α E B T σ κ θ : M.Domain}
variable {K l : M.Domain}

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

/-- 四表查询共用同一个编号，因而只需要一条 ω ⊆ κ 的条件。 -/
theoremₛ Rk_prev_d.fixed_data_l :
    Rz_gate_d hs ω p D σ (n := 8) (fun v => M.MemberSubset ω (v 7) ∧
      Rk_data_d k ω c X σ g Φ Ψ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  haveₛ⟨a,b,e,t⟩ := (prior.ready.fixed_pure_l Z hw oa lx hs cl p).tests_l Z
    (ja_value_trans_l K lx) name (prior.ready.fixed_first_l Z hw oa lx hs matrix)
    (prior.fixed_line_l Z hw oa lx hs cl p)
  have rules := layer.fixed_rules_l Z hw oa lx hs cl ht p
  let arg (j : Fin 8) : Fin 5 → Fin 8 := fun i => [j,4,5,6,7].get i
  have slice {Δ : M.Domain → M.Domain → Prop}
      (test : Rz_def_d hs ω p g (n := 2) (fun v => Δ (v 0) (v 1))) (j : Fin 8) :=
    rules.rename (prior.fixed_slice_l Z hw oa lx hs cl px wx layer.theory test) (arg j)
  have all := rules.conj (slice a 0) (rules.conj (slice b 1) (rules.conj (slice e 2) (slice t 3)))
  refine rules.congr all fun _ _ => ⟨?_,?_⟩
  · rintro ⟨⟨wk,A⟩,⟨_,B⟩,⟨_,E⟩,_,T⟩
    exact ⟨wk,A,B,E,T⟩
  rintro ⟨wk,A,B,E,T⟩
  exact ⟨⟨wk,A⟩,⟨wk,B⟩,⟨wk,E⟩,wk,T⟩

end YesMetaZFC.SetTheory.InnerModel
