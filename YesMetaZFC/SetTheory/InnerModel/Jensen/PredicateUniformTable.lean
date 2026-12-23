import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformEvaluation

/-! # 候选名字的四张判定表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j f i x a b A V n z t D q p v α E : M.Domain}
variable {B T N σ κ θ K O l : M.Domain}

variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}

/-- 四张截面依次记录矩阵成功、多值、候选成员和实际真值。
它们的域 V、参数 p 和编号 f 完全相同。 -/
def Rk_data_d (l : M.Models KP) (ω c X σ : M.Domain) (g : Ru_kind M)
    (Φ Ψ : M.Domain → M.Domain → Prop) (O N E T V p f κ : M.Domain) : Prop :=
  Rk_slice_d σ (Rk_good_d X Φ Ψ) O V p f κ ∧
  Rk_slice_d σ (Rk_many_d X Φ) N V p f κ ∧
  Rk_slice_d σ (Rk_bit_d X Φ (fun _ _ t z => M.mem z t)) E V p f κ ∧
  Rk_slice_d σ (Rk_bit_d X Φ (fun i q _ z => Rk_line_d l ω c X g i q z)) T V p f κ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (prior : Rk_prev_d k ω c X θ D g)
include prior
variable (name : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include name
include matrix

variable (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
include ht layer

theoremₛ Rk_prev_d.data_l :
    Rg_def_d hs D σ (n := 8) (fun v => Rk_data_d k ω c X σ g Φ Ψ
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  haveₛ⟨a,b,e,t⟩ := (prior.ready.pure_rules_l Z hw oa lx hs cl).tests_l Z
    (ja_value_trans_l K lx) name (prior.ready.first_l Z hw oa lx hs matrix) (prior.line_l Z hw oa lx hs cl)
  have rules := layer.rules_l Z hw oa lx ht hs cl
  let arg (j : Fin 8) : Fin 5 → Fin 8 := fun i => [j,4,5,6,7].get i
  have slice {Δ : M.Domain → M.Domain → Prop}
      (test : Ru_def_d hs g (n := 2) (fun v => Δ (v 0) (v 1))) (j : Fin 8) :=
    (prior.slice_l Z hw oa lx hs cl ot layer.theory test).reindex_l (arg j)
  exact rules.conj (slice a 0) (rules.conj (slice b 1) (rules.conj (slice e 2) (slice t 3)))

theoremₛ Rk_prev_d.data_exists_l (px : M.mem p X) (fx : M.mem f X)
    (ks : M.mem κ σ) (inj : Co_inj0_d V κ f) :
    ∃ O N E T, M.mem O X ∧ M.mem N X ∧ M.mem E X ∧ M.mem T X ∧
      Rk_data_d k ω c X σ g Φ Ψ O N E T V p f κ := by
  have ot := (ht.nonempty_limit_l Z oa lx px).1
  have kx := ((ht _).mp (layer.theory.unfold_l.2.1.sub_l ot _ ks)).1
  haveₛ⟨a,b,e,t⟩ := (prior.ready.pure_rules_l Z hw oa lx hs cl).tests_l Z
    (ja_value_trans_l K lx) name (prior.ready.first_l Z hw oa lx hs matrix) (prior.line_l Z hw oa lx hs cl)
  have slice {Δ : M.Domain → M.Domain → Prop}
      (test : Ru_def_d hs g (n := 2) (fun v => Δ (v 0) (v 1))) :=
    prior.slice_exists_l Z hw oa lx hs cl ot layer.theory test px fx kx ks inj
  haveₛ⟨O,ox,ho⟩ := slice a
  haveₛ⟨N,nx,hn⟩ := slice b
  haveₛ⟨E,ex,he⟩ := slice e
  haveₛ⟨T,tx,ht'⟩ := slice t
  exact ⟨O,N,E,T,ox,nx,ex,tx,ho,hn,he,ht'⟩

end YesMetaZFC.SetTheory.InnerModel
