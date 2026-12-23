import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerLos

/-! # 原次数上的 Łoś 定理与整表保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i b A h H D F v β m E B J L : M.Domain}
variable {Q U G A' σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act
variable (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β m E ν)
    (named : Eu_named_d k ω θ D σ act.quot.source.model)
include ht dst named

/-- 原次数上的 Łoś 定理。低名字只覆盖合法整表输入，
公式实参和见证仍是任意目标元素。 -/
theoremₛ Eu_action_d.degree_los_l {l : Nat} {φ : Formula 1 (l+3)}
    (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed) {ps v : Fin l → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J) :
    Rg_block_d act.quot.target E ν φ v ↔
      Eu_true_d ω d L F ps (Rg_block_d act.quot.source.model D σ φ) := by
  have lev := act.quot.source.ready.2.layer.theory
  haveₛ⟨img,keep⟩ := act.row_l Z ht lev dst (fun _ h => h)
  exact act.quot.block_los_l Z lev dst img keep s1 cl (.inr ⟨rfl,named⟩) vals

/-- 作用次数的整张理论可以逐点核验。这里不要求它的取值图
能由更低一级的表算出，因而还未断言每个变参数表都在商中。 -/
theoremₛ Eu_action_d.degree_tables_l (left : Rth_next_d k ω c X θ D σ A)
    (right : Rth_next_d k ω b Y β E ν A') :
    Eu_preserve_d ω d L F J A θ A' := by
  have lev := act.quot.source.ready.2.layer.theory
  haveₛ⟨img,keep⟩ := act.row_l Z ht lev dst (fun _ h => h)
  exact act.quot.preserve_next_l Z ht lev dst (.inr ⟨rfl,named⟩) img keep left right

end YesMetaZFC.SetTheory.LargeCardinal
