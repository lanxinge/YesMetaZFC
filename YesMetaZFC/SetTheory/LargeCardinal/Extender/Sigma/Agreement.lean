import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Quotient
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTruth

/-! # 正次数商与逐点真值的比较
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y b r h H F v B J L : M.Domain}
variable {Q U G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
local_alias "M₁" => smdl_structure_l I (R := R) u1.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) u1.target.1.2.1
variable {l : Nat} {ps : Fin l → M.Domain} {η : Env M₂ l} {φ : Formula 1 l}

/-- 对同一正条件下的每个赋值，比较商和源上同一公式的真值。 -/
def Eu_agree_d (ps : Fin l → M.Domain) (η : Env M₂ l) (φ : Formula 1 l) : Prop :=
  Ew_big_d ω d L F fun e => ∀ ρ : Env M₁ l, Ew_env_d d L ps e (pr_env_l I (hs := u1.source.model) ρ) →
    (Formula.satisfies η φ ↔ Formula.satisfies ρ φ)

variable (val : ∀ i, Rd_entry_d (ps i) (η.bound i).val J)
include Z u1 val

/-- 同一次完整取值在源中给出一列实参。 -/
theoremₛ Eu_quot_d.environment_l (fe : Fn0_d L d e) :
    ∃ ρ : Env M₁ l, Ew_env_d d L ps e (pr_env_l I (hs := u1.source.model) ρ) := by
  have node i := (u1.raw.node _).mp (u1.collapse.function.bound_l (val i)).1
  haveₛ⟨v,all⟩ := ew_tuple_l fun i => (node i).value_l k fe
  haveₛ⟨x,xx⟩ := u1.source.model.1.2.1
  exact ⟨⟨fun i => ⟨v i,(all i).1⟩,fun _ => ⟨x,xx⟩⟩,fun i => (all i).2.1⟩

theoremₛ Eu_agree_d.truth_l (agree : Eu_agree_d Z u1 ps η φ) (cl : φ.FreeClosed) :
    Formula.satisfies η φ ↔ Eu_true_d ω d L F ps (Rs_sat_d u1.source.model φ) := by
  constructor
  · intro yes
    refine Ew_big_d.mono_l agree fun e fe h v ans => ?_
    haveₛ⟨ρ,env⟩ := u1.environment_l Z val fe
    have node i := (u1.raw.node _).mp (u1.collapse.function.bound_l (val i)).1
    exact ⟨ρ,fun i => (node i).unique_l k fe (env i) (ans i),(h ρ env).mp yes⟩
  intro hit
  haveₛ⟨e,fe,both,ok⟩ := Ew_big_d.compatible_l Z u1.measures u1.source.omega agree hit
  haveₛ⟨ρ,env⟩ := u1.environment_l Z val fe
  exact (both _ env).mpr ((rs_sat_iff_l u1.source.model cl ρ).mp (ok _ env))

/-- 只要实际取值图双向读取给定关系，就可扩大到一个正条件上的逐点等价。 -/
theoremₛ Eu_quot_d.atomic_l (pr : Pr_delta_d φ) (cl : φ.FreeClosed)
    (i j : Fin l) (rel : M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M₁ l, Formula.satisfies ρ φ ↔ rel (ρ.bound i).val (ρ.bound j).val)
    (test : Formula.satisfies η φ ↔ Ew_big_d ω d L F (fun e =>
      ∀ x y, Ew_value_d d L (ps i) e x → Ew_value_d d L (ps j) e y → rel x y)) :
    Eu_agree_d Z u1 ps η φ := by
  by_cases yes : Formula.satisfies η φ
  · exact (test.mp yes).mono_l fun e _ h ρ env =>
      ⟨fun _ => (read ρ).mpr (h _ _ (env i) (env j)),fun _ => yes⟩
  have node r := (u1.raw.node _).mp (u1.collapse.function.bound_l (val r)).1
  rcases u1.source.decide_l Z u1.measures node (u1.source.first_l Z (rs_sat_def_l _ (.bounded pr) cl)) with good | bad
  · apply (yes (test.mpr ?_)).elim
    refine Ew_big_d.mono_l good fun e fe h x y ix jy => ?_
    haveₛ⟨ρ,env⟩ := u1.environment_l Z val fe
    have xi : (ρ.bound i).val = x := (node i).unique_l k fe (env i) ix
    have yj : (ρ.bound j).val = y := (node j).unique_l k fe (env j) jy
    exact xi ▸ yj ▸ (read _).mp ((rs_sat_iff_l u1.source.model cl ρ).mp (h _ env))
  exact Ew_big_d.mono_l bad fun _ _ h ρ env =>
    iff_of_false yes fun sat => h _ env ⟨ρ,fun _ => rfl,sat⟩

end YesMetaZFC.SetTheory.LargeCardinal
