import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PureTruth

/-! # 正次数名字上的一级 Łoś 定理
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i b t h H F B J L Q s U G : M.Domain}
variable {K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
local_alias "M₁" => smdl_structure_l I (R := R) u1.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) u1.target.1.2.1
variable {l : Nat} {ps : Fin l → M.Domain} {η : Env M₂ l} {φ : Formula 1 l}
variable (val : ∀ i, Rd_entry_d (ps i) (η.bound i).val J)
include Z u1 val

theoremₛ Eu_quot_d.delta_l (pr : Pr_delta_d φ) (hc : φ.FreeClosed) :
    Eu_agree_d Z u1 ps η φ := by
  induction pr with
  | pure h => exact u1.pure_l Z val h (pr_base_closed_inv_l _ hc)
  | predicate s =>
    obtain ⟨i,rfl⟩ := rt_term_l s hc.1
    exact u1.predicate_l Z val i
  | member s t =>
    obtain ⟨i,rfl⟩ := rt_term_l s hc.1.1
    obtain ⟨j,rfl⟩ := rt_term_l t hc.1.2
    exact u1.member_l Z val i j
  | neg _ ih => exact Ew_big_d.mono_l (ih val hc) fun _ _ h ρ env => not_congr (h ρ env)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    have both := Ew_big_d.and_l Z u1.measures u1.source.omega (ih val hc.1) (jh val hc.2)
    refine both.mono_l fun _ _ h ρ env => ?_
    first
    | exact and_congr (h.1 ρ env) (h.2 ρ env)
    | exact or_congr (h.1 ρ env) (h.2 ρ env)
    | exact imp_congr (h.1 ρ env) (h.2 ρ env)
    | exact iff_congr (h.1 ρ env) (h.2 ρ env)
  | some s h ih | all s h ih =>
    have hs : s.weaken.freeSupport = [] := hc.1.1.2
    obtain ⟨i,rfl⟩ := rt_term_l s (by simpa only [Definitional.Term.freeSupport_weaken] using hs)
    first
    | exact u1.some_l Z val i h hc.2 fun _ _ qx => ih (Fin.cases qx val) hc.2
    | exact u1.all_l Z val i h hc.2 fun _ _ qx => ih (Fin.cases qx val) hc.2

theoremₛ Eu_quot_d.agree_l (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    Eu_agree_d Z u1 ps η φ := by
  induction pr with
  | bounded h => exact u1.delta_l Z val h hc
  | existsE h ih => exact u1.exists_l Z val h hc fun _ _ qx => ih (Fin.cases qx val) hc

/-- 一级 Łoś 定理。商中的带谓词 Σ₁ 真值恰由有限支撑上的正测试计算。 -/
theoremₛ Eu_quot_d.los_l (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    Formula.satisfies η φ ↔ Eu_true_d ω d L F ps (Rs_sat_d u1.source.model φ) :=
  Eu_agree_d.truth_l Z u1 val (u1.agree_l Z val pr hc) hc

end YesMetaZFC.SetTheory.LargeCardinal
