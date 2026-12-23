import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullDerivation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 统一的有限支持判定公式
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f P i n h η B N K ω' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在任意传递、对基本运算封闭的非空层中，用同一一级存在式读出内部有限性。
见证是有限集到某个自然数的单射，整张有限图仍在该层。 -/
theoremₛ rk_finite_formula_l (hw : M.IsOmega ω) :
    ∃ φ : Formula 1 1, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {c X B R} (hs : Spred_d I c X B R), M.TransitiveSet X → Rd_closed_d X →
      ∀ P, M.mem P X → (Rs_sat_d hs φ (fun _ => P) ↔ Finite_d I ω P) := by
  let test : Formula 1 3 := set! (f n P) ⟪⌜KP.n0_m⌝ₚ(n) ∧ ⌜co_inj0_m⌝ₚ(P,n,f)⟫
  have d : test.IsDelta0 := .conj (KP.n0_delta_l _) (co_inj0_delta_l ..)
  have cl : test.FreeClosed := by closedₛ
  have hp := pr_base_closed_l _ cl
  refine ⟨.existsE (.existsE (pr_base_m test)),.existsE (.existsE (.bounded (.pure d))),hp,?_⟩
  intro c X B R hs tr cx P px
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 1 := envₛ[⟨P,px⟩]
  haveₛ⟨ω',hw',nat⟩ := KPi.exists_omega_l K
  obtain rfl := hw'.eq_l Z.1 hw
  have read (n f : N.Domain) :
      Formula.satisfies ((η.push n).push f) (pr_base_m test) ↔
        M.mem n.val ω' ∧ M.IsSetInjectionFromTo I f.val P n.val := by
    rw [pr_base_sat_l I k hs tr _ _ d]
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr ((KP.n0_sat_l Z.1 ..).trans (nat _).symm)
        ((co_inj0_sat_l Z.1 ..).trans (co_inj0_iff_l k)))
  have eq : (fun _ : Fin 1 => P) = (fun i => (η.bound i).val) := by rowₛ
  rw [eq,rs_sat_iff_l hs (φ := .existsE (.existsE (pr_base_m test))) hp]
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨n,f,h⟩
    haveₛ⟨nw,inj⟩ := (read n f).mp h
    exact ⟨n.val,nw,f.val,inj⟩
  intro fin
  haveₛ⟨n,nw,f,inj⟩ := fin
  have nx := cx.naturals_l Z hw' px n nw
  have fx := rd_finite_graph_l Z hw' cx ⟨P,px⟩ (tr _ px) (tr _ nx) ⟨n,nw,f,inj⟩ inj.1
  exact ⟨⟨n,nx⟩,⟨f,fx⟩,(read _ _).mpr ⟨nw,inj⟩⟩

end YesMetaZFC.SetTheory.InnerModel
