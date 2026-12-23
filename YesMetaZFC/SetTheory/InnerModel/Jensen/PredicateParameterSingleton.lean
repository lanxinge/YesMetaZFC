import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRelation

/-! # 单值性的存在式反例
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R d P i x z h p v η χ B N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- “另有一值”只需在原纯公式前加一个有界不等检查和一个存在量词。
默认值仍恰好用一次，所以不要求有同级选值函数。 -/
theoremₛ rp_other_l {φ : Formula 1 3} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ ψ : Formula 1 3, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {X c B R} (hs : Spred_d I c X B R) (g : Ru_kind M), M.TransitiveSet X →
      ∀ x P p, M.mem x X → M.mem P X →
        (Rp_instance_d hs g ψ x P p ↔ ∃ z, M.mem z X ∧ z ≠ x ∧ Rp_instance_d hs g φ z P p) := by
  let guard' : Formula 1 4 := set! (z x _ _) ⟪z ≠ x⟫
  have d : guard'.IsDelta0 := .neg (.atom ..)
  have c : guard'.FreeClosed := by closedₛ
  let arg : Fin 3 → Fin 4 := fun i => [0,2,3].get i
  haveₛ⟨χ,pc,cc,law⟩ := pr_s1_guard_l (.pure d) (pr_base_closed_l _ c)
    (pr.bind_l fun i => .bound (arg i)) ((Definitional.Formula.freeClosed_rename arg φ).mpr hc)
  refine ⟨.existsE χ,.existsE pc,cc,?_⟩
  intro X c B R hs g tr x P p xx Px
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have line v (vx : M.mem v X) :
      Rs_sat_d hs (.existsE χ) (fun i => [x,P,v].get i) ↔
        ∃ z, M.mem z X ∧ z ≠ x ∧ Rs_sat_d hs φ (fun i => [z,P,v].get i) := by
    let η : Env N 3 := envₛ[⟨x,xx⟩,⟨P,Px⟩,⟨v,vx⟩]
    have eq : (fun i : Fin 3 => [x,P,v].get i) = (fun i => (η.bound i).val) := by rowₛ
    rw [eq,rs_sat_iff_l hs (φ := .existsE χ) cc,Formula.satisfies_exists_iff]
    have check (z : N.Domain) : Formula.satisfies (η.push z) χ ↔
        z.val ≠ x ∧ Rs_sat_d hs φ (fun i => [z.val,P,v].get i) := by
      refine (law _).trans (and_congr ((pr_base_sat_l I k hs tr _ _ d).trans ?_) ?_)
      · exact (Formula.satisfies_neg_iff ..).trans (not_congr
          (Formula.satisfies_extensionalEq_iff_eq Z.1 _ (.bound 0) (.bound 1)))
      change Formula.satisfies _ (φ.rename arg) ↔ _
      rw [Formula.satisfies_rename]
      refine (rs_sat_iff_l hs hc _).symm.trans (iff_of_eq ?_)
      apply congrArg (Rs_sat_d hs φ)
      rowₛ
    exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,(check z).mp h⟩,
      fun ⟨z,zx,h⟩ => ⟨⟨z,zx⟩,(check _).mpr h⟩⟩
  constructor
  · rintro ⟨v,vx,def',yes⟩
    haveₛ⟨z,zx,ne,h⟩ := (line v vx).mp yes
    exact ⟨z,zx,ne,v,vx,def',h⟩
  rintro ⟨z,zx,ne,v,vx,def',h⟩
  exact ⟨v,vx,def',(line v vx).mpr ⟨z,zx,ne,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
