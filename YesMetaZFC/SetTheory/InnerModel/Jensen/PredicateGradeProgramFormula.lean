import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeComposedProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePairBlock

/-! # 作用次数图的统一求值公式
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R i z D v w B σ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一张固定的公式同时核验图的条目和低表三元组。
程序、槽号、赋值都保留为自由实参。 -/
theoremₛ rg_program_formula_l :
    ∃ φ : Formula 1 8, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {c X B R D σ} (hs : Spred_d I c X B R), M.TransitiveSet X → Rd_closed_d X →
      M.MemberSubset σ X → ∀ v : Fin 5 → M.Domain, (∀ i, M.mem (v i) X) →
        (Rg_block_d hs D σ φ v ↔ Rg_program_d hs D σ (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  let arg : Fin 5 → Fin 7 := fun i => [0,1,4,5,6].get i
  haveₛ⟨φ,pr,hc,read⟩ := rg_pair_block_l Z (l := 5) 2 3 arg pr_swt_sigma1_l pr_swt_closed_l
  refine ⟨φ,pr,hc,?_⟩
  intro c X B R D σ hs tr cl sx v inside
  rw [read hs tr cl sx v inside]
  have eq w z : (fun i => (Fin.cases z (Fin.cases w v) : Fin 7 → M.Domain) (arg i)) =
      (fun i : Fin 5 => [z,w,v 2,v 3,v 4].get i) := by rowₛ
  constructor
  · rintro ⟨w,input,z,zx,pair,run⟩
    exact ⟨z,zx,pair,w,input,(congrArg (Rs_sat_d hs pr_swt_m) (eq w z)).mp run⟩
  rintro ⟨z,zx,pair,w,input,run⟩
  exact ⟨w,input,z,zx,pair,(congrArg (Rs_sat_d hs pr_swt_m) (eq w z)).mpr run⟩

end YesMetaZFC.SetTheory.InnerModel
