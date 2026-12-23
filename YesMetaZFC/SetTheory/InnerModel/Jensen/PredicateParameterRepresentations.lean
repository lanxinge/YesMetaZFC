import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePairBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRelation

/-! # 本级定义的存在块形式
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R P i x z D p v w m B σ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 将给定纯公式连同默认值的合法性写成同一次数的一个存在块。
x 是待检验值，P 是有限实参集，p 是指定参数。 -/
theoremₛ rp_block_l {φ : Formula 1 3} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ ψ : Formula 1 6, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {c X B R θ m D σ} (hs : Spred_d I c X B R), M.TransitiveSet X → Rd_closed_d X →
      M.MemberSubset σ X → ∀ x P p, M.mem x X → M.mem P X → M.mem p X →
        (Rg_block_d hs D σ ψ (fun i => [x,P,p].get i) ↔ Rp_instance_d hs (.step θ m D σ) φ x P p) := by
  let arg : Fin 3 → Fin 5 := fun i => [2,3,0].get i
  haveₛ⟨ψ,s1,cl,read⟩ := rg_pair_block_l Z (l := 3) 4 1 arg pr hc
  refine ⟨ψ,s1,cl,?_⟩
  intro c X B R θ m D σ hs tr cx sx x P p xx Px px
  let v : Fin 3 → M.Domain := fun i => [x,P,p].get i
  refine (read hs tr cx sx v (by rowₛ)).trans ?_
  have eq w z : (fun i => (Fin.cases z (Fin.cases w v) : Fin 5 → M.Domain) (arg i)) =
      (fun i : Fin 3 => [x,P,z].get i) := by rowₛ
  constructor
  · rintro ⟨w,input,z,zx,pair,run⟩
    exact ⟨z,zx,⟨w,input,pair⟩,(eq w z) ▸ run⟩
  rintro ⟨z,zx,⟨w,input,pair⟩,run⟩
  exact ⟨w,input,z,zx,pair,(eq w z).symm ▸ run⟩

end YesMetaZFC.SetTheory.InnerModel
