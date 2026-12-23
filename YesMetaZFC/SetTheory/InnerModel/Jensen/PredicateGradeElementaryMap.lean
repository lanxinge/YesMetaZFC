import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRepresentations

/-! # 整表存在块的双向初等性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c R S j i x y b A V n D q p v w β m E B U : M.Domain}
variable {W ρ τ θ K l : M.Domain}

/-- 保持并反映各个有限元数的单表存在块。两侧所用的理论与查询界分开书写。 -/
def Rg_map_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (ht : Spred_d I b Y U S) (A ρ E τ j : M.Domain) : Prop :=
  ∀ {l : Nat} {φ : Formula 1 (l+3)}, Pr_sigma1_d φ → φ.FreeClosed →
    ∀ {v w : Fin l → M.Domain}, (∀ i, M.PairMember I (v i) (w i) j) →
      (Rg_block_d hs A ρ φ v ↔ Rg_block_d ht E τ φ w)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 同一块初等性同时控制公式选择和纯参数的求值。 -/
theoremₛ Rg_map_d.pure_l (hs : Spred_d I c X B R) (ht : Spred_d I b Y U S)
    (tr : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (low : M.MemberSubset ρ X) (sub : M.MemberSubset τ Y) (fn : M.IsSetFunctionFromTo I j X Y)
    (pres : Rg_map_d hs ht A ρ E τ j) :
    Rp_map_d hs ht (.step θ n A ρ) (.step β n E τ) j := by
  intro φ pr hc x y V W p q xy vw pq
  haveₛ⟨ψ,s1,cl,read⟩ := rp_block_l Z pr hc
  have src := read (θ := θ) (m := n) (D := A) hs tr cx low _ _ _
    (fn.input_mem_of_pairMember xy) (fn.input_mem_of_pairMember vw) (fn.input_mem_of_pairMember pq)
  have tgt := read (θ := β) (m := n) (D := E) ht ty cy sub _ _ _
    (fn.output_mem_of_pairMember xy) (fn.output_mem_of_pairMember vw) (fn.output_mem_of_pairMember pq)
  exact src.symm.trans ((pres s1 cl (v := fun i => [x,V,p].get i)
    (w := fun i => [y,W,q].get i) (by rowₛ)).trans tgt)

end YesMetaZFC.SetTheory.InnerModel
