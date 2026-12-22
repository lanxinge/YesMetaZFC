import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramCopy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCountable
import YesMetaZFC.Model.SetTheory.Embedding.HereditaryChart

/-! # 两根、交换段和额外见证的可数编码

e 编码两份带谓词结构、公共点集 T、标记点 δ 和额外参数 p。
这份编码属于可数传递集 N₀。两张上图及其语义证书只要求在较大的见证界内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable {δ e q₀ B₁ C₁ h₁ T₀ X₁ Y₁ Z₂ S' D₁ S₀ V₀ N₀ : M.Domain}

set_predicate Rdg_code_d / rdg_code_m (N₀ e X A U Q T δ p) in M :=
  ⟪∃ u ∈ N₀, ∃ v ∈ N₀, ∃ w ∈ N₀, rd_triple0_sat_l(e,u,v,w) ∧
    kpair0_sat_l(u,X,A) ∧ kpair0_sat_l(v,U,Q) ∧ rd_triple0_sat_l(w,T,δ,p)⟫

theoremₛ rdg_code_delta_l {l} (N₀ e X A U Q T δ p : Term l) :
    (rdg_code_m N₀ e X A U Q T δ p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..))))))

theoremₛ rdg_code_exists_l (k : M.Models KP) (cl : Rd_closed_d N₀)
    (xn : M.mem X N₀) (an : M.mem A N₀) (un : M.mem U N₀) (qn : M.mem Q N₀)
    (tn : M.mem T N₀) (dn : M.mem δ N₀) (pn : M.mem p N₀) :
    ∃ e, M.mem e N₀ ∧ Rdg_code_d N₀ e X A U Q T δ p := by
  obtain_dep ⟨u,ux,xa⟩ := cl.pair_l k xn an
  obtain_dep ⟨v,vx,uq⟩ := cl.pair_l k un qn
  obtain_dep ⟨d,dx,dp⟩ := cl.pair_l k dn pn
  obtain_dep ⟨w,wx,tw⟩ := cl.pair_l k tn dx
  obtain_dep ⟨s,sx,vw⟩ := cl.pair_l k vx wx
  obtain_dep ⟨e,ex,us⟩ := cl.pair_l k ux sx
  exact ⟨e,ex,u,ux,v,vx,w,wx,⟨s,vw,us⟩,xa,uq,d,dp,tw⟩

variable (l : M.Models KP) in
set_predicate Rdg_witness_d / rdg_witness_m (ω Y P d D B R S V e H) in M using l,l.1 :=
  ⟪∃ N₀ ∈ H, ∃ i ∈ H, Formula.satisfies_isTransitive_iff(N₀) ∧ Co_inj0_d(N₀,ω,i) ∧ e ∈ N₀ ∧
    ∃ X ∈ N₀, ∃ A ∈ N₀, ∃ U ∈ N₀, ∃ Q ∈ N₀, ∃ T ∈ N₀, ∃ δ ∈ N₀, ∃ p ∈ N₀,
      Rdg_code_d(N₀,e,X,A,U,Q,T,δ,p) ∧ Formula.satisfies_isTransitive_iff(X) ∧ δ ∈ T ∧
      ∃ α ∈ H, ∃ F ∈ H, Ra_history_d(Q,α,U,F) ∧
      ∃ L ∈ H, ∃ j ∈ L, ∃ s ∈ L, ∃ E ∈ H, Sft_map_d(ω,X,A,Y,P,j,L) ∧ rd_entry0_sat_l(δ,d,j) ∧
        Rdg_copy_d(ω,U,Q,E,D,B,R,S,T,V,j,s)⟫

theoremₛ rdg_witness_delta_l {l} (ω Y P d D B R S V e H : Term l) :
    (rdg_witness_m ω Y P d D B R S V e H).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.conj (Formula.isTransitive_delta0 _)
    (.conj (co_inj0_delta_l ..) (.conj (.mem ..) ?_))))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.existsMem _ ?_))))))
  refine .conj (rdg_code_delta_l ..) (.conj (Formula.isTransitive_delta0 _) (.conj (.mem ..)
    (.existsMem _ (.existsMem _ (.conj (ra_history_delta_l ..) ?_)))))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (sft_map_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rdg_copy_delta_l ..))))))

end YesMetaZFC.SetTheory.InnerModel
