import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.KP.OrdinalCore
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import YesMetaZFC.Tactic.Witness.Standard

/-! # 在部分解族中删去无法满足要求的点

P 是候选部分解的集合，D 中每个集合都必须命中。
一轮保留能在旧族内延伸并分别命中各项的点。
记录此前各轮的实际集合，使删点理由在传递模型间绝对。
-/

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}

set_predicate Dpc_next_d / dpc_next_m (D V p) in M :=
  ⟪∀ d ∈ D, ∃ q ∈ V, p ⊆ q ∧ ∃ x ∈ q, x ∈ d⟫

theoremₛ dpc_next_delta_l {n} (D V p : Term n) : (dpc_next_m D V p).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (.atom ..) (.existsMem _ (.mem ..))))

set_predicate Dpc_before_d / dpc_before_m (D F B i p) in M :=
  ⟪∀ j ∈ i, ∀ V ∈ B, rd_entry0_sat_l(j,V,F) → Dpc_next_d(D,V,p)⟫

theoremₛ dpc_before_delta_l {n} (D F B i p : Term n) : (dpc_before_m D F B i p).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (dpc_next_delta_l ..)))

variable (l : M.Models KP) in
set_predicate Dpc_kernel_d / dpc_kernel_m (P D U α B F) in M using l,l.1 :=
  ⟪KP.ord0_sat_l(α) ∧ Fn0_d(α,B,F) ∧ U ⊆ P ∧
    (∀ p ∈ U, Dpc_next_d(D,U,p)) ∧
    (∀ i ∈ α, ∀ V ∈ B, rd_entry0_sat_l(i,V,F) →
      ∀ p ∈ P, Dpc_before_d(D,F,B,i,p) → p ∈ V) ∧
    ∀ p ∈ P, Dpc_before_d(D,F,B,α,p) → p ∈ U⟫

theoremₛ dpc_kernel_delta_l {n} (P D U α B F : Term n) :
    (dpc_kernel_m P D U α B F).IsDelta0 :=
  .conj (KP.ord0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (.atom ..)
    (.conj (.forallMem _ (dpc_next_delta_l ..)) (.conj
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
        (.forallMem _ (.imp (dpc_before_delta_l ..) (.mem ..))))))
      (.forallMem _ (.imp (dpc_before_delta_l ..) (.mem ..)))))))

/-- 任意能持续回答所有要求的子族都在核内。对首次删除轮次取极小元。 -/
theoremₛ Dpc_kernel_d.greatest_l (k : M.Models KP) (h : Dpc_kernel_d P D U α B F)
    (sub : M.MemberSubset G P) (more : ∀ p, M.mem p G → Dpc_next_d D G p) : M.MemberSubset G U := by
  obtainₛ E,read := ⟪i ∈ α | ∃ V ∈ B, rd_entry0_sat_l(i,V,F) ∧ ∃ p ∈ G, p ∉ V⟫ via₀ k
  have prior {i} (low : M.MemberSubset i α) (ok : ∀ j, M.mem j i → ¬ M.mem j E)
      {p} (pg : M.mem p G) : Dpc_before_d D F B i p := by
    intro j ji V vb jv d dd
    obtain_dep ⟨q,qg,pq,hit⟩ := more p pg d dd
    exact ⟨q,Classical.byContradiction fun out =>
      ok j ji ((read j).mpr ⟨low _ ji,V,vb,jv,q,qg,out⟩),pq,hit⟩
  have none i (_ : M.mem i α) (ie : M.mem i E) : False := by
    obtain_dep ⟨j,je,first⟩ := KP.mem_minimal_exists_d k (set := E) ⟨i,ie⟩
    obtain_dep ⟨ja,V,vb,jv,p,pg,no⟩ := (read j).mp je
    exact no (h.2.2.2.2.1 j ja V vb jv p (sub _ pg)
      (prior (h.1.transitive _ ja) (fun r rj re => first r re rj) pg))
  exact fun p pg => h.2.2.2.2.2 p (sub _ pg) (prior (fun _ t => t) none pg)

end YesMetaZFC.SetTheory.Descriptive
