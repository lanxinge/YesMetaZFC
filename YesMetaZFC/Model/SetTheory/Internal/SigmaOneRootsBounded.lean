import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSetCertificate
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram

/-! # Σ₁ 语法的有界证书

在程序的传递界里读取指令与引用。两个根集分别标记有界矩阵和存在前缀，
于是即使主码没有标记查询行，也能核验它确实是一个 Σ₁ 查询。 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private theorem sb_at_vars_mem_l {k : M.Models KP} {o : Nat} {U F r i j : M.Domain}
    (tr : M.TransitiveSet U) (fu : M.mem F U) (h : Sb_at_d (kp_pair_l k) o F r i j) : M.mem i U ∧ M.mem j U := by
  obtain_dep ⟨c,rc,a,_,_,ab,tag⟩ := h
  exact ab.mem_l M tr ((tag.mem_l M tr (rd_entry_transitive_l tr fu rc).2).2)

variable (k : M.Models KP) in
private set_predicate Sb_node0_d / sb_node0_m (U F T r) in M using k :=
  ⟪(∃ i ∈ U, ∃ j ∈ U, Sb_at0_d[0] (U,F,r,i,j)) ∨ (∃ i ∈ U, ∃ j ∈ U, Sb_at0_d[1] (U,F,r,i,j)) ∨
    (∃ i ∈ T, ∃ j ∈ T, Sb_at0_d[2] (U,F,r,i,j)) ∨ (∃ i ∈ U, ∃ j ∈ U, ∃ q ∈ T, Sb_bex0_d(U,F,r,i,j,q))⟫

private theorem sb_node0_delta_l {d} (U F T r : Term d) : (sb_node0_m U F T r).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (sb_at0_delta_l ..))) <|
    .disj (.existsMem _ (.existsMem _ (sb_at0_delta_l ..))) <|
      .disj (.existsMem _ (.existsMem _ (sb_at0_delta_l ..))) (.existsMem _ (.existsMem _ (.existsMem _ (sb_bex0_delta_l ..))))

private theorem sb_node0_read_l {k : M.Models KP} {U F T r : M.Domain} (tr : M.TransitiveSet U) (fu : M.mem F U) :
    Sb_node0_d k U F T r ↔ Sb_node_d (kp_pair_l k) F T r := by
  simp only [Sb_node0_d,Sb_node_d,sb_at0_read_l tr fu,sb_bex0_read_l tr fu]
  have atom (o : Nat) : (∃ i, M.mem i U ∧ ∃ j, M.mem j U ∧ Sb_at_d (kp_pair_l k) o F r i j) ↔
      ∃ i j, Sb_at_d (kp_pair_l k) o F r i j := by
    refine ⟨fun ⟨i,_,j,_,h⟩ => ⟨i,j,h⟩,fun ⟨i,j,h⟩ => ?_⟩
    exact ⟨i,(sb_at_vars_mem_l tr fu h).1,j,(sb_at_vars_mem_l tr fu h).2,h⟩
  refine or_congr (atom 0) (or_congr (atom 1) (or_congr Iff.rfl ⟨fun ⟨i,_,j,_,q,hq,h⟩ => ⟨i,j,q,hq,h⟩,?_⟩))
  rintro ⟨i,j,q,hq,h⟩
  have g := h
  obtain_dep ⟨_,_,_,_,_,_,a,_,_,row,_⟩ := g
  obtain_dep ⟨hi,hj⟩ := sb_at_vars_mem_l tr fu row
  exact ⟨i,hi,j,hj,q,hq,h⟩

variable (k : M.Models KP) in
set_predicate Ss1_roots0_d / ss1_roots0_m (U F m T W) in M using k, k.1 :=
  ⟪T ⊆ m ∧ (∀ r ∈ T, Sb_node0_d(U,F,T,r)) ∧ W ⊆ m ∧
    (∀ r ∈ W, r ∈ T ∨ ∃ j ∈ U, ∃ q ∈ W, Sb_at0_d[3] (U,F,r,j,q))⟫

theorem ss1_roots0_delta_l {d} (U F m T W : Term d) : (ss1_roots0_m U F m T W).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (sb_node0_delta_l ..)) (.conj (.atom ..)
    (.forallMem _ (.disj (.mem ..) (.existsMem _ (.existsMem _ (sb_at0_delta_l ..)))))))

theorem ss1_roots0_read_l {k : M.Models KP} {U F m T W : M.Domain} (tr : M.TransitiveSet U) (fu : M.mem F U) :
    Ss1_roots0_d k U F m T W ↔ Ss1_roots_d (kp_pair_l k) F m T W := by
  simp only [Ss1_roots0_d,Ss1_roots_d,Sb_roots_d,sb_node0_read_l tr fu,sb_at0_read_l tr fu]
  refine ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b⟩,c,fun r rw => (d r rw).imp_right (fun ⟨j,_,q,hq,h⟩ => ⟨j,q,hq,h⟩)⟩,?_⟩
  rintro ⟨⟨a,b⟩,c,d⟩
  exact ⟨a,b,c,fun r rw => (d r rw).imp_right fun ⟨j,q,hq,h⟩ => ⟨j,(sb_at_vars_mem_l tr fu h).1,q,hq,h⟩⟩

end YesMetaZFC.SetTheory.Internal
