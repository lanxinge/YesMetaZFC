import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchPrefixChecks

/-! # 有限检验的实际分离公式 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def prefix_length_m : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
private noncomputable def prefix_digit_m : Formula 1 3 := it_prefix_digit_m (.bound 0) (.bound 1) (.bound 2)
private noncomputable def prefix_subset_m : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)

private theoremₛ prefix_length_closed_l : prefix_length_m.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
private theoremₛ prefix_digit_closed_l : prefix_digit_m.FreeClosed := it_prefix_digit_m_freeClosed _ _ _ rfl rfl rfl
private theoremₛ prefix_subset_closed_l : prefix_subset_m.FreeClosed :=
  (Formula.subset_freeClosed_iff ..).mpr ⟨rfl, rfl⟩

attribute [local simp] prefix_length_closed_l prefix_digit_closed_l prefix_subset_closed_l

private theoremₛ vec2_eq_l (a b : M.Domain) :
    Surface.sp_cons a (Surface.sp_cons b Fin.elim0) = (fun i : Fin 2 => [a,b].get i) := by
  funext i
  have vals : i.val = 0 ∨ i.val = 1 := by omega
  have cases : i = 0 ∨ i = 1 := vals.imp Fin.ext Fin.ext
  rcases cases with rfl | rfl <;> rfl

private theoremₛ vec3_eq_l (a b c : M.Domain) :
    Surface.sp_cons a (Surface.sp_cons b (Surface.sp_cons c Fin.elim0)) = (fun i : Fin 3 => [a,b,c].get i) := by
  funext i
  have vals : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := vals.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  rcases cases with rfl | rfl | rfl <;> rfl

private set_predicate Prefix_length_d / prefix_length_test_m (X R k A v) in M using I,
    (2 : Nat), prefix_length_m, prefix_length_closed_l :=
  ⟪rr_truth_sat_l(X,R,rowₛ[k,A,v])⟫

private set_predicate Prefix_digit_d / prefix_digit_test_m (X R v i a) in M using I,
    (2 : Nat), prefix_digit_m, prefix_digit_closed_l :=
  ⟪rr_truth_sat_l(X,R,rowₛ[v,i,a])⟫

private set_predicate Prefix_subset_d / prefix_subset_test_m (X R t b) in M using I,
    (1 : Nat), prefix_subset_m, prefix_subset_closed_l :=
  ⟪rr_truth_sat_l(X,R,rowₛ[t,b])⟫

set_predicate It_prefix_check_d / it_prefix_check_m (ω o Q G B A S x n u) in M using I, Z, Z.1 :=
  ⟪∃ i v m a X R w z k A' S' j, kpair0_sat_l(u,i,v) ∧ i ∈ B ∧ n ∈ i ∧ KP.succ0_sat_l(m,n) ∧
    rd_entry0_sat_l(i,a,Q) ∧ Smdl_d(a,X,R) ∧ rr_layer_sat_l(ω,X,R,w,z) ∧ rd_entry0_sat_l(m,k,z) ∧
    it_map_sat_l(G,o,i,j) ∧ rd_entry0_sat_l(A,A',j) ∧ rd_entry0_sat_l(S,S',j) ∧ rd_entry0_sat_l(v,S',R) ∧
    prefix_length_test_sat_l(X,R,k,A',v) ∧
    (∀ l a l' a', l ∈ m → rd_entry0_sat_l(l,a,x) → rd_entry0_sat_l(l,l',z) → rd_entry0_sat_l(a,a',z) →
      prefix_digit_test_sat_l(X,R,v,l',a'))⟫

theoremₛ it_prefix_check_iff_l (ω o Q G B A S x n u : M.Domain) :
    It_prefix_check_d Z ω o Q G B A S x n u ↔ It_prefix_test_d Z ω o Q G B A S x n u := by
  repeat refine exists_congr fun _ => ?_
  repeat refine and_congr Iff.rfl ?_
  refine and_congr (iff_of_eq (congrArg (Rr_truth_d I _ _ prefix_length_m) (vec3_eq_l ..))) ?_
  repeat refine forall_congr' fun _ => ?_
  repeat refine imp_congr_right fun _ => ?_
  exact iff_of_eq (congrArg (Rr_truth_d I _ _ prefix_digit_m) (vec3_eq_l ..))

set_predicate It_prefix_edge_d / it_prefix_edge_m (Q G u v) in M using I,Z,Z.1 :=
  ⟪∃ i j a b f t c X R, kpair0_sat_l(u,i,a) ∧ kpair0_sat_l(v,j,b) ∧ i ∈ j ∧
    it_map_sat_l(G,i,j,f) ∧ rd_entry0_sat_l(a,t,f) ∧ rd_entry0_sat_l(j,c,Q) ∧ Smdl_d(c,X,R) ∧
    prefix_subset_test_sat_l(X,R,t,b)⟫

theoremₛ it_prefix_edge_iff_l (Q G u v : M.Domain) : It_prefix_edge_d Z Q G u v ↔ It_prefix_link_d Z Q G u v := by
  repeat refine exists_congr fun _ => ?_
  repeat refine and_congr Iff.rfl ?_
  exact iff_of_eq (congrArg (Rr_truth_d I _ _ prefix_subset_m) (vec2_eq_l ..))

end YesMetaZFC.SetTheory.LargeCardinal
