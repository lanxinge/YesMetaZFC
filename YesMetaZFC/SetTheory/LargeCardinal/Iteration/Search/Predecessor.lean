import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Overlap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberClub

/-! # 用较早行的临界点后继和生成元选取前驱
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c R S j d γ i x a b V h D F p u L Q T G N ξ : M.Domain}
variable {O : M.Domain}

/-- 只查询已有行。第一款检验所属模型给出的临界点后继界，
第二款检验扩张子作用时的实际生成元。填充位置不参与选择。 -/
set_predicate Itp_reach_d / itp_reach_m (ω T O G R ξ x) in M using (Extensional M) :=
  ⟪∃ p d L F, rd_entry0_sat_l(ξ,p,R) ∧ It_payload_d(p,d,L,F) ∧ x ∈ L ∧
    ((∃ b N S, rd_entry0_sat_l(ξ,b,O) ∧ kpair0_sat_l(b,N,S) ∧ Ra_number_d(d,N,x)) ∨
      ∃ j i c V Q h, KP.succ0_sat_l(j,ξ) ∧ it_pred_sat_l(T,i,j) ∧
        rd_entry0_sat_l(i,c,O) ∧ kpair0_sat_l(c,V,Q) ∧ It_map_d(G,i,j,h) ∧
        ∃ γ ∈ L, Eg_generator_d(ω,V,h,d,γ) ∧ (x ∈ γ ∨ Formula.satisfies_extensionalEq_iff_eq(x,γ)))⟫

set_predicate Itp_parent_d / itp_parent_m (ω T O G R ξ x i) in M using (Extensional M) :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,ξ) ∨ i ∈ ξ ∧ Itp_reach_d(ω,T,O,G,R,i,x)) ∧
    ∀ u ∈ i, ¬ Itp_reach_d(ω,T,O,G,R,u,x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 新行的前驱只用当前树和临界点计算。没有旧行命中时取当前末节点。 -/
theoremₛ itp_parent_l (ω T O G R x : M.Domain) (ord : M.IsOrdinal ξ) :
    ∃ i, Itp_parent_d ω T O G R ξ x i := by
  letₛ D := ⟪u ∈ ξ | Itp_reach_d(ω,T,O,G,R,u,x)⟫ with read
  by_cases ne : ∃ u, M.mem u D
  · haveₛ⟨i,id',min⟩ := KP.mem_minimal_exists_d k ne
    obtain ⟨it,hit⟩ := (read i).mp id'
    exact ⟨i,.inr ⟨it,hit⟩,fun u ui hu => min _ ((read _).mpr
      ⟨ord.transitive _ it _ ui,hu⟩) ui⟩
  exact ⟨ξ,.inl rfl,fun u ut hit => ne ⟨u,(read _).mpr ⟨ut,hit⟩⟩⟩

omit Z in
theoremₛ Itp_parent_d.unique_l (l : M.Models KP) (ord : M.IsOrdinal ξ)
    (first : Itp_parent_d ω T O G R ξ x i) (second : Itp_parent_d ω T O G R ξ x u) : i = u := by
  rcases first.1 with rfl | ⟨it,a⟩
  · rcases second.1 with rfl | ⟨ut,b⟩
    · rfl
    · exact (first.2 _ ut b).elim
  rcases second.1 with rfl | ⟨ut,b⟩
  · exact (second.2 _ it a).elim
  rcases ord.compare_eq_l l.1 it ut with eq | lt | gt
  · exact eq
  · exact (second.2 _ lt a).elim
  · exact (first.2 _ gt b).elim

end YesMetaZFC.SetTheory.LargeCardinal
