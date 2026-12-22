import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Ord.Normal

/-! # 非降序数列的值域序型

相同的值可以重复出现。一个值在值域中的秩至多是它的任一出现位置。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ρ β ξ η i j f C τ r : M.Domain}

private set_predicate Or_late_d / or_late_m (f r i) in M using I :=
  ⟪∃ x j, Formula.satisfies_orderedPairMem_iff(i,x,f) ∧
    Formula.satisfies_orderedPairMem_iff(x,j,r) ∧ i ∈ j⟫

namespace Structure.IsNondecreasingOrdinalSequence
variable (s : M.IsNondecreasingOrdinalSequence I f ρ)
include s

theoremₛ reflect_l (k : M.Models KP)
    (ix : M.PairMember I i ξ f) (jy : M.PairMember I j η f) (xy : M.mem ξ η) : M.mem i j := by
  have ir := (s.1.1.2.2 i).mpr ⟨ξ,ix⟩
  have jr := (s.1.1.2.2 j).mpr ⟨η,jy⟩
  rcases s.1.1.1.compare_eq_l k.1 ir jr with eq | lt | gt
  · exact (KP.mem_irrefl_d k η (s.1.1.2.1.2 j ξ η (eq ▸ ix) jy ▸ xy)).elim
  · exact lt
  · rcases s.2 j jr i ir gt η ξ jy ix with e | yx
    · exact (KP.mem_irrefl_d k η (e.symm ▸ xy)).elim
    · exact (KP.mem_irrefl_d k η ((s.1.2 j jr η jy).transitive ξ xy η yx)).elim

theoremₛ range_l (Z : M.Models ZF) (ran : M.IsRangeOf I C f) (rank : Or_subset_rank_d I C τ r) :
    (∀ i x j, M.PairMember I i x f → M.PairMember I x j r → j = i ∨ M.mem j i) ∧ M.MemberSubset τ ρ := by
  let k := ZF.modelsKP Z
  have o := s.1.1.1
  obtainₛ B,read := ⟪i ∈ ρ | Or_late_d(f,r,i)⟫ using I
  have no : ¬ ∃ i, M.mem i B := by
    intro ne
    obtain_dep ⟨i,ib,first⟩ := o.least_eq_l Z.1 (fun v h => ((read v).mp h).1) ne
    obtain_dep ⟨ir,x,j,ix,xj,ij⟩ := (read i).mp ib
    obtain_dep ⟨y,yc,yx,yi⟩ := (rank.2.2 x j xj i).mp ij
    obtain_dep ⟨l,ly⟩ := (ran y).mp yc
    have li := s.reflect_l I k ly ix yx
    rcases first l ((read l).mpr ⟨o.transitive i ir l li,y,i,ly,yi,li⟩) with eq | il
    · exact KP.mem_irrefl_d k i (eq.symm ▸ li)
    · exact KP.mem_irrefl_d k i ((o.mem ir).transitive l li i il)
  have le i x j (ix : M.PairMember I i x f) (xj : M.PairMember I x j r) : j = i ∨ M.mem j i := by
    have ir := (s.1.1.2.2 i).mpr ⟨x,ix⟩
    have oj := rank.1.mem (rank.2.1.1.1.output_mem_of_pairMember xj)
    exact (KP.ordinal_trichotomy_l k oj (o.mem ir)).elim Or.inl fun h => .inr (h.resolve_right
      fun ij => no ⟨i,(read i).mpr ⟨ir,x,j,ix,xj,ij⟩⟩)
  refine ⟨le,?_⟩
  intro j jt
  obtain_dep ⟨x,xc,xj⟩ := rank.2.1.2 j jt
  obtain_dep ⟨i,ix⟩ := (ran x).mp xc
  have ir := (s.1.1.2.2 i).mpr ⟨x,ix⟩
  exact (le i x j ix xj).elim (fun e => e.symm ▸ ir) (o.transitive i ir j)

end Structure.IsNondecreasingOrdinalSequence
end YesMetaZFC.SetTheory
