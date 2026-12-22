import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! # 保序映射下比较两个序数子集的序型

若有严格保序图把 C 中各点送入 D，就把每个点在 C 中的秩与对应像点在 D
中的秩相比较。反例在 C 中的秩不可能最小。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ Or_subset_rank_d.image_l (Z : M.Models ZF) {C D τ σ r s f}
    (src : Or_subset_rank_d I C τ r) (dst : Or_subset_rank_d I D σ s)
    (hit : ∀ x, M.mem x C → ∃ y, M.mem y D ∧ M.PairMember I x y f)
    (inc : ∀ ⦃x z y w⦄, M.PairMember I x y f → M.PairMember I z w f → M.mem x z → M.mem y w) :
    M.MemberSubset τ σ := by
  let k := ZF.modelsKP Z
  obtainₛ B,read := ⟪i ∈ τ | ∃ x y, ∃ j ∈ i, ⟨x,i⟩[_] ∈ r ∧ ⟨x,y⟩[_] ∈ f ∧ ⟨y,j⟩[_] ∈ s⟫ using I
  have no : ¬ ∃ i, M.mem i B := by
    intro ne
    obtain_dep ⟨i,ib,first⟩ := src.1.least_eq_l Z.1 (fun v h => ((read v).mp h).1) ne
    obtain_dep ⟨it,x,y,j,ji,xi,xy,yj⟩ := (read i).mp ib
    obtain_dep ⟨z,zc,zx,zj⟩ := (src.2.2 x i xi j).mp ji
    obtain_dep ⟨w,wd,zw⟩ := hit z zc
    obtain_dep ⟨a,_,wa⟩ := dst.2.1.1.1.2.2 w wd
    have aj := (dst.2.2 y j yj a).mpr ⟨w,wd,inc zw xy zx,wa⟩
    rcases first j ((read j).mpr ⟨src.1.transitive i it j ji,z,w,a,aj,zj,zw,wa⟩) with e | ij
    · exact KP.mem_irrefl_d k i (e.symm ▸ ji)
    · exact KP.mem_irrefl_d k i ((src.1.mem it).transitive j ji i ij)
  intro i it
  obtain_dep ⟨x,xc,xi⟩ := src.2.1.2 i it
  obtain_dep ⟨y,yd,xy⟩ := hit x xc
  obtain_dep ⟨j,js,yj⟩ := dst.2.1.1.1.2.2 y yd
  rcases KP.ordinal_trichotomy_l k (src.1.mem it) (dst.1.mem js) with eq | ij | ji
  · exact eq.symm ▸ js
  · exact dst.1.transitive j js i ij
  · exact (no ⟨i,(read i).mpr ⟨it,x,y,j,ji,xi,xy,yj⟩⟩).elim

end YesMetaZFC.SetTheory
