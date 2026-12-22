import YesMetaZFC.SetTheory.Ideal.ClubRowUnion
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! # 有界行族的共同共尾度

若每个真前缀的并都还没有覆盖目标，前缀并序列的定义域就是全长。
即使中间有重复项，它也给出两个极限序数的共尾度相等。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {κ θ P μ ν : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

include Z in
theoremₛ Oc_rows_d.cofinality_l (lk : M.IsLimitOrdinal κ) (lt : M.IsLimitOrdinal θ)
    (rows : Oc_rows_d I κ θ P)
    (bd : ∀ i, M.mem i κ → ∃ z, M.mem z θ ∧ ∀ r, M.mem r i → ¬ M.PairMember I r z P)
    (a : M.IsCofinality I μ κ) (b : M.IsCofinality I ν θ) : μ = ν := by
  obtain_dep ⟨ρ,F,rk,o,fn,read,reach⟩ := rows.sequence_l I Z lk lt.1
  have eq : ρ = κ := by
    rcases KP.ordinal_trichotomy_l k o lk.1 with eq | lt' | gt
    · exact eq
    · obtain_dep ⟨z,zt,miss⟩ := bd ρ lt'
      obtain_dep ⟨i,x,ix,zx⟩ := reach z zt
      obtain_dep ⟨_,r,ri,rz⟩ := (read i x ix z).mp zx
      exact (miss r (o.transitive i (fn.input_mem_of_pairMember ix) r ri) rz).elim
    · exact (KP.mem_irrefl_d k κ (rk κ gt)).elim
  subst ρ
  have seq : M.IsOrdinalValuedSequence I F κ := ⟨⟨o,fn.1,fn.2.1⟩,
    fun _ _ _ h => lt.1.mem (fn.output_mem_of_pairMember h)⟩
  obtainₛ D,ran := ⟪ranₛ(F)⟫ using I via fn
  have cof : M.IsCofinalNondecreasingOrdinalSequence I F κ θ := by
    refine ⟨lt,⟨seq,?_⟩,⟨lt.1,seq,D,ran,?_⟩,fun _ _ _ h => fn.output_mem_of_pairMember h⟩
    · intro i _ j jk ij x y ix jy
      rcases lt.1.compare_eq_l Z.1 (fn.output_mem_of_pairMember ix) (fn.output_mem_of_pairMember jy) with eq | xy | yx
      · exact .inl eq
      · exact .inr xy
      obtain_dep ⟨yt,r,ri,ry⟩ := (read _ _ ix _).mp yx
      exact (KP.mem_irrefl_d k y ((read _ _ jy _).mpr ⟨yt,r,(o.mem jk).transitive i ij r ri,ry⟩)).elim
    · intro z
      constructor
      · intro zt
        obtain_dep ⟨i,x,ix,zx⟩ := reach z zt
        exact ⟨x,(ran x).mpr ⟨i,ix⟩,zx⟩
      · rintro ⟨x,xd,zx⟩
        obtain_dep ⟨i,ix⟩ := (ran x).mp xd
        exact lt.1.transitive _ (fn.output_mem_of_pairMember ix) _ zx
  exact cof.cofinality_eq_lengthCofinality Z I a b

end YesMetaZFC.SetTheory.Ideal
