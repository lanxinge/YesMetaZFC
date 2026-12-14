import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 已有序数单射界的集合比较

只对已可良序的集合取内部基数代表，不加入选择公理。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

theoremₛ bounded_cardinal_l {κ X} (hκ : M.IsOrdinal κ) (bound : M.CardinalLessOrEqual I X κ) :
    ∃ μ F, M.IsCardinal I μ ∧ M.IsSetBijectionFromTo I F μ X := by
  obtain_dep ⟨δ,hδ,κδ⟩ := exists_cardinalAbove hZF I hκ
  obtain_dep ⟨μ,F,_,hμ,bijection⟩ := small_enumeration_l I hZF hδ κδ bound
  exact ⟨μ,F,hμ,bijection⟩

theoremₛ bounded_compare_l {κ X Y} (hκ)
    (hx : M.CardinalLessOrEqual I X κ) (hy : M.CardinalLessOrEqual I Y κ) :
    M.CardinalLessOrEqual I X Y ∨ M.CardinalLessOrEqual I Y X := by
  obtain_dep ⟨μ,F,hμ,fx⟩ := bounded_cardinal_l I hZF hκ hx
  obtain_dep ⟨ν,G,hν,gy⟩ := bounded_cardinal_l I hZF hκ hy
  have transport {μ ν X Y F G} (fx : M.IsSetBijectionFromTo I F μ X) (gy : M.IsSetBijectionFromTo I G ν Y)
      (sub : M.MemberSubset μ ν) : M.CardinalLessOrEqual I X Y := by
    obtain ⟨J,j⟩ := exists_inverseBijection hZF I fx
    obtainₛ K, k := ⟪μ ↪ ν⟫ using I via sub
    obtain ⟨L,l⟩ := exists_compositionInjection hZF I j.1 k
    balance [exists_compositionInjection, gy.1]
  rcases KP.ordinal_trichotomy_l (modelsKP hZF) hμ.1 hν.1 with same | μν | νμ
  · exact Or.inl (transport fx gy ((same ▸ fun _ h => h)))
  · exact Or.inl (transport fx gy (hν.1.transitive μ μν))
  · exact Or.inr (transport gy fx (hμ.1.transitive ν νμ))

theoremₛ small_infinite_bound_l {ω κ X} (hκ : M.IsUncountableCardinal I ω κ)
    (bound) (small : ¬ M.CardinalLessOrEqual I κ X) :
    ∃ μ, M.mem μ κ ∧ M.IsInfiniteCardinal I ω μ ∧ M.CardinalLessOrEqual I X μ := by
  have strict : M.CardinalLess I X κ := ⟨bound,fun eq => small (by
    obtain ⟨F,fn⟩ := eq.symm hZF I
    exact ⟨F,fn.1⟩)⟩
  obtain_dep ⟨α,hα,xα⟩ := ordinal_small_bound_l I hZF hκ.1.1 strict
  obtain_dep ⟨μ,hμ,inf,αμ,_⟩ := common_cardinal_l I hZF hκ.1.1 hκ.2 hα hα
  obtain ⟨F,fn⟩ := xα
  obtain ⟨G,gn⟩ := αμ
  exact ⟨μ,hμ,inf,exists_compositionInjection hZF I fn gn⟩

theoremₛ cardinal_not_le_member_l {κ μ} (hκ : M.IsCardinal I κ) (hμ : M.mem μ κ) :
    ¬ M.CardinalLessOrEqual I κ μ := by
  intro bound
  balance [hκ.2, equinumerous_of_cardinalLessOrEqual, exists_inclusionInjection, hκ.1.transitive]

theoremₛ cardinal_succ_bound_l {ℓ ν i}
    (s : M.IsCardinalSuccessor I ν ℓ) (hi : M.mem i ν) :
    M.CardinalLessOrEqual I i ℓ := by
  obtain ⟨ρ,g,ρν,rc,gb⟩ := ZF.small_enumeration_l I hZF s.1 hi
    (ZF.exists_inclusionInjection hZF I (fun _ => id))
  obtainₛ F, Fb := ⟪invₛ(g)⟫ via gb
  have sub : M.MemberSubset ρ ℓ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) rc.1 (s.1.1.mem s.2.1) with e | lt | gt
    · exact e ▸ fun _ => id
    · exact (s.1.1.mem s.2.1).transitive ρ lt
    · exact ((s.2.2 ρ rc gt).elim
        (fun e => KP.mem_irrefl_d (ZF.modelsKP hZF) ν (e.symm ▸ ρν))
        (fun h => KP.mem_irrefl_d (ZF.modelsKP hZF) ν (s.1.1.transitive ρ ρν ν h))).elim
  obtainₛ J, Jf := ⟪ρ ↪ ℓ⟫ using I via sub
  balance [ZF.exists_compositionInjection, Fb.1]

theoremₛ cardinal_succ_mem_l {ℓ ν x}
    (s) (xo : M.IsOrdinal x)
    (bound : M.CardinalLessOrEqual I x ℓ) : M.mem x ν := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) xo s.1.1 with e | lt | gt
  · exact (ZF.cardinal_not_le_member_l I hZF s.1 s.2.1 (e ▸ bound)).elim
  · exact lt
  · obtainₛ f, fi := ⟪ν ↪ x⟫ using I via (xo.transitive ν gt)
    obtain ⟨g,gi⟩ := bound
    exact (ZF.cardinal_not_le_member_l I hZF s.1 s.2.1 (ZF.exists_compositionInjection hZF I fi gi)).elim

end YesMetaZFC.SetTheory.ZF
