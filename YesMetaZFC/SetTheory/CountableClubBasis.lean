import YesMetaZFC.SetTheory.CountableDirected
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 可数子集上闭无界集的有界有向性与编号参数 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}
variable {ω d f P x a b A t h H D U W z y n : M.Domain}

/-- 可数子集族的非空性、有向性和覆盖性，三项都是有界公式。 -/
set_predicate Cc_basis_d / cc_basis_m (W D) in M :=
  ⟪(∃ a ∈ D, a ∈ D) ∧ (∀ x ∈ W, ∃ a ∈ D, x ∈ a) ∧
    ∀ a ∈ D, ∀ b ∈ D, ∃ d ∈ D, a ⊆ d ∧ b ⊆ d⟫

theoremₛ cc_basis_delta_l {n} (W D : Term n) : (cc_basis_m W D).IsDelta0 :=
  .conj (.existsMem _ (.mem ..)) (.conj (.forallMem _ (.existsMem _ (.mem ..)))
    (.forallMem _ (.forallMem _ (.existsMem _ (.conj (.atom ..) (.atom ..))))))

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ Cc_club_d.basis_l (Z : M.Models ZF) (hw : M.IsOmega ω) (club : Cc_club_d I ω W D) :
    Cc_basis_d W D := by
  letₛ z := ⟪∅[M]⟫
  have small : M.CardinalLessOrEqual I z ω :=
    ZF.exists_inclusionInjection Z I (fun x h => (hz x h).elim)
  haveₛ⟨a,ad,_⟩ := club.unbounded z (fun x h => (hz x h).elim) small
  refine ⟨⟨a,ad,ad⟩,?_,?_⟩
  · intro x xw
    letₛ A := ⟪{x}⟫
    have count := ZF.countable_insert_l I Z hw small (fun y => (hA y).trans (or_iff_right (hz y)).symm)
    haveₛ⟨d,dd,sub⟩ := club.unbounded A (fun y h => (hA _).mp h ▸ xw) count
    exact ⟨d,dd,sub x ((hA _).mpr rfl)⟩
  intro a ad b bd
  obtain ⟨aw,ca⟩ := club.members _ ad
  obtain ⟨bw,cb⟩ := club.members _ bd
  letₛ U := ⟪a ∪ b⟫
  haveₛ⟨d,dd,sub⟩ := club.unbounded U (fun x h => ((hU x).mp h).elim (aw x) (bw x))
    (ZF.countable_union_two_l I Z hw ca cb hU)
  exact ⟨d,dd,fun x h => sub _ ((hU _).mpr (.inl h)),fun x h => sub _ ((hU _).mpr (.inr h))⟩

/-- 把可数子集的所有可数编号一次装入固定的参数集。 -/
theoremₛ cc_index_pool_l (Z : M.Models ZF) (W ω : M.Domain) :
    ∃ P, ∀ d, M.MemberSubset d W → M.CardinalLessOrEqual I d ω →
      ∃ f, M.mem f P ∧ M.IsSetInjectionFromTo I f d ω := by
  letₛ H := ⟪W × ω⟫ using I
  letₛ P := ⟪𝒫(H)⟫
  refine ⟨P,?_⟩
  intro d dw size
  haveₛ⟨f,inj⟩ := size
  refine ⟨f,(hP f).mpr ?_,inj⟩
  intro t tf
  haveₛ⟨x,y,pair⟩ := inj.1.1.1 _ tf
  have xy : M.PairMember I x y f := ⟨t,pair,tf⟩
  exact (hH _).mpr ⟨x,dw _ (inj.1.input_mem_of_pairMember xy),y,inj.1.output_mem_of_pairMember xy,pair⟩

end YesMetaZFC.SetTheory
