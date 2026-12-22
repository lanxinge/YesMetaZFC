import YesMetaZFC.SetTheory.GeneralizedContinuum
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Properties.SuccessorBound

/-! # GCH 下有界子集的计数

在不可数基数 ρ 以下，任一初段的幂集都能单射到 ρ。在有选择公理的模型中，
对全体初段求并即可一次编号所有有界子集，不要求 ρ 正则。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω ρ a P : M.Domain}

theoremₛ ZF.gch_initial_l (Z : M.Models ZF) (hw : M.IsOmega ω) (gch : GCH_d I)
    (card : M.IsUncountableCardinal I ω ρ) (ar : M.mem a ρ) (pow : M.IsPowerSetOf P a) :
    M.CardinalLessOrEqual I P ρ := by
  obtain_dep ⟨μ,mr,inf,⟨_,inj⟩,_⟩ := common_cardinal_l I Z card.1.1 card.2 ar ar
  obtain_dep ⟨Q,δ,_,pq,next,b⟩ := gch_power_l I Z gch hw inf
  obtain_dep ⟨_,i⟩ := power_injection_l I Z pow pq inj
  obtainₛ _,j := ⟪δ ↪ ρ⟫ using I via next.le_card_l I Z card.1 mr
  balance [exists_compositionInjection] via [exists_compositionInjection Z I i b.1]

theoremₛ ZFC.gch_bounded_l (C : M.Models ZFC) (hw : M.IsOmega ω) (gch : GCH_d I)
    (card : M.IsUncountableCardinal I ω ρ) :
    ∃ B, (∀ X, M.mem X B ↔ ∃ a, M.mem a ρ ∧ M.MemberSubset X a) ∧ M.CardinalLessOrEqual I B ρ := by
  let Z := models_zf_l C
  obtainₛ P,pow := ⟪𝒫(ρ)⟫
  obtainₛ B,b := ⟪X ∈ P | ∃ a ∈ ρ, X ⊆ a⟫
  have read X : M.mem X B ↔ ∃ a, M.mem a ρ ∧ M.MemberSubset X a := by
    refine (b X).trans ⟨And.right,fun h => ⟨(pow X).mpr ?_,h⟩⟩
    obtain_dep ⟨a,ar,sub⟩ := h
    exact fun x hx => card.1.1.transitive a ar x (sub x hx)
  let φ : BinarySchema 0 := ⟨closedₛ Formula.subset .newest (.bound 1)⟩
  let e : Env M 0 := ⟨Fin.elim0,fun _ => ρ⟩
  have sat a X : φ.denote e a X ↔ M.MemberSubset X a := readₛ Formula.satisfies_subset_iff _ _ _
  have self := ZF.exists_inclusionInjection Z I (source := ρ) (target := ρ) (fun _ h => h)
  have inf : M.IsInfiniteCardinal I ω ρ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive ω card.2)⟩
  obtainₛ W,w := ⟪ρ × ρ⟫ using I
  obtain_dep ⟨_,i⟩ := cover_bound_l I C φ e (X := B) self w (by
    intro a ar D d
    apply ZF.gch_initial_l I Z hw gch card ar
    exact fun X => (d X).trans ⟨fun h => (sat a X).mp h.2,
      fun sub => ⟨(read X).mpr ⟨a,ar,sub⟩,(sat a X).mpr sub⟩⟩) (by
    intro X hx
    obtain_dep ⟨a,ar,sub⟩ := (read X).mp hx
    exact ⟨a,ar,(sat a X).mpr sub⟩)
  obtain_dep ⟨_,j⟩ := ZF.infinite_product_l I Z hw inf self self w
  exact ⟨B,read,ZF.exists_compositionInjection Z I i j⟩

end YesMetaZFC.SetTheory
