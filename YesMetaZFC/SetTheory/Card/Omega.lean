import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Tactic.ObtainDep

/-! # 模型内部 ω 的基数性

跳过一个自然数给出 ω 到其真子集的实际单射。对内部自然数归纳，排除 ω 向
有限序数的单射，从而补全 ω 是初始序数的证书；不假设模型的 ω 外部标准。
-/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ omega_skip_l (hZF : M.Models ZF) {ω i} (hω : M.IsOmega ω) (hi : M.mem i ω) :
    ∃ F, M.IsSetInjectionFromTo I F ω ω ∧ ∀ x, ¬ M.PairMember I x i F := by
  classical
  obtainₛ F, hF, he := ⟪x ∈ ω ↦ y ∈ ω | (x ∈ i ∧ y = x) ∨ (x ∉ i ∧ Formula.satisfies_isSuccessor_iff(y, x))⟫ using I
  case total =>
    intro x hx
    by_cases hxi : M.mem x i
    · exact ⟨x, (Or.inl ⟨hxi, rfl⟩)⟩
    · obtain_dep ⟨y, hy, _⟩ := hω.1.2 x hx
      exact ⟨y, (Or.inr ⟨hxi, hy⟩)⟩
  case unique =>
    intro x _ y z hy hz
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact hy.2.trans hz.2.symm
    · exact False.elim (hz.1 hy.1)
    · exact False.elim (hy.1 hz.1)
    · exact Structure.SuccessorOf.eq hZF.1 hy.2 hz.2
  case bound =>
    intro x y hx hy
    rcases hy with hy | hy
    · exact hy.2 ▸ hx
    · obtain_dep ⟨z, hz, hzω⟩ := hω.1.2 x hx
      exact Structure.SuccessorOf.eq hZF.1 hy.2 hz ▸ hzω
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · intro x y z hx hy
    have hxω := hF.input_mem_of_pairMember hx
    have hyω := hF.input_mem_of_pairMember hy
    rcases ((he x z).mp hx).2 with hx | hx <;>
      rcases ((he y z).mp hy).2 with hy | hy
    · exact hx.2.symm.trans hy.2
    · have hyz := hy.2.predecessor_mem
      exact False.elim (hy.1 ((hω.members_areOrdinals (ZF.modelsKP hZF) i hi).transitive x hx.1 y (hx.2 ▸ hyz)))
    · have hxz := hx.2.predecessor_mem
      exact False.elim (hx.1 ((hω.members_areOrdinals (ZF.modelsKP hZF) i hi).transitive y hy.1 x (hy.2 ▸ hxz)))
    · balance [Structure.SuccessorOf.predecessor_eq, hω.members_areOrdinals, ZF.modelsKP, hZF.1, hx.2, hy.2]
  · intro x hx
    rcases ((he x i).mp hx).2 with hx | hx
    · exact (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.irrefl i hi (hx.2.symm ▸ hx.1)
    · exact hx.1 hx.2.predecessor_mem

theoremₛ omega_not_le_finite_l (hZF) .. (hω) :
    ∀ n, M.mem n ω → ¬ M.CardinalLessOrEqual I ω n := by
  classical
  apply hω.induction (fun n => ¬ M.CardinalLessOrEqual I ω n)
  · obtainₛ T, hT := ⟪n ∈ ω | ¬ Formula.satisfies_cardinalLessOrEqual_iff(ω, n)⟫ using I
    exact ⟨T, hT⟩
  · intro e he ⟨F, hF⟩
    obtain_dep ⟨o, _, ho⟩ := hω.1.1
    obtain_dep ⟨x, hx, _⟩ := hF.1.2.2 o ho
    balance [he]
  · intro n hn ih s hs ⟨F, hF⟩
    by_cases hhit : ∃ i, M.PairMember I i n F
    · obtain ⟨i, hi⟩ := hhit
      obtain_dep ⟨G, hG, hGi⟩ := omega_skip_l I hZF hω (hF.1.input_mem_of_pairMember hi)
      obtain_dep ⟨H, hH, he⟩ := exists_compositionFunction hZF I hG.1 hF.1
      have hinj : M.IsSetInjective I H := by
        intro x y v hx hy
        obtain_dep ⟨_, a, hxa, hav⟩ := (he x v).mp hx
        obtain_dep ⟨_, b, hyb, hbv⟩ := (he y v).mp hy
        have hab := hF.2 a b v hav hbv
        exact hG.2 x y a hxa (hab ▸ hyb)
      apply ih
      refine ⟨H, ⟨hH.1, hH.2.1, fun x hx => ?_⟩, hinj⟩
      obtain_dep ⟨y, hy, hxy⟩ := hH.2.2 x hx
      rcases (hs y).mp hy with hyn | heq
      · exact ⟨y, hyn, hxy⟩
      · have heq := hZF.1.eq_of_same_members y n heq
        subst y
        obtain_dep ⟨_, a, hxa, han⟩ := (he x n).mp hxy
        have hai := hF.2 a i n han hi
        exact False.elim (hGi x (hai ▸ hxa))
    · apply ih
      refine ⟨F, ⟨hF.1.1, hF.1.2.1, fun x hx => ?_⟩, hF.2⟩
      obtain_dep ⟨y, hy, hxy⟩ := hF.1.2.2 x hx
      rcases (hs y).mp hy with hyn | heq
      · exact ⟨y, hyn, hxy⟩
      · exact False.elim (hhit ⟨x, hZF.1.eq_of_same_members y n heq ▸ hxy⟩)

/-- ω 的基数性由原 ZF 自动取得，不再要求调用者另行给出。 -/
theoremₛ omega_cardinal_l (hZF) .. (hω) : M.IsCardinal I ω := by
  refine ⟨hω.isOrdinal (ZF.modelsKP hZF), fun n hn he => ?_⟩
  obtain ⟨F, hF⟩ := he.symm hZF I
  exact omega_not_le_finite_l I hZF hω n hn ⟨F, hF.1⟩

/-- 可数集添加一个元素仍可数；旧值移到后继，新元素使用零。 -/
theoremₛ countable_insert_l (hZF) {ω X S a} (hω)
    (hX : M.CardinalLessOrEqual I X ω) (hS : ∀ x, M.mem x S ↔ M.mem x X ∨ x = a) :
    M.CardinalLessOrEqual I S ω := by
  classical
  obtain ⟨F, hF⟩ := hX
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  have hz {y n} (hy : y = e) (hs : M.SuccessorOf y n) : False := he n (hy ▸ hs.predecessor_mem)
  obtainₛ g₀, fn, edge := ⟪x ∈ S ↦ y ∈ ω |
    (x = a ∧ y = e) ∨ (x ≠ a ∧ ∃ n, ⟨x, n⟩[_] ∈ F ∧ Formula.satisfies_isSuccessor_iff(y, n))⟫ using I
  case total =>
    intro x hx
    by_cases hxa : x = a
    · exact ⟨e, (Or.inl ⟨hxa, rfl⟩)⟩
    · have hxX := ((hS x).mp hx).resolve_right hxa
      obtain_dep ⟨n, hn, hxn⟩ := hF.1.2.2 x hxX
      obtain_dep ⟨y, hy, _⟩ := hω.1.2 n hn
      exact ⟨y, (Or.inr ⟨hxa, n, hxn, hy⟩)⟩
  case unique =>
    intro x _ y z hy hz'
    rcases hy with hy | ⟨hne, n, hxn, hy⟩ <;>
      rcases hz' with hz' | ⟨hne', m, hxm, hz'⟩
    · exact hy.2.trans hz'.2.symm
    · exact False.elim (hne' hy.1)
    · exact False.elim (hne hz'.1)
    · have hnm := hF.1.1.2 x n m hxn hxm
      subst m
      balance [Structure.SuccessorOf.eq hZF.1]
  case bound =>
    intro x y _ hy
    rcases hy with hy | ⟨_, n, hxn, hy⟩
    · exact hy.2 ▸ heω
    · obtain_dep ⟨s, hs, hsω⟩ := hω.1.2 n (hF.1.output_mem_of_pairMember hxn)
      exact Structure.SuccessorOf.eq hZF.1 hy hs ▸ hsω
  refine ⟨g₀, fn, ?_⟩
  intro x y z e₁ e₂
  obtain ⟨_, hx⟩ := (edge x z).mp e₁
  obtain ⟨_, hy⟩ := (edge y z).mp e₂
  rcases hx with hx | ⟨_, n, hxn, hx⟩ <;>
    rcases hy with hy | ⟨_, m, hym, hy⟩
  · exact hx.1.trans hy.1.symm
  · exact False.elim (hz hx.2 hy)
  · exact False.elim (hz hy.2 hx)
  · have heq := Structure.SuccessorOf.predecessor_eq hZF.1
      (hω.members_areOrdinals (ZF.modelsKP hZF) n (hF.1.output_mem_of_pairMember hxn)) hx hy
    subst m
    balance [hF.2]

end YesMetaZFC.SetTheory.ZF
