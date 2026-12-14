import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.Tactic.Witness

/-! # 可良序定义域的函数像基数界

固定定义域到序数 κ 的单射，为每个像点取其原像编号中的最小者，得到像到 κ
的实际单射。只用 ZF；不从任意满射直接调用选择公理。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ord_image_d / ord_image_m (G F x n) in M using I :=
  ⟪∃ a, Formula.satisfies_orderedPairMem_iff(a, n, G) ∧ Formula.satisfies_orderedPairMem_iff(a, x, F)⟫

/-- 定义域可单射到序数 κ 时，任意满射的目标也可单射到 κ；不要求目标非空。 -/
theoremₛ ZF.ordinal_image_bound_l (hZF : M.Models ZF) {κ A B F} (hκ : M.IsOrdinal κ)
    (hA : M.CardinalLessOrEqual I A κ) (hF : M.IsSetFunctionFromTo I F A B)
    (hs : M.IsSetSurjectiveOnto I F A B) : M.CardinalLessOrEqual I B κ := by
  obtain ⟨G, hG⟩ := hA
  obtainₛ g₀, fn, edge := ⟪x ∈ B ↦ n ∈ κ |
    n ∈ κ ∧ Ord_image_d(G, F, x, n) ∧ ∀ m, Ord_image_d(G, F, x, m) → m ∉ n⟫ using I
  case total =>
    intro x hx
    obtainₛ D, hd := ⟪n ∈ κ | Ord_image_d(G, F, x, n)⟫ using I
    obtain_dep ⟨a, ha, hax⟩ := hs x hx
    obtain_dep ⟨n, hn, han⟩ := hG.1.2.2 a ha
    obtain_dep ⟨m, hm, hmin⟩ := hκ.least_eq_l hZF.1 (fun i hi => ((hd i).mp hi).1) ⟨n, (hd n).mpr ⟨hn, a, han, hax⟩⟩
    have hmκ := ((hd m).mp hm).1
    refine ⟨m, ⟨hmκ, ((hd m).mp hm).2, fun j hj hjm => ?_⟩⟩
    have hjκ := hj.elim fun a ha => hG.1.output_mem_of_pairMember ha.1
    rcases hmin j ((hd j).mpr ⟨hjκ, hj⟩) with he | hmj
    · subst j
      balance [hκ.wellOrder.linear.irrefl]
    · balance [hκ.wellOrder.linear.irrefl m, hκ.wellOrder.linear.trans]
  case unique =>
    intro x _ n m hn hm
    obtain_dep ⟨hnκ, hnx, hn⟩ := hn
    obtain_dep ⟨hmκ, hmx, hm⟩ := hm
    rcases hκ.compare_eq_l hZF.1 hnκ hmκ with he | hnm | hmn
    · exact he
    · exact (hm n hnx hnm).elim
    · exact (hn m hmx hmn).elim
  refine ⟨g₀, fn, ?_⟩
  intro x y n e₁ e₂
  obtain ⟨_, hx⟩ := (edge x n).mp e₁
  obtain ⟨_, hy⟩ := (edge y n).mp e₂
  obtain_dep ⟨a, ha, hax⟩ := hx.2.1
  obtain_dep ⟨b, hb, hby⟩ := hy.2.1
  have he := hG.2 a b n ha hb
  subst b
  balance [hF.1.2]

end YesMetaZFC.SetTheory
