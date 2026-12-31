import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Prefix
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 用内部选择和可数上界统一坐标测试 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable {I : kpair_convention_l.Interpretation M} {ω J F B : M.Domain}
variable {X Y W R : M.Domain} {P : M.Domain → M.Domain → Prop}

/-- 传入实际的分离表，避免对外部谓词使用模型选择。 -/
theoremₛ pick_l (Z : M.Models ZFC)
    (w : ∀ x, M.mem x W ↔ M.mem x X ∨ M.mem x Y)
    (graph : ∀ x y, M.PairMember I x y R ↔ M.mem x W ∧ M.mem y W ∧ P x y)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ P x y) :
    ∃ f, M.IsSetFunctionFromTo I f X Y ∧ ∀ x y, M.PairMember I x y f → P x y := by
  have rel (x) (m : M.mem x X) : ∃ y, M.mem y Y ∧ M.PairMember I x y R := by
    obtain ⟨y, n, p⟩ := total x m
    exact ⟨y, n, (graph x y).mpr ⟨(w x).mpr (Or.inl m), (w y).mpr (Or.inr n), p⟩⟩
  obtain ⟨f, h, g⟩ := ZFC.uniformize_l I Z rel
  exact ⟨f, h, fun x y a => ((graph x y).mp (g x y a)).2.2⟩

theoremₛ count_subset_l (Z : M.Models ZF) {A D : M.Domain} (h : A ⊑ D)
    (d : M.CardinalLessOrEqual I D ω) : M.CardinalLessOrEqual I A ω := by
  obtain ⟨f, g⟩ := d
  letₛ t := ⟪A ↪ D⟫ using I via h
  exact ZF.exists_compositionInjection Z I ht g

variable (K : kpair_convention_l.Interpretation M) in
/-- 每批测试是坐标的一个子集。任意地面可数多批均可放进一批内。
同一条件适用于正则不可数序数的真前缀和任意地面集合的可数子集。 -/
set_predicate Lc_batches_d / lc_batches_m (ω A) in M using K :=
  ⟪∀ V, V ⊆ A → Formula.satisfies_cardinalLessOrEqual_iff(V, ω) →
    ∃ b ∈ A, ∀ a ∈ V, a ⊆ b⟫

theoremₛ regular_batches_l (z : M.Models ZF) {κ} (reg : M.IsRegularCardinal I κ)
    (less : M.mem ω κ) : Lc_batches_d I ω κ := by
  intro V sub c
  obtain ⟨b, hb, d⟩ := (ZF.small_subset_bounded_l I z reg sub less c).2.2
  refine ⟨b, hb, ?_⟩
  intro a m
  rcases d a m with eq | l
  · subst b; exact sub_refl_l _
  · exact (reg.isLimitOrdinal.1.mem hb).transitive a l

theoremₛ Lc_batches_d.two_l {A a b} (h : Lc_batches_d I ω A) (z : M.Models ZF)
    (o : M.IsOmega ω) (ha : M.mem a A) (hb : M.mem b A) :
    ∃ c, M.mem c A ∧ a ⊑ c ∧ b ⊑ c := by
  letₛ V := ⟪{a, b}⟫
  letₛ S := ⟪{a}⟫
  obtain ⟨e, n, _⟩ := o.1.1
  have sf := ZF.finite_insert_l I z o (ZF.finite_empty_l I z o n) (a := a) (Y := S)
    (fun x => (hS x).trans (or_iff_right (n x)).symm)
  have vf := ZF.finite_insert_l I z o sf (a := b) (Y := V)
    (fun x => (hV x).trans (or_congr (hS x).symm Iff.rfl))
  have sub : V ⊑ A := by
    intro x m
    rcases (hV x).mp m with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨c, mc, d⟩ := h V sub (ZF.finite_countable_l I z o vf)
  exact ⟨c, mc, d a ((hV a).mpr (Or.inl rfl)), d b ((hV b).mpr (Or.inr rfl))⟩

theoremₛ Lc_batches_d.some_l {A} (h : Lc_batches_d I ω A) (z : M.Models ZF)
    (o : M.IsOmega ω) : ∃ a, M.mem a A := by
  obtain ⟨e, n, _⟩ := o.1.1
  obtain ⟨a, m, _⟩ := h e (fun i hi => (n i hi).elim)
    (ZF.finite_countable_l I z o (ZF.finite_empty_l I z o n))
  exact ⟨a, m⟩

theoremₛ bound_l (Z : M.Models ZFC) {κ : M.Domain} (batch : Lc_batches_d I ω κ)
    (count : M.CardinalLessOrEqual I X ω)
    (w : ∀ x, M.mem x W ↔ M.mem x X ∨ M.mem x κ)
    (graph : ∀ x y, M.PairMember I x y R ↔ M.mem x W ∧ M.mem y W ∧ P x y)
    (total : ∀ x, M.mem x X → ∃ a, M.mem a κ ∧ P x a)
    (up : ∀ x, M.mem x X → ∀ a b, M.mem a κ → M.mem b κ → a ⊑ b → P x a → P x b) :
    ∃ a, M.mem a κ ∧ ∀ x, M.mem x X → P x a := by
  have z := ZFC.models_zf_l Z
  obtain ⟨f, h, g⟩ := pick_l Z w graph total
  letₛ V := ⟪ranₛ(f)⟫ using I via h
  have sub : V ⊑ κ := by
    intro y m
    obtain ⟨x, e⟩ := (hV y).mp m
    exact h.output_mem_of_pairMember e
  have onto : M.IsSetSurjectiveOnto I f X V := by
    intro y m
    obtain ⟨x, e⟩ := (hV y).mp m
    exact ⟨x, h.input_mem_of_pairMember e, e⟩
  have fn : M.IsSetFunctionFromTo I f X V := by
    refine ⟨h.1, h.2.1, ?_⟩
    intro x hx
    obtain ⟨y, _, e⟩ := h.2.2 x hx
    exact ⟨y, (hV y).mpr ⟨x, e⟩, e⟩
  obtain ⟨u, hu⟩ := ZFC.surjection_bound_l I Z fn onto
  obtain ⟨t, ht⟩ := count
  obtain ⟨b, hb, d⟩ := batch V sub (ZF.exists_compositionInjection z I hu ht)
  refine ⟨b, hb, ?_⟩
  intro x hx
  obtain ⟨a, ha, e⟩ := h.2.2 x hx
  exact up x hx a b ha hb (d a ((hV a).mpr ⟨x, e⟩)) (g x a e)

theoremₛ max_l {κ a b : M.Domain} (o : M.IsOrdinal κ) (ha : M.mem a κ) (hb : M.mem b κ) :
    ∃ c, M.mem c κ ∧ a ⊑ c ∧ b ⊑ c := by
  rcases ord_cases_l o ha hb with h | h
  · exact ⟨b, hb, h, sub_refl_l _⟩
  · exact ⟨a, ha, sub_refl_l _, (o.mem ha).transitive b h⟩

namespace Site
variable (L : Site I ω J F B)
include L

theoremₛ count_l : M.CardinalLessOrEqual I F ω := by
  have z := L.zf
  letₛ t := ⟪idₛ(ω)⟫ using I
  exact ZF.countable_fseq_l I z L.nat ⟨t, ht.1⟩ L.seq

theoremₛ count_nat_l : M.CardinalLessOrEqual I ω ω := by
  have z := L.zf
  letₛ t := ⟪idₛ(ω)⟫ using I
  exact ⟨t, ht.1⟩

end Site

end YesMetaZFC.Model.Forcing.Internal.Laver
