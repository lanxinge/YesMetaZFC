import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Density
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Ideal

/-! # 两份标签给出有限并的密度估计 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open SetTheory.Ideal

variable (I : kpair_convention_l.Interpretation M)

/-- 若 A 的大小不超过 B，把 A、B 的两份副本分别送到 B 的两个不同标签。
输出顺序为 (B 的元素, (原测试因子, 标签))。 -/
set_predicate Dz_pack_d / dz_pack_m (A B f a b p q) in M using I :=
  ⟪∃ i k y v c, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, k) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, y, v) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(v, k, c) ∧
    ((i ∈ A ∧ Formula.satisfies_orderedPairMem_iff(i, y, f) ∧ Formula.satisfies_extensionalEq_iff_eq(c, a)) ∨
    (i ∈ B ∧ Formula.satisfies_extensionalEq_iff_eq(i, y) ∧ Formula.satisfies_extensionalEq_iff_eq(c, b)))⟫

variable (Z : M.Models ZFC) {ω A B : M.Domain}
include Z

private theorem pack_l {U P K D W V a b n} (u : M.IsUnionOfTwo U A B)
    (le : M.CardinalLessOrEqual I A B) (source : M.IsCartesianProduct I P U K)
    (ha : M.mem a D) (hb : M.mem b D) (ne : a ≠ b)
    (tag : M.IsCartesianProduct I W K D) (target : M.IsCartesianProduct I V B W)
    (bound : M.CardinalLessOrEqual I V n) : M.CardinalLessOrEqual I P n := by
  have z := ZFC.models_zf_l Z
  obtain ⟨f, g⟩ := le
  letₛ R := ⟪p, q ∈ (P ∪ V as T) | Dz_pack_d(A, B, f, a, b, p, q)⟫ using I with hR, rel
  have total (p) (m : M.mem p P) : ∃ q, M.mem q V ∧ Dz_pack_d I A B f a b p q := by
    obtain ⟨i, hi, k, hk, code⟩ := (source p).mp m
    have mk (y c) (ym : M.mem y B) (cm : M.mem c D)
        (edge : (M.mem i A ∧ M.PairMember I i y f ∧ c = a) ∨ (M.mem i B ∧ i = y ∧ c = b)) :
        ∃ q, M.mem q V ∧ Dz_pack_d I A B f a b p q := by
      obtain ⟨v, cv⟩ := I.total k c
      obtain ⟨q, cq⟩ := I.total y v
      exact ⟨q, (target q).mpr ⟨y, ym, v, (tag v).mpr ⟨k, hk, c, cm, cv⟩, cq⟩,
        i, k, y, v, c, code, cq, cv, edge⟩
    rcases (u i).mp hi with h | h
    · obtain ⟨y, w, e⟩ := g.1.2.2 i h
      exact mk y a w ha (Or.inl ⟨h, e, rfl⟩)
    · exact mk i b h hb (Or.inr ⟨h, rfl, rfl⟩)
  obtain ⟨F, fn, h⟩ := pick_l Z hT rel total
  have inj : M.IsSetInjective I F := by
    intro p p' q m m'
    obtain ⟨i, k, y, v, c, cp, cq, cv, left⟩ := h p q m
    obtain ⟨i', k', y', v', c', cp', cq', cv', right⟩ := h p' q m'
    obtain ⟨rfl, rfl⟩ := I.injective cq cq'
    obtain ⟨rfl, rfl⟩ := I.injective cv cv'
    have eq : i = i' := by
      rcases left with ⟨_, e, t⟩ | ⟨_, e, t⟩ <;> rcases right with ⟨_, e', t'⟩ | ⟨_, e', t'⟩
      · exact g.2 i i' y e e'
      · exact (ne (t.symm.trans t')).elim
      · exact (ne (t'.symm.trans t)).elim
      · exact e.trans e'.symm
    subst i'
    exact I.unique cp cp'
  obtain ⟨G, hG⟩ := bound
  exact ZF.exists_compositionInjection z I (first := F) (middle := V) ⟨fn, inj⟩ hG

theoremₛ density_union_l (o : M.IsOmega ω) {U}
    (h : Dz_zero_d I ω A) (g : Dz_zero_d I ω B) (u : M.IsUnionOfTwo U A B) :
    Dz_zero_d I ω U := by
  have z := ZFC.models_zf_l Z
  have ord := o.isOrdinal (ZF.modelsKP z)
  refine ⟨fun x m => ((u x).mp m).elim (h.1 x) (g.1 x), ?_⟩
  intro k hk
  obtain ⟨D, a, b, t, ha, hb, ne⟩ := two_l I z o
  letₛ W := ⟪k × D⟫ using I
  have f := ZF.finite_product_l I z o
    (show Finite_d I ω k from ⟨k, hk, ZF.exists_inclusionInjection z I (sub_refl_l _)⟩) t hW
  obtain ⟨i, hi, v⟩ := density_test_l I z h f
  obtain ⟨j, hj, w⟩ := density_test_l I z g f
  obtain ⟨m, hm, im, jm⟩ := max_l ord hi hj
  refine ⟨m, hm, ?_⟩
  intro n hn e X P sub pr
  letₛ L := ⟪x ∈ A | x ∈ n⟫
  letₛ R := ⟪x ∈ B | x ∈ n⟫
  have l : L ⊑ n := fun x a => ((hL x).mp a).2
  have r : R ⊑ n := fun x a => ((hR x).mp a).2
  have union : M.IsUnionOfTwo X L R := by
    intro x
    rw [sub, u, hL, hR]
    exact or_and_right
  rcases ZF.bounded_compare_l I z (ord.mem hn) (ZF.exists_inclusionInjection z I l)
    (ZF.exists_inclusionInjection z I r) with lr | rl
  · letₛ V := ⟪R × W⟫ using I
    exact pack_l I Z union lr pr ha hb ne hW hV
      (w n hn (sub_trans_l jm e) R V (fun x a => ((hR x).mp a).1) r hV)
  · letₛ V := ⟪L × W⟫ using I
    have symm : M.IsUnionOfTwo X R L := fun x => (union x).trans or_comm
    exact pack_l I Z symm rl pr ha hb ne hW hV
      (v n hn (sub_trans_l im e) L V (fun x a => ((hL x).mp a).1) l hV)

theoremₛ density_ideal_l (o : M.IsOmega ω) {J} (a : Dz_ideal_d I ω J) :
    Id_ideal_d ω J ∧ Id_nonprincipal_d ω J := by
  have z := ZFC.models_zf_l Z
  obtain ⟨e, empty, _⟩ := o.1.1
  have fin := ZF.finite_empty_l I z o empty
  have ideal : Id_ideal_d ω J := by
    refine ⟨⟨fun A m => ((a A).mp m).1,
      ⟨e, empty, (a e).mpr (finite_zero_l I z o (fun x m => (empty x m).elim) fin)⟩,
      fun A B m sub => (a B).mpr (density_mono_l I z ((a A).mp m) sub), ?_⟩,
      fun h => density_proper_l I o Z ((a ω).mp h)⟩
    intro A B h g
    letₛ U := ⟪A ∪ B⟫
    exact ⟨U, (a U).mpr (density_union_l I Z o ((a A).mp h) ((a B).mp g) hU), hU⟩
  exact ⟨ideal, (contains_finite_iff_l I z o ideal).mpr fun X sub t =>
    (a X).mpr (finite_zero_l I z o sub t)⟩

end YesMetaZFC.Model.Forcing.Internal.Laver
