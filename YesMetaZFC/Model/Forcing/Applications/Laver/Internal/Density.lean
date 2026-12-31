import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Choice
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 渐近密度零的内部有限计数判据 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

/-- 对每个内部 k，最终 |(A ∩ n) × k| ≤ |n | 。等价于比例最终不超过任意正整数倒数。
采用整数的不等式，不在地面模型外计算极限。 -/
set_predicate Dz_zero_d / dz_zero_m (ω A) in M using I :=
  ⟪A ⊆ ω ∧ ∀ k ∈ ω, ∃ m ∈ ω, ∀ n ∈ ω, m ⊆ n →
    ∀ U P, (∀ x, x ∈ U ↔ x ∈ A ∧ x ∈ n) →
      Formula.satisfies_isCartesianProduct_iff(P, U, k) → Formula.satisfies_cardinalLessOrEqual_iff(P, n)⟫

set_predicate Dz_ideal_d / dz_ideal_m (ω J) in M using I :=
  ⟪∀ A, A ∈ J ↔ Dz_zero_d(ω, A)⟫

variable (z : M.Models ZF) {ω A : M.Domain} (o : M.IsOmega ω)
include z

theoremₛ density_exists_l (ω : M.Domain) : ∃ J, Dz_ideal_d I ω J := by
  letₛ J := ⟪A ∈ 𝒫(ω) | Dz_zero_d(ω, A)⟫ using I
  exact ⟨J, fun A => (hJ A).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩⟩

/-- 测试因子也可以换为任意内部有限集；子集 U 只要落在 A ∩ n 中即可。 -/
theoremₛ density_test_l (d : Dz_zero_d I ω A) {K}
    (h : Finite_d I ω K) : ∃ m, M.mem m ω ∧ ∀ n, M.mem n ω → m ⊑ n →
      ∀ U P, U ⊑ A → U ⊑ n → M.IsCartesianProduct I P U K → M.CardinalLessOrEqual I P n := by
  obtain ⟨k, hk, f, nf⟩ := h
  obtain ⟨m, hm, v⟩ := d.2 k hk
  refine ⟨m, hm, ?_⟩
  intro n hn e U P u t prod
  letₛ W := ⟪x ∈ A | x ∈ n⟫
  letₛ T := ⟪W × k⟫ using I
  obtain ⟨g, ng⟩ := ZF.exists_inclusionInjection z I (source := U) (target := W)
    (fun x a => (hW x).mpr ⟨u x a, t x a⟩)
  obtain ⟨i, ni⟩ := ZF.exists_cartesianProductInjection z I prod hT ng nf
  obtain ⟨j, nj⟩ := v n hn e W T hW hT
  exact ZF.exists_compositionInjection z I ni nj

theoremₛ density_mono_l {S} (d : Dz_zero_d I ω A) (sub : S ⊑ A) : Dz_zero_d I ω S := by
  refine ⟨sub_trans_l sub d.1, ?_⟩
  intro k hk
  have fin : Finite_d I ω k := ⟨k, hk, ZF.exists_inclusionInjection z I (sub_refl_l _)⟩
  obtain ⟨m, hm, t⟩ := density_test_l I z d fin
  refine ⟨m, hm, ?_⟩
  intro n hn e U P g prod
  exact t n hn e U P (fun x h => sub x ((g x).mp h).1) (fun x h => ((g x).mp h).2) prod

include o

theoremₛ finite_zero_l (sub : A ⊑ ω) (fin : Finite_d I ω A) : Dz_zero_d I ω A := by
  refine ⟨sub, ?_⟩
  intro k hk
  letₛ P := ⟪A × k⟫ using I
  have fk : Finite_d I ω k := ⟨k, hk, ZF.exists_inclusionInjection z I (sub_refl_l _)⟩
  obtain ⟨m, hm, f, nf⟩ := ZF.finite_product_l I z o fin fk hP
  refine ⟨m, hm, ?_⟩
  intro n _ le U Q e g
  have sub' : Q ⊑ P := by
    intro t h
    obtain ⟨x, hx, i, hi, c⟩ := (g t).mp h
    exact (hP t).mpr ⟨x, ((e x).mp hx).1, i, hi, c⟩
  obtain ⟨a, h⟩ := ZF.exists_inclusionInjection z I sub'
  obtain ⟨b, j⟩ := ZF.exists_inclusionInjection z I le
  obtain ⟨d, v⟩ := ZF.exists_compositionInjection z I h nf
  exact ZF.exists_compositionInjection z I v j

/-- 内部两点标签集。 -/
theoremₛ two_l : ∃ D a b, Finite_d I ω D ∧ M.mem a D ∧ M.mem b D ∧ a ≠ b := by
  obtain ⟨a, empty, h⟩ := o.1.1
  obtain ⟨b, s, m⟩ := o.1.2 _ h
  obtain ⟨D, t, u⟩ := o.1.2 _ m
  have ab := succ_mem_l s
  exact ⟨D, a, b, ⟨D, u, ZF.exists_inclusionInjection z I (sub_refl_l _)⟩, succ_sub_l t a ab,
    succ_mem_l t, fun e => empty a (e.symm ▸ ab)⟩

omit z in
/-- 正的 n 不能放下 n 的两份互不相交的副本。 -/
theoremₛ density_proper_l (Z : M.Models ZFC) : ¬ Dz_zero_d I ω ω := by
  have z := ZFC.models_zf_l Z
  intro d
  obtain ⟨D, a, b, fin, ha, hb, ne⟩ := two_l I z o
  obtain ⟨m, hm, test⟩ := density_test_l I z d fin
  obtain ⟨n, s, hn⟩ := o.1.2 _ hm
  obtain ⟨j, t, hj⟩ := o.1.2 _ hn
  letₛ P := ⟪n × D⟫ using I
  obtain ⟨f, u⟩ := test n hn (succ_sub_l s) n P
    ((o.isOrdinal (ZF.modelsKP z)).transitive _ hn) (sub_refl_l _) hP
  letₛ G := ⟪i, v ∈ (j ∪ P as W) | (i ∈ n ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(v, i, a)) ∨
    (i = n ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(v, m, b))⟫ using I with hG, g
  have total (i) (h : M.mem i j) : ∃ v, M.mem v P ∧ M.PairMember I i v G := by
    rcases (t i).mp h with l | eq
    · obtain ⟨v, c⟩ := I.total i a
      have y := (hP v).mpr ⟨i, l, a, ha, c⟩
      exact ⟨v, y, (g _ _).mpr ⟨(hW _).mpr (Or.inl h), (hW _).mpr (Or.inr y), Or.inl ⟨l, c⟩⟩⟩
    · obtain ⟨v, c⟩ := I.total m b
      have y := (hP v).mpr ⟨m, succ_mem_l s, b, hb, c⟩
      exact ⟨v, y, (g _ _).mpr ⟨(hW _).mpr (Or.inl h), (hW _).mpr (Or.inr y),
        Or.inr ⟨z.1.eq_of_same_members _ _ eq, c⟩⟩⟩
  obtain ⟨H, h, r⟩ := ZFC.uniformize_l I Z total
  have inj : M.IsSetInjective I H := by
    intro i j' v p q
    have x := ((g _ _).mp (r _ _ p)).2.2
    have y := ((g _ _).mp (r _ _ q)).2.2
    rcases x with ⟨_, c⟩ | ⟨e, c⟩ <;> rcases y with ⟨_, d⟩ | ⟨e', d⟩
    · exact (I.injective c d).1
    · exact (ne (I.injective c d).2).elim
    · exact (ne (I.injective d c).2).elim
    · exact e.trans e'.symm
  exact ZF.finite_ordinal_not_le_l I z o j hj n (succ_mem_l t)
    (ZF.exists_compositionInjection z I (first := H) (middle := P) ⟨h, inj⟩ u)

end YesMetaZFC.Model.Forcing.Internal.Laver
