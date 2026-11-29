import YesMetaZFC.SetTheory.Ord.Code.Pair
import YesMetaZFC.SetTheory.KP.Kuratowski
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 规范序数方块及其比较的有界检查

方块用双向有界配对覆盖刻画。比较的六个坐标全部界于原方块边长；
最大值是原坐标之一，因此这些界不删掉任何合法比较。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Oc_grid_d / oc_grid_m (t X) in M :=
  ⟪(∀ p ∈ X, ∃ a ∈ t, ∃ b ∈ t, kpair0_sat_l(p, a, b)) ∧
    (∀ a ∈ t, ∀ b ∈ t, ∃ p ∈ X, kpair0_sat_l(p, a, b))⟫

theorem oc_grid_delta_l {d} (t X : Term d) : Formula.IsDelta0 (oc_grid_m t X) :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

theorem oc_grid_read_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {t X : M.Domain} :
    Oc_grid_d t X ↔ M.IsCartesianProduct (kpair_interpretation_l M hE hP) X t t := by
  constructor
  · intro h p
    exact ⟨h.1 p,fun ⟨a,ha,b,hb,pair⟩ => by
      obtain ⟨q,hq,code⟩ := h.2 a ha b hb
      exact (kpair_unique_l M hE code pair) ▸ hq⟩
  · intro h
    refine ⟨fun p hp => (h p).mp hp,fun a ha b hb => ?_⟩
    obtain ⟨p,pair⟩ := (kpair_interpretation_l M hE hP).total a b
    exact ⟨p,(h p).mpr ⟨a,ha,b,hb,pair⟩,pair⟩

set_predicate Oc_less_d / oc_less_m (t p q) in M :=
  ⟪∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ d ∈ t, ∃ m ∈ t, ∃ n ∈ t,
    kpair0_sat_l(p, a, b) ∧ kpair0_sat_l(q, c, d) ∧
    Formula.satisfies_isOrdinalMaximum_iff(a, b, m) ∧ Formula.satisfies_isOrdinalMaximum_iff(c, d, n) ∧
    (m ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(m, n) ∧ (a ∈ c ∨ Formula.satisfies_extensionalEq_iff_eq(a, c) ∧ b ∈ d))⟫

theorem oc_less_delta_l {d} (t p q : Term d) : Formula.IsDelta0 (oc_less_m t p q) := by
  have max {n} (a b m : Term n) : (Formula.isOrdinalMaximum a b m).IsDelta0 :=
    .disj (.conj (.atom _ _ _) (.disj (.atom _ _ _) (.mem _ _))) (.conj (.atom _ _ _) (.mem _ _))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (max ..) (.conj (max ..)
      (.disj (.mem _ _) (.conj (.atom _ _ _) (.disj (.mem _ _) (.conj (.atom _ _ _) (.mem _ _))))))))))))))

theorem oc_less_read_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {t X p q : M.Domain}
    (grid : Oc_grid_d t X) (hp : M.mem p X) (hq : M.mem q X) :
    Oc_less_d t p q ↔ M.CanonicalOrdinalPairLess (kpair_interpretation_l M hE hP) p q := by
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,m,_,n,_,pa,qb,am,bn,lt⟩
    exact ⟨a,b,c,d,m,n,pa,qb,am,bn,lt⟩
  · rintro ⟨a,b,c,d,m,n,pa,qb,am,bn,lt⟩
    obtain ⟨a',ha,b',hb,pa'⟩ := grid.1 p hp
    obtain ⟨c',hc,d',hd,qb'⟩ := grid.1 q hq
    obtain ⟨ea,eb⟩ := kpair_injective_l M pa' pa
    obtain ⟨ec,ed⟩ := kpair_injective_l M qb' qb
    subst a' b' c' d'
    exact ⟨a,ha,b,hb,c,hc,d,hd,m,am.mem ha hb,n,bn.mem hc hd,pa,qb,am,bn,lt⟩

end YesMetaZFC.SetTheory
