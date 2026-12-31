import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Readout

/-! # 已取集的区间分量上界传到两份副本的内部边界 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Switch_l (P : Bits) (i : Nat) := ¬ (P i ↔ P (i+1))
noncomputable def changes_l (P : Bits) (n : Nat) := tally_l (Switch_l P) n

/-- 每个有限已读集至多有固定有限个区间分量，等价地，其相邻跳变数一致有界。 -/
defₛ Bounded_l (f : Plan) := ∃ K, ∀ t n, changes_l (Gone_l f t) n ≤ K

variable {C : Clock} {a U : Path} {p q f : Plan} {P : Bits} {i j k : Nat}

theoremₛ changes_le_l (P : Bits) (h : i ≤ j) : changes_l P i ≤ changes_l P j :=
  tally_bound_l _ h

theoremₛ same_of_count_l (h : i ≤ j) (u : changes_l P j ≤ changes_l P i) :
    P i ↔ P j := by
  induction h with
  | refl => exact Iff.rfl
  | @step j v ih =>
    have small := changes_le_l P v
    have s := changes_le_l P (Nat.le_succ j)
    refine (ih (Nat.le_trans s u)).trans (Classical.byContradiction fun e => ?_)
    have l : changes_l P j < changes_l P (j+1) :=
      tally_lt_l (P := Switch_l P) e (Nat.lt_succ_self j)
    exact Nat.not_lt_of_ge (Nat.le_trans u small) l

theoremₛ Strict_l.changes_l (h : Strict_l p) (P : Bits) (n : Nat) :
    Velleman.changes_l (P ∘ p) n ≤ Velleman.changes_l P (p n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have l : p n ≤ p (n+1) := Nat.le_of_lt (h _ _ (Nat.lt_succ_self n))
    change Velleman.changes_l (P ∘ p) n + (if Switch_l (P ∘ p) n then 1 else 0)
      ≤ Velleman.changes_l P (p (n+1))
    split
    · next e =>
      exact Nat.lt_of_le_of_lt ih (Nat.lt_of_not_ge (fun q => e (same_of_count_l (P := P) (i := p n) (j := p (n+1)) l q)))
    · exact Nat.le_trans ih (changes_le_l _ l)

theoremₛ Times_l.limited_l (h : Times_l C f p q) (pair : Pairing_l p q)
    (inj : Function.Injective f) (limit : Bounded_l f) : Limited_l C := by
  obtain ⟨K,w⟩ := limit
  refine ⟨K+K,fun t a b => ?_⟩
  have slot i : Gone_l f t (f i) ↔ i < t :=
    ⟨fun ⟨j,l,e⟩ => inj e ▸ l,fun l => ⟨i,l,rfl⟩⟩
  let X := Gone_l f t
  have e i (v : Edge_l C t i) : Switch_l (X ∘ p) i ∨ Switch_l (X ∘ q) i := by
    have u i : X (p i) ↔ C.u i < t := by rw [← h.one]; exact slot _
    have g i : X (q i) ↔ C.v i < t := by rw [← h.two]; exact slot _
    by_cases l : Switch_l (X ∘ p) i
    · exact Or.inl l
    refine Or.inr (fun r => v ⟨?_,?_⟩)
    · exact (u i).symm.trans ((Classical.byContradiction l).trans (u (i+1)))
    · exact (g i).symm.trans (r.trans (g (i+1)))
  have count := tally_cover_l e (b-1)
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans count
    (Nat.add_le_add (Nat.le_trans (pair.up.changes_l X _) (w t _))
      (Nat.le_trans (pair.down.changes_l X _) (w t _))))

theoremₛ only_zero_l (rough : Rough_l U) (pair : Pairing_l p q)
    (copy : Copy_l U a p q) (perm : Hotel.Full_l f) (bounded : Bounded_l f)
    (cauchy : Cauchy_l (Arrival.total_l (a ∘ f))) :
    Vanish_l (Arrival.total_l (a ∘ f)) := by
  obtain ⟨C,h⟩ := clock_l pair perm
  exact zero_l rough (h.limited_l pair perm.1 bounded) (reads_l h pair copy perm.1) cauchy

end YesMetaZFC.SetTheory.Supertasks.Velleman
