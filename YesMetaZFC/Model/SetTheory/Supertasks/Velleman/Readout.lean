import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Pairing

/-! # 普通重排的有限部分和恰好是配对时钟的读数 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival

structure Times_l (C : Clock) (f p q : Plan) : Prop where
  one : ∀ i, f (C.u i) = p i
  two : ∀ i, f (C.v i) = q i

variable {C : Clock} {f p q : Plan} {U a : Path} {n t i : Nat}

theoremₛ clock_l (pair : Pairing_l p q) (perm : Hotel.Full_l f) :
    ∃ C, Times_l C f p q := by
  obtain ⟨g,h⟩ := Classical.axiomOfChoice perm.2
  have eq i j (l : g i = g j) : i = j := (h i).symm.trans ((congrArg f l).trans (h j))
  have dis i j : g (p i) = g (p j) ∨ g (p i) = g (q j) ∨
      g (q i) = g (p j) ∨ g (q i) = g (q j) → i = j := by
    rintro (x|x|x|x)
    · exact pair.up.injective_l (eq _ _ x)
    · exact (pair.apart _ _ (eq _ _ x)).elim
    · exact (pair.apart _ _ (eq _ _ x).symm).elim
    exact pair.down.injective_l (eq _ _ x)
  exact ⟨⟨g ∘ p,g ∘ q,dis⟩,fun _ => h _,fun _ => h _⟩

theoremₛ Times_l.solo_l (h : Times_l C f p q) (u : Pairing_l p q) (i : Nat) :
    C.u i ≠ C.v i := fun e =>
  u.apart i i ((h.one _).symm.trans ((congrArg f e).trans (h.two _)))

theoremₛ Times_l.event_l (h : Times_l C f p q) (u : Pairing_l p q)
    (inj : Function.Injective f) (t : Nat) : ∃ i, Event_l C t i ∧ i ≤ f t := by
  obtain ⟨i,e|e⟩ := u.covers (f t)
  · exact ⟨i,Or.inl (inj ((h.one i).trans e)),(e ▸ u.up.high_l i)⟩
  exact ⟨i,Or.inr (inj ((h.two i).trans e)),(e ▸ u.down.high_l i)⟩

theoremₛ Times_l.add_l (h : Times_l C f p q) (pair : Pairing_l p q)
    (copy : Copy_l U a p q) (event : Event_l C t i) (le : i < n) :
    value_l C U (t+1) n = value_l C U t n + a (f t) := by
  have u k : part_l C U (t+1) k = part_l C U t k + if k=i then a (f t) else 0 := by
    have splitTime : ∀ j, (t ≤ j ∧ j < t+1) ↔ j = t := fun _ => by omega
    have g := part_change_l C U (show t ≤ t+1 by omega) k
    simp only [new_l,splitTime] at g
    by_cases e : k = i
    · subst k
      have no := h.solo_l pair i
      rcases event with r|r
      · have w := h.one i
        rw [r] at w
        rw [w,copy.1,ite_eq_left (by rfl : i=i)]
        rw [ite_eq_left r,ite_eq_right (by omega : C.v i ≠ t)] at g
        grind
      · have w := h.two i
        rw [r] at w
        rw [w,copy.2,ite_eq_left (by rfl : i=i)]
        rw [ite_eq_right (by omega : C.u i ≠ t),ite_eq_left r] at g
        grind
    have y : C.u k ≠ t := fun x => e (Event_l.unique_l (Or.inl x) event)
    have z : C.v k ≠ t := fun x => e (Event_l.unique_l (Or.inr x) event)
    rw [ite_eq_right y,ite_eq_right z] at g
    rw [ite_eq_right e]
    grind
  have unit m : total_l (fun k => if k=i then a (f t) else 0) m =
      if i < m then a (f t) else 0 := by
    induction m with
    | zero => simp [total_l]
    | succ m ih => rw [total_l,ih]; split <;> split <;> split <;> first | omega | grind
  unfold value_l
  rw [total_eq_l (a := part_l C U (t+1)) (fun k _ => u k),total_add_l,unit,ite_eq_left le]

theoremₛ reads_l (h : Times_l C f p q) (pair : Pairing_l p q)
    (copy : Copy_l U a p q) (inj : Function.Injective f) :
    Reads_l C U (total_l (a ∘ f)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨0,fun n _ => ?_⟩
    have eq : ∀ i, i < n → part_l C U 0 i = 0 := by
      intro i _
      simp [part_l]; grind
    exact (total_eq_l (c := fun _ => 0) eq).trans (total_zero_l _)
  | succ t ih =>
    obtain ⟨i,v,r⟩ := h.event_l pair inj t
    obtain ⟨b,g⟩ := ih
    refine ⟨b+i+1,fun n l => ?_⟩
    rw [h.add_l pair copy v (by omega : i < n),g n (by omega)]
    rfl

end YesMetaZFC.SetTheory.Supertasks.Velleman
