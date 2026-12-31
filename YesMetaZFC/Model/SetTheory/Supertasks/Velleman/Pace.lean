import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Runs

/-! # 无限慢的时间表与任意小的连续填充段 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

/-- r(t) 是前 t 次读取中已经过的目标时隙数。 -/
structure Pace_l (b r : Plan) : Prop where
  start : r 0 = 0
  step : ∀ n, r (n+1) = r n ∨ r (n+1) = r n+1
  escape : Escapes_l r
  room : ∀ n, 2*r (n+1)+1 ≤ b (n+1)

defₛ Slot_l (r : Plan) (i : Nat) := r (i+1) = r i+1

variable {b r h σ f : Plan} {m n i j k : Nat}

theoremₛ Pace_l.le_l (u : Pace_l b r) (l : i ≤ j) : r i ≤ r j := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step a _ ih => change r i ≤ r (a+1); rcases u.step a with e|e <;> omega

theoremₛ Pace_l.slot_l (u : Pace_l b r) (k : Nat) : ∃ i, Slot_l r i ∧ r i = k := by
  obtain ⟨s,a⟩ := u.escape (k+1)
  obtain ⟨n,_,l,v⟩ := Arrival.first_l (P := fun t => k+1 ≤ r t) (a s (Nat.le_refl _))
  cases n with
  | zero => rw [u.start] at l; omega
  | succ n =>
    have small := v n (Nat.lt_succ_self _)
    unfold Slot_l
    have step := u.step n
    exact ⟨n,by omega,by omega⟩

theoremₛ pace_l (room : ∀ t, 1 ≤ b (t+1)) (esc : Escapes_l b) :
    ∃ r, Pace_l b r := by
  let ok t k := ∀ n, t < n → 2*(k+1)+1 ≤ b n
  let r : Plan := Nat.rec 0 fun t k => if ok t k then k+1 else k
  have recu t : r (t+1) = if ok t (r t) then r t+1 else r t := rfl
  refine ⟨r,rfl,?_,?_,?_⟩
  · intro n
    rw [recu]
    split <;> simp
  · intro k
    induction k with
    | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨s,u⟩ := ih
      obtain ⟨a,v⟩ := esc (2*(k+1)+1)
      refine ⟨s+a+1,fun t l => ?_⟩
      cases t with
      | zero => omega
      | succ t =>
        have low := u t (by omega)
        rw [recu]
        split
        · omega
        · next no =>
          exact Nat.lt_of_le_of_ne low fun e => no fun n g => by
            rw [← e]
            exact v n (by omega)
  · have past : ∀ t q, t ≤ q → 2*r t+1 ≤ b (q+1) := by
      intro t
      induction t with
      | zero => exact fun q _ => room q
      | succ t step =>
        intro q l
        rw [recu t]
        split
        · next yes => exact yes _ (by omega)
        exact step _ (by omega)
    intro n
    rw [recu]
    split
    · next yes => exact yes _ (Nat.lt_succ_self _)
    exact past n n (Nat.le_refl _)

/-- 固定时表之后再选填充下标。cut t 可以是任意要求的最早位置。
不经过目标时隙的两步读取在原序中相邻。 -/
structure Padding_l (r σ cut h : Plan) : Prop where
  strict : Strict_l h
  far : ∀ t, cut t ≤ h t
  clear : ∀ i t, i < r (t+1) → σ i < h t
  next : ∀ t, ¬ Slot_l r (t+1) → h (t+1) = h t+1

def major_l (d : Plan) : Plan
  | 0 => 0
  | k+1 => major_l d k + d k + 1

theoremₛ major_mono_l (d : Plan) (l : i ≤ j) : major_l d i ≤ major_l d j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [major_l]; omega

theoremₛ major_above_l (d : Plan) (l : i < j) : d i < major_l d j := by
  have u := major_mono_l d (show i+1 ≤ j from l)
  rw [major_l] at u
  omega

theoremₛ Pace_l.padding_l (u : Pace_l b r) (σ cut : Plan) :
    ∃ h, Padding_l r σ cut h := by
  obtain ⟨s,w⟩ := Classical.axiomOfChoice u.escape
  let d k := major_l cut (s (k+1)) + major_l σ k
  let h t := major_l d (r (t+1)+1)+t
  have large t : d (r (t+1)) < h t :=
    Nat.lt_of_lt_of_le (major_above_l d (Nat.lt_succ_self _)) (Nat.le_add_right _ _)
  refine ⟨h,?_,?_,?_,?_⟩
  · intro i j l
    have a := major_mono_l d (Nat.succ_le_succ (u.le_l (Nat.succ_le_succ (Nat.le_of_lt l))))
    unfold h
    exact Nat.add_lt_add_of_le_of_lt a l
  · intro t
    have e : t < s (r (t+1)+1) := Nat.lt_of_not_ge fun l =>
      Nat.not_succ_le_self _ (w _ _ (Nat.le_succ_of_le l))
    have p := large t
    unfold d at p
    have g := major_above_l cut e
    omega
  · intro i t l
    have a := large t
    unfold d at a
    have g := major_above_l σ l
    omega
  · intro t no
    have a := Or.resolve_right (u.step (t+1)) no
    unfold h
    rw [a,Nat.add_succ]

end YesMetaZFC.SetTheory.Supertasks.Velleman
