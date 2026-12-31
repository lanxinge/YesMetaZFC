import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.SortFirst

/-! # 按各列的已读项数计算交错读取的部分和 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel Arrival Lean.Grind
universe u

defₛ FrontAt_l (p : Plan) (i t : Nat) := ∀ n, p n < t ↔ n < i

variable {p q r s f : Plan} {t i j n : Nat}

theoremₛ Strict_l.cursor_l (l : Strict_l p) (t : Nat) : ∃ i, FrontAt_l p i t := by
  obtain ⟨i,_,e,g⟩ := Arrival.first_l (P := fun n => t ≤ p n) (l.high_l t)
  exact ⟨i,fun n => ⟨fun a => Nat.lt_of_not_ge fun h =>
    Nat.not_lt_of_ge (Nat.le_trans e (by
      rcases Nat.eq_or_lt_of_le h with rfl|u
      · exact Nat.le_refl _
      exact Nat.le_of_lt (l _ _ u))) a,fun w => Nat.lt_of_not_ge (g n w)⟩⟩

theoremₛ FrontAt_l.after_l (u : FrontAt_l p i t) (n : Nat) (l : p n < t) : n < i :=
  (u n).mp l

theoremₛ front_step_l (a : FrontAt_l p i (t+1)) (e : p n = t) (l : Strict_l p) :
    i = n+1 ∧ FrontAt_l p n t := by
  have low : n < i := (a n).mp (by omega)
  have high : n+1 ≥ i := Nat.le_of_not_gt fun y => by
    have := (a (n+1)).mpr y
    have h : p n < p (n+1) := l _ _ (Nat.lt_succ_self _)
    omega
  refine ⟨Nat.le_antisymm high low,fun k => ?_⟩
  rw [← e]
  constructor
  · intro h
    rcases Nat.lt_trichotomy k n with r|r|r
    · exact r
    · subst n; omega
    have := l _ _ r
    omega
  exact l _ _

theoremₛ no_step_l (a : FrontAt_l p i (t+1)) (no : ∀ n, p n ≠ t) : FrontAt_l p i t := by
  intro k
  have := no k
  rw [← a k]
  omega

theoremₛ Pairing_l.sum_l (h : Pairing_l p q)
    {M : Type u} [IntModule M] (z x y : Nat → M)
    (one : ∀ n, z (p n) = x n) (two : ∀ n, z (q n) = -y n)
    (a : FrontAt_l p i t) (b : FrontAt_l q j t) :
    total_l z t = total_l x i - total_l y j := by
  induction t generalizing i j with
  | zero =>
    have l := a 0
    have r := b 0
    rw [show i = 0 by omega,show j = 0 by omega]
    simp only [total_l]
    grind
  | succ t ih =>
    obtain ⟨k,e|e⟩ := h.covers t
    · obtain ⟨rfl,c⟩ := front_step_l a e h.up
      have d := no_step_l b (fun n g => h.apart k n (e.trans g.symm))
      rw [total_l,ih c d,← e,one,total_l.eq_2 x]
      grind
    obtain ⟨rfl,d⟩ := front_step_l b e h.down
    have c := no_step_l a (fun n g => h.apart n k (g.trans e.symm))
    rw [total_l,ih c d,← e,two,total_l.eq_2 y]
    grind

/-- 从新位置 p,q 映到旧位置 r,s。 -/
theoremₛ Pairing_l.move_l (h : Pairing_l p q) (u : Pairing_l r s) :
    ∃ f, Full_l f ∧ (∀ i, f (p i) = r i) ∧ ∀ i, f (q i) = s i := by
  obtain ⟨g,w,a,b⟩ := h.zip_l
  exact ⟨sync_l r s ∘ g,⟨u.full_l.1.comp w.1,u.full_l.2.comp w.2⟩,fun i => by
    rw [Function.comp_apply,a,even_l],fun i => by rw [Function.comp_apply,b,odd_l]⟩

theoremₛ by_slot_l (inj : Function.Injective f)
    (one : ∀ i, f (p i) = r i) (two : ∀ i, f (q i) = s i)
    (a : FrontAt_l p i t) (b : FrontAt_l q j t) :
    (∀ n, Gone_l f t (r n) ↔ n < i) ∧ (∀ n, Gone_l f t (s n) ↔ n < j) := by
  have point (n : Nat) : Gone_l f t (f n) ↔ n < t :=
    ⟨fun ⟨m,l,e⟩ => inj e ▸ l,fun v => ⟨n,v,rfl⟩⟩
  exact ⟨fun n => by rw [← one,point,a],fun n => by rw [← two,point,b]⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
