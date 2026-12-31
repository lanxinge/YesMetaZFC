import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Extraction

/-! # 一次完整单侧读取所占的最短时间窗 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {C : Clock} {x y a m b i j s t p q : Nat}

private theorem extremes_l (f : Plan) (pos : x < y) :
    ∃ i j, In_l i x y ∧ In_l j x y ∧ ∀ z, In_l z x y → f i ≤ f z ∧ f z ≤ f j := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases v : x = y
    · subst y
      exact ⟨x,x,⟨Nat.le_refl _,Nat.lt_succ_self _⟩,⟨Nat.le_refl _,Nat.lt_succ_self _⟩,
        fun z u => by have e : z = x := by unfold In_l at u; omega
                      rw [e]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    obtain ⟨i,j,h,u,d⟩ := ih (by omega)
    let lo := if f y ≤ f i then y else i
    let hi := if f j ≤ f y then y else j
    have a : In_l lo x (y+1) := by unfold In_l lo at *; split <;> omega
    have b : In_l hi x (y+1) := by unfold In_l hi at *; split <;> omega
    refine ⟨lo,hi,a,b,fun z g => ?_⟩
    by_cases eq : z = y
    · subst z; unfold lo hi; split <;> split <;> omega
    have w := d z (by unfold In_l at *; omega)
    unfold lo hi
    split <;> split <;> omega

defₛ Span_l (C : Clock) (x y s t p q : Nat) :=
  s ≤ p ∧ p < q ∧ q ≤ t ∧ Alone_l C x y p q ∧
    ∀ m, m ≤ x → ∀ z, p ≤ z → z < q → ∀ i, i < m → Event_l C z i →
      0 < width_l C z x y

private theorem inside_l (C : Clock) (f : Plan) (h : f = C.u ∨ f = C.v)
    (l : In_l i x y) (r : In_l j x y) {z m n : Nat}
    (p : f i ≤ z) (q : z ≤ f j) (small : m ≤ x) (w : n < m)
    (event : Event_l C z n) : 0 < width_l C z x y := by
  have ne : f i ≠ z := by
    intro e
    have t : Event_l C z i := h.elim (fun a => Or.inl (a ▸ e)) (fun a => Or.inr (a ▸ e))
    have same := t.unique_l event
    unfold In_l at l
    omega
  apply Nat.zero_lt_of_ne_zero
  intro zero
  have a := flat_l zero i l.1 l.2
  have b := flat_l zero j r.1 r.2
  have e : f i < z ↔ f j < z := by
    rcases h with rfl|rfl
    · exact a.1.trans b.1.symm
    exact a.2.trans b.2.symm
  omega

theoremₛ Alone_l.span_l (h : Alone_l C x y s t) (l : x < y) :
    ∃ p q, Span_l C x y s t p q := by
  have main (f : Plan) (which : f = C.u ∨ f = C.v)
      (inRange : ∀ i, In_l i x y → In_l (f i) s t)
      (lift : ∀ p q, s ≤ p → q ≤ t → (∀ i, In_l i x y → In_l (f i) p q) →
        Alone_l C x y p q) :
      ∃ p q, Span_l C x y s t p q := by
    obtain ⟨i,j,a,b,d⟩ := extremes_l f l
    have start := (inRange i a).1
    have stop := (inRange j b).2
    refine ⟨f i,f j+1,start,Nat.lt_succ_of_le (d j b).1,stop,
      lift _ _ start stop (fun z u => ⟨(d z u).1,Nat.lt_succ_of_le (d z u).2⟩),?_⟩
    exact fun _ v _ w e _ r c => inside_l C f which a b w (Nat.le_of_lt_succ e) v r c
  rcases h with v|v
  · apply main C.u (Or.inl rfl) (fun i a => (v i a.1 a.2).1)
    intro p q u w d
    exact Or.inl fun i b e => ⟨d i ⟨b,e⟩,fun a =>
      (v i b e).2 ⟨Nat.le_trans u a.1,Nat.lt_of_lt_of_le a.2 w⟩⟩
  apply main C.v (Or.inr rfl) (fun i a => (v i a.1 a.2).1)
  intro p q u w d
  exact Or.inr fun i b e => ⟨d i ⟨b,e⟩,fun a =>
    (v i b e).2 ⟨Nat.le_trans u a.1,Nat.lt_of_lt_of_le a.2 w⟩⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
