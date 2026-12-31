import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.BlockWidth

/-! # 保留正负两列内部次序的交错分块 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival Hotel Lean.Grind
universe u

def pairedCuts_l (A B : Plan) (k : Nat) := A k + B k

structure Weave_l (A B p q : Plan) : Prop where
  first : Starts_l A
  second : Starts_l B
  one : ∀ k i, At_l A k i → p i = B k + i
  two : ∀ k i, At_l B k i → q i = A (k+1) + i

variable {A B g p q f : Plan} {i j k n : Nat}

theoremₛ weave_l (a : Starts_l A) (b : Starts_l B) : ∃ p q, Weave_l A B p q := by
  obtain ⟨r,u⟩ := Classical.axiomOfChoice a.index_l
  obtain ⟨s,v⟩ := Classical.axiomOfChoice b.index_l
  refine ⟨fun i => B (r i)+i,fun i => A (s i+1)+i,a,b,fun k i l => ?_,fun k i l => ?_⟩
  · have e := At_l.unique_l a l (show At_l A (r i) i from u i)
    rw [e]
  have e := At_l.unique_l b l (show At_l B (s i) i from v i)
  rw [e]

theoremₛ Weave_l.pairedCuts_l (h : Weave_l A B p q) : Starts_l (Velleman.pairedCuts_l A B) :=
  ⟨by rw [Velleman.pairedCuts_l,h.first.1,h.second.1],fun i => Nat.add_lt_add (h.first.2 i) (h.second.2 i)⟩

theoremₛ Weave_l.slots_l (h : Weave_l A B p q) : Pairing_l p q := by
  have left i : ∃ k, At_l A k i ∧ p i = B k+i := by
    obtain ⟨k,a⟩ := h.first.index_l i
    exact ⟨k,a,h.one k i a⟩
  have right i : ∃ k, At_l B k i ∧ q i = A (k+1)+i := by
    obtain ⟨k,b⟩ := h.second.index_l i
    exact ⟨k,b,h.two k i b⟩
  constructor
  · intro i j l
    obtain ⟨k,a,e⟩ := left i
    obtain ⟨m,b,u⟩ := left j
    rw [e,u]
    exact Nat.add_lt_add_of_le_of_lt (h.second.le_l (a.order_l h.first b (Nat.le_of_lt l))) l
  · intro i j l
    obtain ⟨k,a,e⟩ := right i
    obtain ⟨m,b,u⟩ := right j
    rw [e,u]
    exact Nat.add_lt_add_of_le_of_lt
      (h.first.le_l (Nat.succ_le_succ (a.order_l h.second b (Nat.le_of_lt l)))) l
  · intro i j
    obtain ⟨k,a,e⟩ := left i
    obtain ⟨m,b,u⟩ := right j
    unfold At_l at a b
    rcases Nat.lt_or_ge m k with l|l
    · have v : A (m+1) ≤ A k := h.first.le_l l
      have w : B (m+1) ≤ B k := h.second.le_l l
      omega
    have v := h.first.le_l (Nat.succ_le_succ l)
    have w := h.second.le_l l
    change A (k+1) ≤ A (m+1) at v
    omega
  intro n
  obtain ⟨k,a,b⟩ := h.pairedCuts_l.index_l n
  unfold Velleman.pairedCuts_l at a b
  by_cases l : n < A (k+1)+B k
  · refine ⟨n-B k,Or.inl ?_⟩
    rw [h.one k _ (show At_l A k (n-B k) from ⟨by omega,by omega⟩)]
    omega
  refine ⟨n-A (k+1),Or.inr ?_⟩
  rw [h.two k _ (show At_l B k (n-A (k+1)) from ⟨by omega,by omega⟩)]
  omega

/-- 读来源序列的偶数、奇数项，并在两列内分别保持次序。 -/
theoremₛ Pairing_l.zip_l (h : Pairing_l p q) :
    ∃ f, Full_l f ∧ (∀ i, f (p i) = 2*i) ∧ ∀ i, f (q i) = 2*i+1 := by
  obtain ⟨f,right⟩ := Classical.axiomOfChoice h.full_l.2
  have left j : f (sync_l p q j) = j := h.full_l.1 (right _)
  refine ⟨f,⟨fun i j e => (right i).symm.trans ((congrArg (sync_l p q) e).trans
    (right j)),fun i => ⟨_,left i⟩⟩,fun i => ?_,fun i => ?_⟩
  · rw [← even_l p q i,left]
  rw [← odd_l p q i,left]

variable {M : Type u} [IntModule M] {x y z : Nat → M}

theoremₛ Pad_l.between_l (w : Pad_l g x z) (u : Starts_l g)
    (l : g k < n) (r : n ≤ g (k+1)) :
    total_l z n = total_l z (g k) + x k := by
  induction l with
  | refl => rw [total_l,w.on]
  | @step i l ih =>
    change g k+1 ≤ i at l
    have no j : g j ≠ i := by
      rcases Nat.le_total j k with a|a
      · have := u.le_l a; omega
      by_cases e : k = j
      · subst j; omega
      have d := u.le_l (show k+1 ≤ j by omega)
      omega
    rw [total_l,w.off i no,ih (by omega)]
    grind

theoremₛ Pad_l.cuts_l (w : Pad_l g x z) (u : Starts_l g) (k : Nat) :
    total_l z (g k) = total_l x k := by
  induction k with
  | zero => rw [u.1]; rfl
  | succ k ih => rw [w.between_l u (u.2 k) (Nat.le_refl _),ih,total_l.eq_2 x]

structure Split_l (A B p q : Plan) (x y z : Nat → M) : Prop where
  layout : Weave_l A B p q
  up : ∀ i, z (p i) = x i
  down : ∀ i, z (q i) = -y i

theoremₛ Split_l.left_l (v : Split_l A B p q x y z)
    (start : total_l z (pairedCuts_l A B k) = total_l x (A k) - total_l y (B k))
    (lo : A k ≤ i) (hi : i ≤ A (k+1)) :
    total_l z (B k + i) = total_l x i - total_l y (B k) := by
  induction lo with
  | refl => rw [Nat.add_comm]; exact start
  | @step j l ih =>
    change A k ≤ j at l
    rw [Nat.add_succ,total_l,ih (by omega),← v.layout.one k j ⟨l,hi⟩,v.up,total_l.eq_2 x]
    grind

theoremₛ Split_l.right_l (v : Split_l A B p q x y z)
    (start : total_l z (pairedCuts_l A B k) = total_l x (A k) - total_l y (B k))
    (lo : B k ≤ i) (hi : i ≤ B (k+1)) :
    total_l z (A (k+1) + i) = total_l x (A (k+1)) - total_l y i := by
  induction lo with
  | refl =>
    rw [Nat.add_comm]
    exact v.left_l start (Nat.le_of_lt (v.layout.first.2 k)) (Nat.le_refl _)
  | @step j l ih =>
    change B k ≤ j at l
    rw [Nat.add_succ,total_l,ih (by omega),← v.layout.two k j ⟨l,hi⟩,v.down,total_l.eq_2 y]
    grind

theoremₛ Split_l.cuts_l (v : Split_l A B p q x y z) (k : Nat) :
    total_l z (pairedCuts_l A B k) = total_l x (A k) - total_l y (B k) := by
  induction k with
  | zero =>
    rw [v.layout.pairedCuts_l.1,v.layout.first.1,v.layout.second.1]
    simp only [total_l]
    grind
  | succ k ih =>
    exact v.right_l ih (Nat.le_of_lt (v.layout.second.2 k)) (Nat.le_refl _)

theoremₛ Split_l.read_l (v : Split_l A B p q x y z)
    (atBlock : At_l (pairedCuts_l A B) k n) :
    ∃ i j, A k ≤ i ∧ i ≤ A (k+1) ∧ B k ≤ j ∧ j ≤ B (k+1) ∧
      total_l z n = total_l x i - total_l y j := by
  have start := v.cuts_l k
  have a := v.layout.first.2 k
  have b := v.layout.second.2 k
  unfold At_l pairedCuts_l at atBlock
  by_cases left : n ≤ B k + A (k+1)
  · refine ⟨n-B k,B k,by omega,by omega,by omega,by omega,?_⟩
    have e := v.left_l start (show A k ≤ n-B k by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : B k ≤ n)] at e
  refine ⟨A (k+1),n-A (k+1),by omega,by omega,by omega,by omega,?_⟩
  have e := v.right_l start (show B k ≤ n-A (k+1) by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega : A (k+1) ≤ n)] at e

end YesMetaZFC.SetTheory.Supertasks.Velleman
