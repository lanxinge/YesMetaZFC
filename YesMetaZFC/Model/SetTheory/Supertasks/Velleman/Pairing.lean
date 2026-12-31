import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Limit

/-! # 把两份副本放回普通自然数的排列 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Strict_l (p : Plan) := ∀ i j, i < j → p i < p j

structure Pairing_l (p q : Plan) : Prop where
  up : Strict_l p
  down : Strict_l q
  apart : ∀ i j, p i ≠ q j
  covers : ∀ n, ∃ i, p i = n ∨ q i = n

def sync_l (p q : Plan) (n : Nat) := if n%2 = 0 then p (n/2) else q (n/2)

defₛ Layout_l (g p q : Plan) :=
  Starts_l g ∧ ∀ k i, g k ≤ i → i < g (k+1) → p i = g k+i ∧ q i = g (k+1)+i

defₛ Copy_l (U a : Path) (p q : Plan) :=
  (∀ i, a (p i) = step_l U i) ∧ (∀ i, a (q i) = -step_l U i)

variable {g p q : Plan} {i j k : Nat}

theoremₛ Strict_l.injective_l (h : Strict_l p) : Function.Injective p := by
  intro i j e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (Nat.ne_of_lt (h _ _ l) e).elim
  · exact l
  exact (Nat.ne_of_lt (h _ _ l) e.symm).elim

theoremₛ Strict_l.high_l (h : Strict_l p) (i : Nat) : i ≤ p i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (h _ _ (Nat.lt_succ_self _))

theoremₛ Starts_l.index_l (h : Starts_l g) (i : Nat) :
    ∃ k, g k ≤ i ∧ i < g (k+1) := by
  obtain ⟨k,_,e,v⟩ := h.here_l (m := 0) (n := i) (by rw [h.1]; omega)
  exact ⟨k,e,v⟩

theoremₛ layout_l (h : Starts_l g) : ∃ p q, Layout_l g p q := by
  obtain ⟨idx,v⟩ := Classical.axiomOfChoice h.index_l
  refine ⟨fun i => g (idx i)+i,fun i => g (idx i+1)+i,h,fun k i a b => ?_⟩
  have eq : k = idx i := by
    obtain ⟨u,w⟩ := v i
    rcases Nat.lt_trichotomy k (idx i) with l|l|l
    · exact (Nat.not_lt_of_ge (Nat.le_trans (h.le_l l) u) b).elim
    · exact l
    exact (Nat.not_lt_of_ge (Nat.le_trans (h.le_l l) a) w).elim
  subst k
  exact ⟨rfl,rfl⟩

theoremₛ Layout_l.pair_l (h : Layout_l g p q) : Pairing_l p q := by
  have key i : ∃ k, g k ≤ i ∧ i < g (k+1) ∧ p i = g k+i ∧ q i = g (k+1)+i := by
    obtain ⟨k,u,v⟩ := h.1.index_l i
    exact ⟨k,u,v,h.2 k i u v⟩
  have mono i j (e : i < j) : p i < p j ∧ q i < q j := by
    obtain ⟨k,a,b,r,s⟩ := key i
    obtain ⟨l,x,y,t,u⟩ := key j
    have g0 : k ≤ l := Nat.le_of_not_gt fun t =>
      Nat.not_lt_of_ge (Nat.le_trans (h.1.le_l t) a) (Nat.lt_trans e y)
    have := h.1.le_l g0
    have r1 : g (k+1) ≤ g (l+1) := h.1.le_l (Nat.succ_le_succ g0)
    omega
  refine ⟨fun _ _ e => (mono _ _ e).1,fun _ _ e => (mono _ _ e).2,?_,?_⟩
  · intro i j
    obtain ⟨k,a,b,r,_⟩ := key i
    obtain ⟨l,x,y,_,u⟩ := key j
    rcases Nat.lt_trichotomy k l with z|rfl|z
    · have w : g (k+1) ≤ g l := h.1.le_l z
      have := h.1.2 l
      omega
    · omega
    have w : g (l+1) ≤ g k := h.1.le_l z
    omega
  intro n
  obtain ⟨k,a,b⟩ := h.1.index_l (n/2)
  by_cases first : n < g k + g (k+1)
  · refine ⟨n-g k,Or.inl ?_⟩
    rw [(h.2 k _ (by omega : g k ≤ n-g k) (by omega)).1]
    omega
  refine ⟨n-g (k+1),Or.inr ?_⟩
  rw [(h.2 k _ (by omega : g k ≤ n-g (k+1)) (by omega)).2]
  omega

theoremₛ even_l (p q : Plan) (i : Nat) : sync_l p q (2*i) = p i := by
  simp [sync_l,show 2*i/2 = i by omega]

theoremₛ odd_l (p q : Plan) (i : Nat) : sync_l p q (2*i+1) = q i := by
  simp [sync_l,show (2*i+1)/2 = i by omega]

theoremₛ Pairing_l.full_l (h : Pairing_l p q) : Hotel.Full_l (sync_l p q) := by
  constructor
  · intro i j e
    unfold sync_l at e
    split at e <;> split at e
    · have := h.up.injective_l e; omega
    · exact (h.apart _ _ e).elim
    · exact (h.apart _ _ e.symm).elim
    have := h.down.injective_l e; omega
  · intro n
    obtain ⟨i,e|e⟩ := h.covers n
    · exact ⟨2*i,(even_l _ _ _).trans e⟩
    exact ⟨2*i+1,(odd_l _ _ _).trans e⟩

theoremₛ Pairing_l.copy_l (h : Pairing_l p q) (U : Path) :
    ∃ a, Copy_l U a p q := by
  obtain ⟨f,v⟩ := Classical.axiomOfChoice h.full_l.2
  let a i := if f i % 2 = 0 then step_l U (f i/2) else -step_l U (f i/2)
  have g n : f (sync_l p q n) = n := h.full_l.1 (v _)
  refine ⟨a,fun i => ?_,fun i => ?_⟩
  · simp only [a,← even_l p q i,g,show 2*i%2 = 0 by omega,ite_true,show 2*i/2 = i by omega]
  · simp only [a,← odd_l p q i,g,show ¬ (2*i+1)%2 = 0 by omega,ite_false,
      show (2*i+1)/2=i by omega]

end YesMetaZFC.SetTheory.Supertasks.Velleman
