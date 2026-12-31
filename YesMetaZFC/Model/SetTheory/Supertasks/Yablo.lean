import YesMetaZFC.Model.SetTheory.Supertasks.WitnessBound

/-! # 雅布洛的真假方程与有向图的核

用 1 表示真、0 表示假。每一顶点要求自身为真当且仅当全部后继为假。
在第 i 项取假时，必须能给出一个取真的后继。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Yablo
open Classical

abbrev Graph := Nat → Nat → Prop
defₛ Bit_l (x : Plan) : Prop := ∀ i, x i < 2

defₛ Eqn_l (E : Graph) (x : Plan) (i : Nat) : Prop :=
  x i = 1 ↔ ∀ j, E i j → x j = 0

defₛ Kernel_l (E : Graph) (x : Plan) : Prop := Bit_l x ∧ ∀ i, Eqn_l E x i

defₛ Test_l (E : Graph) (i j : Nat) (x : Plan) : Prop :=
  (x i = 1 → ∀ k, E i k → x k = 0) ∧ (x i ≠ 1 → E i j ∧ x j = 1)

variable {x : Plan} {E : Graph} {i j n : Nat}

theoremₛ bits_compact_l : Compact_l Bit_l := by
  apply Closed_l.compact_l _ (fun _ => 2) (fun _ v => v)
  intro x h i
  obtain ⟨y,b,p⟩ := h (i+1)
  exact p i (Nat.lt_succ_self i) ▸ b i

theoremₛ test_closed_l (E : Graph) (i j : Nat) : Closed_l (Test_l E i j) := by
  intro x h
  constructor
  · intro v k s
    obtain ⟨y,p,q⟩ := h (i+k+1)
    exact (q k (by omega)).symm.trans (p.1 ((q i (by omega)).trans v) _ s)
  · intro v
    obtain ⟨y,p,q⟩ := h (i+j+1)
    have a := p.2 (fun b => v ((q i (by omega)).symm.trans b))
    exact ⟨a.1,(q j (by omega)).symm.trans a.2⟩

theoremₛ eqn_iff_l (bit : Bit_l x) (E : Graph) (i : Nat) :
    Eqn_l E x i ↔ ∃ j, Test_l E i j x := by
  constructor
  · intro p
    by_cases b : x i = 1
    · exact ⟨0,p.mp,fun no => (no b).elim⟩
    have miss : ∃ j, E i j ∧ x j = 1 := by
      apply Classical.byContradiction
      intro no
      apply b
      apply p.mpr
      intro k v
      have t : x k ≠ 1 := fun a => no ⟨k,v,a⟩
      have l := bit k
      omega
    obtain ⟨j,u⟩ := miss
    exact ⟨j,p.mp,fun _ => u⟩
  · rintro ⟨j,p⟩
    refine ⟨p.1,fun h => Classical.byContradiction fun no => ?_⟩
    have a := p.2 no
    exact Nat.zero_ne_one ((h j a.1).symm.trans a.2)

theoremₛ kernel_iff_l (E : Graph) :
    (∃ x, Kernel_l E x) ↔ ∃ b, Deadlines_l Bit_l (Test_l E) b := by
  rw [← deadline_iff_l bits_compact_l (test_closed_l E)]
  exact exists_congr fun _ => and_congr_right fun a => forall_congr' fun i => eqn_iff_l a _ i

def later_l (i j : Nat) := i < j

def last_l (n i : Nat) : Nat := if i = n then 1 else 0

theoremₛ finite_l (n : Nat) :
    Bit_l (last_l n) ∧ ∀ i, i < n → Test_l later_l i n (last_l n) := by
  constructor
  · intro i
    unfold last_l
    split <;> omega
  · intro i l
    refine ⟨fun h => ?_,fun _ => ⟨l,by simp [last_l]⟩⟩
    simp [last_l,Nat.ne_of_lt l] at h

theoremₛ pointwise_zero_l (i : Nat) : ∀ n, i < n → last_l n i = 0 :=
  fun n l => by simp [last_l,Nat.ne_of_lt l]

/-- 有限截断越长，任何真值方案都迫使越来越长的初段全假。 -/
theoremₛ false_prefix_l (bit : Bit_l x) (eqn : ∀ i, i < n → Eqn_l later_l x i)
    (l : i+1 < n) : x i = 0 := by
  have no : x i ≠ 1 := by
    intro v
    have after := (eqn i (by omega)).mp v
    have zero := after (i+1) (Nat.lt_succ_self _)
    have one := (eqn (i+1) l).mpr fun k s => after k (Nat.lt_trans (Nat.lt_succ_self _) s)
    exact Nat.zero_ne_one (zero.symm.trans one)
  have := bit i
  omega

theoremₛ no_kernel_l : ¬ ∃ x, Kernel_l later_l x := by
  rintro ⟨x,bit,eqn⟩
  have zero i := false_prefix_l (i := i) (n := i+2) bit (fun i _ => eqn i) (by omega)
  exact Nat.zero_ne_one ((zero 0).symm.trans ((eqn 0).mpr fun i _ => zero i))

theoremₛ first_witness_l (bit : Bit_l x)
    (eqn : ∀ i, i < n+2 → Eqn_l later_l x i)
    (zero : Test_l later_l 0 j x) : n+1 ≤ j := by
  have v := false_prefix_l (i := 0) bit eqn (by omega)
  have yes := (zero.2 (by omega)).2
  apply Nat.le_of_not_lt
  intro bad
  exact Nat.zero_ne_one ((false_prefix_l (i := j) bit eqn (by omega)).symm.trans yes)

theoremₛ escape_l (b : Plan) :
    ¬ ∃ x, Bit_l x ∧ ∀ i, i < b 0+2 → ∃ j, j < b i ∧ Test_l later_l i j x := by
  rintro ⟨x,bit,h⟩
  obtain ⟨j,l,test⟩ := h 0 (by omega)
  have eqn i (p : i < b 0+2) := (eqn_iff_l bit later_l i).mpr ((h i p).imp fun _ a => a.2)
  have gt := first_witness_l bit eqn test
  omega

/-- 对任意向前引用图，给定尾端赋值，逐个向前求解有限多句。 -/
private theorem solve_interval_l (forward : ∀ i j, E i j → i < j) (n : Nat) (k : Nat) :
    ∃ y, Bit_l y ∧ ∀ i, n ≤ i → i < n+k → Eqn_l E y i := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => 0,fun _ => (by decide : 0 < 2),fun _ a b => (Nat.not_lt_of_ge a b).elim⟩
  | succ k ih =>
    obtain ⟨x,bit,ok⟩ := ih (n+1)
    let P := ∀ j, E n j → x j = 0
    let y i := if i = n then (if P then 1 else 0) else x i
    have same i (l : n < i) : y i = x i := by simp only [y,Nat.ne_of_gt l,ite_false]
    refine ⟨y,?_,?_⟩
    · intro i
      dsimp [y]
      have t := bit i
      split
      · split <;> omega
      · exact t
    · intro i a b
      have transfer : (∀ j, E i j → y j = 0) ↔ ∀ j, E i j → x j = 0 := by
        exact forall_congr' fun j => forall_congr' fun e =>
          iff_of_eq (congrArg (fun t => t = 0) (same _ (Nat.lt_of_le_of_lt a (forward _ _ e))))
      unfold Eqn_l
      rw [transfer]
      rcases Nat.eq_or_lt_of_le a with rfl | l
      · change y _ = 1 ↔ P
        by_cases p : P <;> simp [y,p]
      · rw [same i l]
        exact ok i l (by omega)

/-- 若每一句只指向有限多条更晚的语句，则全体方程有共同解。
各顶点界可不一致。 -/
theoremₛ finite_out_l (forward : ∀ i j, E i j → i < j)
    (localBound : ∀ i, ∃ m, ∀ j, E i j → j < m) : ∃ x, Kernel_l E x := by
  obtain ⟨b,limit⟩ := Classical.axiomOfChoice localBound
  apply (kernel_iff_l E).mpr
  refine ⟨fun i => b i+1,?_⟩
  intro k
  obtain ⟨y,bit,h⟩ := solve_interval_l forward 0 k
  refine ⟨y,bit,fun i l => ?_⟩
  obtain ⟨j,p⟩ := (eqn_iff_l bit E i).mp (h i (Nat.zero_le _) (by omega))
  by_cases v : y i = 1
  · exact ⟨0,Nat.zero_lt_succ _,p.1,fun no => (no v).elim⟩
  · exact ⟨j,Nat.lt_succ_of_lt (limit i j (p.2 v).1),p⟩

end YesMetaZFC.SetTheory.Supertasks.Yablo
