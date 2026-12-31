import YesMetaZFC.Tactic.Core
import Lean.Elab.Tactic.Omega

/-! # 罗斯–利特尔伍德罐子的可达终态

球与操作都从 0 编号。第 i 轮先放入 Ki 至 K(i+1)-1，再取走一个球。
n 轮后的窗口是 [0,Kn)。终态只按每个固定编号的最终去留定义。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn

open Classical

defₛ Legal_l (K : Nat) (r : Nat → Nat) : Prop :=
  Function.Injective r ∧ ∀ i, r i < K*(i+1)

defₛ Gone_l (r : Nat → Nat) (n x : Nat) : Prop := ∃ i, i < n ∧ r i = x

defₛ State_l (K : Nat) (r : Nat → Nat) (n x : Nat) : Prop :=
  x < K*n ∧ ¬ Gone_l r n x

defₛ Left_l (r : Nat → Nat) (x : Nat) : Prop := ∀ i, r i ≠ x

noncomputable def tally_l (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | i+1 => tally_l P i + if P i then 1 else 0

/-- 移走集合在每个已到达前缀内必须至少供应 n 次操作。 -/
defₛ Capacity_l (K : Nat) (S : Nat → Prop) : Prop :=
  ∀ n, n ≤ tally_l (fun x => ¬ S x) (K*n)

variable {P Q : Nat → Prop} {K n x : Nat} {r : Nat → Nat}

theoremₛ tally_mono_l (h : ∀ i, i < n → P i → Q i) : tally_l P n ≤ tally_l Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have l := ih (fun i a => h i (Nat.lt_succ_of_lt a))
    rw [tally_l,tally_l]
    by_cases p : P n
    · simp only [p,h n (Nat.lt_succ_self _) p,ite_true]
      omega
    · simp only [p,ite_false]
      omega

theoremₛ tally_bound_l (P : Nat → Prop) {i j : Nat} (l : i ≤ j) :
    tally_l P i ≤ tally_l P j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step l ih => rw [tally_l]; omega

theoremₛ tally_lt_l {i j} (v : P i) (l : i < j) : tally_l P i < tally_l P j := by
  have t := tally_bound_l P l
  rw [tally_l,ite_eq_left v] at t
  exact t

theoremₛ tally_compl_l (P : Nat → Prop) (n : Nat) :
    tally_l P n + tally_l (fun i => ¬ P i) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally_l]
    by_cases v : P n <;> simp only [v,not_true_eq_false,not_false_eq_true,ite_true,ite_false] <;> omega

theoremₛ rank_l (P : Nat → Prop) {k n} (l : k < tally_l P n) :
    ∃ i, i < n ∧ P i ∧ tally_l P i = k := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    rw [tally_l] at l
    by_cases h : k < tally_l P n
    · obtain ⟨i,b,v,t⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt b,v,t⟩
    · split at l
      · exact ⟨n,Nat.lt_succ_self _,by assumption,by omega⟩
      · omega

theoremₛ same_rank_l {i j} (a : P i) (b : P j) (e : tally_l P i = tally_l P j) : i = j := by
  rcases Nat.lt_trichotomy i j with l | eq | l
  · exact (Nat.ne_of_lt (tally_lt_l a l) e).elim
  · exact eq
  · exact (Nat.ne_of_lt (tally_lt_l b l) e.symm).elim

theoremₛ tally_add_l {x} (fresh : ¬ P x) (n : Nat) :
    tally_l (fun i => P i ∨ i = x) n = tally_l P n + if x < n then 1 else 0 := by
  induction n with
  | zero => simp [tally_l]
  | succ n ih =>
    simp only [tally_l,ih]
    rcases Nat.lt_trichotomy x n with a | rfl | a
    · simp only [Nat.ne_of_gt a,or_false,a,Nat.lt_succ_of_lt a,ite_true]
      omega
    · simp [fresh]
    · simp only [Nat.ne_of_lt a,or_false,show ¬ x < n by omega,show ¬ x < n+1 by omega,ite_false,Nat.add_zero]

theoremₛ gone_succ_l (r : Nat → Nat) (n x : Nat) :
    Gone_l r (n+1) x ↔ Gone_l r n x ∨ x = r n := by
  constructor
  · rintro ⟨k,l,e⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | b
    · exact Or.inr e.symm
    · exact Or.inl ⟨k,b,e⟩
  · rintro (⟨i,h,e⟩|rfl)
    · exact ⟨i,Nat.lt_succ_of_lt h,e⟩
    · exact ⟨n,Nat.lt_succ_self _,rfl⟩

theoremₛ gone_count_l (inj : Function.Injective r) {n b} (arr : ∀ i, i < n → r i < b) :
    tally_l (Gone_l r n) b = n := by
  induction n with
  | zero =>
    have e : Gone_l r 0 = fun _ => False := funext fun _ => propext
      ⟨fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l,fun p => p.elim⟩
    rw [e]
    induction b with
    | zero => rfl
    | succ b ih => simp [tally_l,ih (fun _ l => (Nat.not_lt_zero _ l).elim)]
  | succ n ih =>
    have e : Gone_l r (n+1) = fun x => Gone_l r n x ∨ x = r n :=
      funext fun i => propext (gone_succ_l r n i)
    have fresh : ¬ Gone_l r n (r n) := fun ⟨i,l,h⟩ => Nat.ne_of_lt l (inj h)
    rw [e,tally_add_l fresh,ite_eq_left (arr _ (Nat.lt_succ_self _)),
      ih (fun i l => arr _ (Nat.lt_succ_of_lt l))]

theoremₛ Legal_l.count_l (h : Legal_l K r) (n : Nat) :
    tally_l (Gone_l r n) (K*n) = n :=
  gone_count_l h.1 (fun i l => Nat.lt_of_lt_of_le (h.2 i) (Nat.mul_le_mul_left K l))

theoremₛ Legal_l.balance_l (h : Legal_l K r) (n : Nat) :
    n + tally_l (State_l K r n) (K*n) = K*n := by
  have eq : tally_l (State_l K r n) (K*n) = tally_l (fun i => ¬ Gone_l r n i) (K*n) :=
    Nat.le_antisymm (tally_mono_l (fun _ _ v => v.2)) (tally_mono_l (fun _ l v => ⟨l,v⟩))
  rw [eq]
  have v := tally_compl_l (Gone_l r n) (K*n)
  simpa only [h.count_l] using v

theoremₛ Legal_l.capacity_l (h : Legal_l K r) : Capacity_l K (Left_l r) := by
  intro n
  have p : tally_l (Gone_l r n) (K*n) ≤ tally_l (fun i => ¬ Left_l r i) (K*n) :=
    tally_mono_l (fun _ _ ⟨i,_,e⟩ a => a i e)
  rwa [h.count_l] at p

/-- 按升序取出许可集合的第 i 个球。容量条件保证它在第 i 次操作之前到达。 -/
theoremₛ capacity_iff_l (K : Nat) (S : Nat → Prop) :
    Capacity_l K S ↔ ∃ r, Legal_l K r ∧ Left_l r = S := by
  constructor
  · intro h
    let Q (x : Nat) := ¬ S x
    obtain ⟨r,p⟩ := Classical.axiomOfChoice fun i =>
      rank_l Q (k := i) (n := K*(i+1)) (h (i+1))
    have inj : Function.Injective r := by
      intro i j e
      exact (p i).2.2.symm.trans ((congrArg (tally_l Q) e).trans (p j).2.2)
    refine ⟨r,⟨inj,fun i => (p i).1⟩,funext fun x => propext ⟨?_,?_⟩⟩
    · intro l
      apply Classical.byContradiction
      intro no
      exact l (tally_l Q x) (same_rank_l (p _).2.1 no (p _).2.2)
    · intro yes i e
      exact (p i).2.1 (e ▸ yes)
  · rintro ⟨r,l,rfl⟩
    exact l.capacity_l

/-- 对固定的球，终态等价于它从某个有限阶段起一直在罐中。 -/
theoremₛ limit_l (pos : 0 < K) (r : Nat → Nat) (x : Nat) :
    Left_l r x ↔ ∃ b, ∀ n, b ≤ n → State_l K r n x := by
  constructor
  · intro p
    refine ⟨x+1,fun n l => ⟨Nat.lt_of_lt_of_le l ?_,fun ⟨i,_,e⟩ => p i e⟩⟩
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n pos
  · rintro ⟨b,h⟩ i e
    exact (h (b+i+1) (by omega)).2 ⟨i,by omega,e⟩

theoremₛ first_l (n x : Nat) :
    State_l 10 id n x ↔ n ≤ x ∧ x < 10*n := by
  have p : Gone_l id n x ↔ x < n := by
    exact ⟨fun ⟨i,h,e⟩ => (show i = x from e) ▸ h,fun h => ⟨x,h,rfl⟩⟩
  unfold State_l
  rw [p]
  omega

end YesMetaZFC.SetTheory.Supertasks.Urn
