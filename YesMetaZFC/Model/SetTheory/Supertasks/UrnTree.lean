import YesMetaZFC.Model.SetTheory.Supertasks.EventCode

/-! # 一球日程的有限约束可以容纳任意可数分支树

只有在实际换球时才检查一个新的有限词。不换球或较晚只换一次始终可行。
第一步换球进入树的读法，较晚才第一次换球只允许再换有限次。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn

abbrev Tree := List Nat → Prop

def initial_l (x : Nat → Nat) (n : Nat) := List.ofFn (fun i : Fin n => x i.val)

defₛ Branch_l (T : Tree) (x : Nat → Nat) : Prop := ∀ k, T (initial_l x k)

defₛ Test_l (T : Tree) (a : Nat → Nat) (k : Nat) : Prop :=
  (a 0 = 0 → T (initial_l (gaps_l a) k)) ∧ (a 0 ≠ 0 → k ≤ a 0)

defₛ Permit_l (T : Tree) (c : Nat → Prop) : Prop :=
  ∀ k a, Events_l c a (k+1) → Test_l T a k

/-- 前 n 位已发生的全部换球，只检查这些事件对应的词。 -/
defₛ Prefix_l (T : Tree) (n : Nat) (c : Nat → Prop) : Prop :=
  ∀ k a, Events_l c a (k+1) → a k < n → Test_l T a k

defₛ Clip_l (n : Nat) (c : Nat → Prop) (i : Nat) : Prop := i < n ∧ c i

variable {T : Tree} {c d : Nat → Prop} {a b : Nat → Nat} {n k : Nat}

theoremₛ prefix_agree_l (e : ∀ i, i < n → (c i ↔ d i)) (ok : Prefix_l T n c) :
    Prefix_l T n d := by
  intro k a da last
  apply ok k a _ last
  intro i l
  have s : a i < n := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | t
    · exact last
    · exact Nat.lt_trans (da.increasing_l t (Nat.lt_succ_self _)) last
  refine ⟨(e _ s).mpr (da i l).1,?_⟩
  exact (tally_agree_l (n := a i) (fun j h => e j (Nat.lt_trans h s))).trans (da i l).2

theoremₛ permit_iff_l (T : Tree) (c : Nat → Prop) :
    Permit_l T c ↔ ∀ n, Prefix_l T n c :=
  ⟨fun p _ k a h _ => p k a h,fun p k a h => p (a k+1) k a h (Nat.lt_succ_self _)⟩

theoremₛ clip_iff_l (T : Tree) (n : Nat) (c : Nat → Prop) :
    Prefix_l T n c ↔ Permit_l T (Clip_l n c) := by
  have eq i (l : i < n) : Clip_l n c i ↔ c i := and_iff_right l
  constructor
  · intro p k a evt
    exact prefix_agree_l (fun i l => (eq i l).symm) p k a evt (evt k (Nat.lt_succ_self _)).1.1
  · intro p
    exact prefix_agree_l eq ((permit_iff_l _ _).mp p _)

theoremₛ permit_signals_l {x : Nat → Nat} (h : Branch_l T x) :
    Permit_l T (signals_l x) := by
  intro k a e
  have agree := e.equal_l (signals_events_l x (k+1))
  have eq : initial_l (gaps_l a) k = initial_l x k := by
    have point (j : Fin k) : gaps_l a j.val = x j.val := by
      rw [← congrFun (times_gaps_l x) j.val]
      unfold gaps_l
      rw [agree _ (Nat.succ_lt_succ j.isLt),agree _ (Nat.lt_succ_of_lt j.isLt)]
    exact congrArg List.ofFn (funext point)
  exact ⟨fun _ => eq ▸ h k,fun ne => (ne (agree 0 (Nat.zero_lt_succ _))).elim⟩

theoremₛ infinite_iff_branch_l (T : Tree) :
    (∃ c, Permit_l T c ∧ Infinitely_l c) ↔ ∃ x, Branch_l T x := by
  constructor
  · rintro ⟨c,ok,many⟩
    obtain ⟨a,row⟩ := many.enumerate_l
    have init : a 0 = 0 := Classical.byContradiction fun ne =>
      Nat.not_succ_le_self _ ((ok _ a (row _)).2 ne)
    exact ⟨gaps_l a,fun k => (ok k a (row _)).1 init⟩
  · rintro ⟨x,b⟩
    exact ⟨_,permit_signals_l b,signals_many_l x⟩

/-- 允许且只允许来自事件列的确定日程。 -/
defₛ Allowed_l (T : Tree) (r : Nat → Nat) : Prop := ∃ c, Permit_l T c ∧ r = take_l c

theoremₛ Allowed_l.legal_l {r} (h : Allowed_l T r) : Legal_l 10 r := by
  obtain ⟨c,_,rfl⟩ := h
  exact hold_legal_l _

theoremₛ finite_clear_l (T : Tree) (n : Nat) :
    ∃ r, Allowed_l T r ∧ ∀ x, x < n → Gone_l r (n+2) x := by
  let c (i : Nat) := i = n+1
  have ok : Permit_l T c := by
    intro k a evt
    have first : a 0 = n+1 := (evt 0 (Nat.zero_lt_succ _)).1
    refine ⟨fun e => (Nat.succ_ne_zero n (first.symm.trans e)).elim,?_⟩
    intro _
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have last : a (k+1) = n+1 := (evt _ (Nat.lt_succ_self _)).1
      exact (Nat.ne_of_lt (evt.increasing_l (Nat.zero_lt_succ k) (Nat.lt_succ_self _))
        (first.trans last.symm)).elim
  refine ⟨_,⟨c,ok,rfl⟩,fun x l => (hold_gone_l _ _ _).mpr ?_⟩
  have t : n+1 < hold_l c (n+2) := changed_l (c := c) (i := n+1) rfl (Nat.lt_succ_self _)
  omega

/-- 每个有限清空目标都容易达成。整罐清空精确等价于输入树有无限枝。 -/
theoremₛ clear_iff_branch_l (T : Tree) :
    (∃ r, Allowed_l T r ∧ ∀ x, ¬ Left_l r x) ↔ ∃ x, Branch_l T x := by
  rw [← infinite_iff_branch_l]
  constructor
  · rintro ⟨_,⟨c,h,rfl⟩,endpt⟩
    exact ⟨c,h,(hold_empty_l c).mp endpt⟩
  · rintro ⟨c,h,events⟩
    exact ⟨_,⟨c,h,rfl⟩,(hold_empty_l c).mpr events⟩

theoremₛ signal_injective_l : Function.Injective signals_l := by
  intro p q e
  have same : times_l p = times_l q := by
    funext i
    have ep := signals_events_l p (i+1)
    rw [e] at ep
    exact ep.equal_l (signals_events_l q _) _ (Nat.lt_succ_self i)
  exact (times_gaps_l p).symm.trans ((congrArg gaps_l same).trans (times_gaps_l q))

theoremₛ take_injective_l : Function.Injective take_l := by
  intro c d e
  funext i
  apply propext
  rw [switch_recovers_l c,switch_recovers_l d,e]

theoremₛ clear_codes_l {r} (allowed : Allowed_l T r) (empty : ∀ x, ¬ Left_l r x) :
    ∃ p, Branch_l T p ∧ r = take_l (signals_l p) := by
  obtain ⟨c,ok,rfl⟩ := allowed
  obtain ⟨f,h⟩ := ((hold_empty_l c).mp empty).enumerate_l
  have start : f 0 = 0 := Classical.byContradiction fun ne =>
    Nat.not_succ_le_self _ ((ok _ f (h _)).2 ne)
  have seq : times_l (gaps_l f) = f := by
    funext i
    induction i with
    | zero => exact start.symm
    | succ i ih =>
      have l : f i < f (i+1) :=
        (h (i+2)).increasing_l (Nat.lt_succ_self i) (Nat.lt_succ_self (i+1))
      rw [times_l,ih,gaps_l]
      omega
  refine ⟨gaps_l f,fun k => (ok k f (h _)).1 start,congrArg take_l ?_⟩
  funext n
  apply propext
  unfold signals_l
  rw [seq]
  constructor
  · intro v
    let j := tally_l c n
    exact ⟨j,same_rank_l ((h _ j (Nat.lt_succ_self _)).1) v (h _ j (Nat.lt_succ_self _)).2⟩
  · rintro ⟨i,rfl⟩
    exact (h _ i (Nat.lt_succ_self _)).1

theoremₛ signal_clear_l {p} (path : Branch_l T p) :
    Allowed_l T (take_l (signals_l p)) ∧ ∀ x, ¬ Left_l (take_l (signals_l p)) x :=
  ⟨⟨_,permit_signals_l path,rfl⟩,(hold_empty_l _).mpr (signals_many_l p)⟩

end YesMetaZFC.SetTheory.Supertasks.Urn
