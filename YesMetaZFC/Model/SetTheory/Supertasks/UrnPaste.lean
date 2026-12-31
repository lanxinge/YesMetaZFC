import YesMetaZFC.Model.SetTheory.Supertasks.EditUrn
import YesMetaZFC.Model.SetTheory.Supertasks.Hotel

/-! # 任意有限历史与目标日程的拼接

两条合法日程有相同终态时，用至多 m 次对换即可保留第一条的前 m 步、
在任意观测时长上把第二条的球号计数误差限制在 m 以内。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Hotel Classical

defₛ Realizes_l (K : Nat) (S : Nat → Prop) (r : Plan) : Prop := Legal_l K r ∧ Left_l r = S

noncomputable def mismatches_l (r s : Plan) (n : Nat) := tally_l (fun i => r i ≠ s i) n

noncomputable def labels_l (r : Plan) (P : Nat → Prop) (n : Nat) := tally_l (fun i => P (r i)) n

variable {K : Nat} {f g s : Plan} {S : Nat → Prop}

private theorem one_extra_l {P Q : Nat → Prop} (k : Nat)
    (h : ∀ i, P i → Q i ∨ i = k) (n : Nat) : tally_l P n ≤ tally_l Q n + 1 := by
  by_cases q : Q k
  · have le : tally_l P n ≤ tally_l Q n :=
      tally_mono_l (fun i _ p => (h i p).elim id (fun e => e ▸ q))
    omega
  · apply Nat.le_trans (tally_mono_l (P := P) (n := n) (fun i _ => h i))
    rw [tally_add_l q]
    split <;> omega

private theorem swap_labels_l (g : Plan) (i j : Nat) (P : Nat → Prop) (n : Nat) :
    labels_l (g ∘ exchange_l i j) P n ≤ labels_l g P n + 1 := by
  unfold labels_l
  by_cases p : P (g j)
  · apply one_extra_l i
    intro k h
    by_cases a : k = i
    · exact Or.inr a
    · by_cases t : k = j
      · exact Or.inl (t ▸ p)
      · exact Or.inl (by simpa [exchange_l,a,t] using h)
  · apply one_extra_l j
    intro k h
    by_cases a : k = j
    · exact Or.inr a
    · by_cases t : k = i
      · subst k
        exact (p (by simpa [exchange_l] using h)).elim
      · exact Or.inl (by simpa [exchange_l,a,t] using h)

private theorem swap_cost_l (f g : Plan) (i j n : Nat) :
    mismatches_l (f ∘ exchange_l i j) g n ≤ mismatches_l f g n + 2 := by
  let Q k := f k ≠ g k ∨ k = j
  have a : mismatches_l (f ∘ exchange_l i j) g n ≤ tally_l Q n + 1 := by
    apply one_extra_l i
    intro k diff
    by_cases b : k = i
    · exact Or.inr b
    · by_cases c : k = j
      · exact Or.inl (Or.inr c)
      · exact Or.inl (Or.inl (by simpa [exchange_l,b,c] using diff))
  have b : tally_l Q n ≤ mismatches_l f g n + 1 :=
    one_extra_l j (fun _ t => t) n
  omega

private theorem swap_left_l (g : Plan) (i j : Nat) :
    Left_l (g ∘ exchange_l i j) = Left_l g := by
  refine funext fun x => propext ⟨?_,fun p k => p _⟩
  intro h k e
  apply h (exchange_l i j k)
  rw [Function.comp_apply,exchange_square_l,e]

/-- 旧历史 f 和目标 g 可以取完全不同的合法次序。
每次把该放到前面的一球对换回来，原球只向后移动，故不会早于到达时间。 -/
theoremₛ paste_l (a : Realizes_l K S f) (b : Realizes_l K S g) (m : Nat) :
    ∃ r, Realizes_l K S r ∧ Agree_l m r f ∧
      (∀ n, mismatches_l r g n ≤ 2*m) ∧
      ∀ n P, labels_l r P n ≤ labels_l g P n + m ∧ labels_l g P n ≤ labels_l r P n + m := by
  induction m with
  | zero =>
    refine ⟨g,b,fun i l => (Nat.not_lt_zero _ l).elim,?_,fun _ _ => by omega⟩
    intro n
    unfold mismatches_l
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => simpa [tally_l] using ih
  | succ m ih =>
    obtain ⟨r,law,old,small,profile⟩ := ih
    have hit : ∃ j, r j = f m := by
      apply Classical.byContradiction
      intro no
      have l : Left_l r (f m) := fun j v => no ⟨j,v⟩
      rw [law.2,← a.2] at l
      exact l _ rfl
    obtain ⟨j,e⟩ := hit
    have mj : m ≤ j := Nat.le_of_not_lt fun l => Nat.ne_of_lt l (a.1.1 ((old _ l).symm.trans e))
    let v := r ∘ exchange_l m j
    have same i (l : i < m) : v i = f i := by
      simpa only [v,Function.comp_apply,exchange_l,show i ≠ m by omega,show i ≠ j by omega,ite_false]
        using old i l
    have head : v m = f m := by simpa only [v,Function.comp_apply,exchange_l,ite_true] using e
    refine ⟨v,⟨⟨?_,?_⟩,(swap_left_l _ _ _).trans law.2⟩,?_,?_,?_⟩
    · intro x y eq
      have t := law.1.1 eq
      exact (exchange_square_l m j x).symm.trans
        ((congrArg (exchange_l m j) t).trans (exchange_square_l m j y))
    · intro i
      by_cases atM : i = m
      · subst i
        rw [head]
        exact a.1.2 _
      change r (exchange_l m j i) < _
      rw [exchange_l,ite_eq_right atM]
      split
      · next eq =>
        subst i
        exact Nat.lt_of_lt_of_le (law.1.2 m) (Nat.mul_le_mul_left K (Nat.succ_le_succ mj))
      · exact law.1.2 _
    · intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | t
      · exact head
      · exact same i t
    · intro n
      apply Nat.le_trans (swap_cost_l r g m j n)
      have := small n
      omega
    · intro n P
      have h := swap_labels_l r m j P n
      have k := swap_labels_l v m j P n
      have inv : v ∘ exchange_l m j = r := funext fun i => congrArg r (exchange_square_l m j i)
      rw [inv] at k
      change labels_l v P n ≤ _ at h
      have := profile n P
      omega

end YesMetaZFC.SetTheory.Supertasks.Urn
