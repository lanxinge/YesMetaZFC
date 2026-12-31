import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Drain

/-! # 在三个连续段内把最早的峰替换为新的峰 -/
namespace YesMetaZFC.SetTheory.Supertasks.Peak
open Urn Masks Velleman Hotel Classical

defₛ Trade_l (i j k u v : Nat) : Bits :=
  Three_l (peak_l i+u) (left_l (i+1)) (peak_l j) (left_l k) (left_l k+v)

defₛ Aligned_l (i k u v : Nat) :=
  u*(k+1) ≤ v*(i+1)+(k+1) ∧ v*(i+1) ≤ u*(k+1)+(k+1)

defₛ Shift_l (i j k : Nat) (P : Bits) :=
  ∃ u v, u ≤ i+1 ∧ v ≤ k+1 ∧ Aligned_l i k u v ∧ P = Trade_l i j k u v

defₛ Phase_l (i j k : Nat) (P : Bits) :=
  Drain_l i j P ∨ Shift_l i j k P

variable {i j k u v n : Nat} {P : Bits} {p : Plan}

theoremₛ add_old_l (a : i < j) (b : j < k) (l : u < i+1) (t : v ≤ k+1)
    (close : Aligned_l i k (u+1) v) :
    Link_l (Shift_l i j k) (Trade_l i j k u v) (Trade_l i j k (u+1) v) := by
  have h := split_l i
  have w := ordered_l a
  have z := before_l b
  have y : left_l (i+1) ≤ left_l j := starts_l.le_l a
  have r := first_l j
  apply add_l (i := peak_l i+u)
  · unfold Trade_l Three_l; omega
  · intro x; unfold Trade_l Three_l; omega
  exact ⟨u+1,v,l,t,close,rfl⟩

theoremₛ add_new_l (a : i < j) (b : j < k) (l : u ≤ i+1) (t : v < k+1)
    (close : Aligned_l i k u (v+1)) :
    Link_l (Shift_l i j k) (Trade_l i j k u v) (Trade_l i j k u (v+1)) := by
  have h := split_l i
  have z := before_l b
  have y : left_l (i+1) ≤ left_l j := starts_l.le_l a
  have r := first_l j
  apply add_l (i := left_l k+v)
  · unfold Trade_l Three_l; omega
  · intro x; unfold Trade_l Three_l; omega
  exact ⟨u,v+1,l,t,close,rfl⟩

theoremₛ trade_l (a : i < j) (b : j < k) (l : u ≤ i+1) (t : v ≤ k+1)
    (close : Aligned_l i k u v) :
    Link_l (Shift_l i j k) (Trade_l i j k 0 0) (Trade_l i j k u v) := by
  have build n : ∀ u v, u+v = n → u ≤ i+1 → v ≤ k+1 → Aligned_l i k u v →
      Link_l (Shift_l i j k) (Trade_l i j k 0 0) (Trade_l i j k u v) := by
    induction n with
    | zero =>
      intro u v e _ _ _
      rw [show u = 0 by omega,show v = 0 by omega]
      exact stay_l _ _
    | succ n ih =>
      intro u v e x y z
      by_cases first : 0 < u ∧ v*(i+1) ≤ u*(k+1)
      · cases u with
        | zero => omega
        | succ u =>
          have prev : Aligned_l i k u v := by
            unfold Aligned_l at *
            rw [Nat.succ_mul] at z first
            omega
          exact (ih u v (by omega) (by omega) y prev).then_l (add_old_l a b x y z)
      cases v with
      | zero =>
        rw [Nat.zero_mul] at first
        omega
      | succ v =>
        have prev : Aligned_l i k u v := by
          unfold Aligned_l at *
          rw [Nat.succ_mul] at z first
          by_cases zero : u = 0
          · subst u; simp only [Nat.zero_mul] at *; omega
          omega
        exact (ih u v (by omega) x (by omega) prev).then_l (add_new_l a b x y z)
  exact build _ _ _ rfl l t close

theoremₛ shift_l (a : i < j) (b : j < k) :
    Link_l (Shift_l i j k) (Waiting_l i (i+1) j) (Hold_l j k) := by
  have c : Aligned_l i k (i+1) (k+1) := by
    unfold Aligned_l
    rw [Nat.mul_comm (k+1) (i+1)]
    omega
  have d := trade_l a b (Nat.le_refl _) (Nat.le_refl _) c
  have w := first_l j
  have y : left_l (i+1) ≤ left_l j := starts_l.le_l a
  have eq : Trade_l i j k 0 0 = Waiting_l i (i+1) j := by
    funext x
    apply propext
    unfold Trade_l Three_l Waiting_l TwoPieces_l
    omega
  have eq2 : Trade_l i j k (i+1) (k+1) = Hold_l j k := by
    funext x
    apply propext
    have q := split_l i
    have r : peak_l k = left_l k+(k+1) := rfl
    unfold Trade_l Three_l Hold_l Waiting_l TwoPieces_l
    omega
  rw [eq,eq2] at d
  exact d

theoremₛ phase_l (a : i < j) (b : j < k) :
    Link_l (Phase_l i j k) (Hold_l i j) (Hold_l j k) :=
  ((drain_l a).weaken_l (fun _ d => Or.inl d)).then_l
    ((shift_l a b).weaken_l (fun _ d => Or.inr d))

theoremₛ Phase_l.pieces_l (e : Phase_l i j k P) : Pieces_l P 3 := by
  rcases e with ⟨_,_,_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩
  · exact three_l _ _ _ _ _
  exact three_l _ _ _ _ _

/-- 任意一列递增的峰编号均可每步三段地连续交接。
对每个 N，所有充分晚的状态都由某个 n≥N 的三峰交接解释。 -/
theoremₛ peaks_l (a : Strict_l p) :
    ∃ f, Full_l f ∧ Within_l (fun _ => 3) f ∧
      ∀ N, ∃ b, ∀ t, b ≤ t → ∃ n, N ≤ n ∧
        Phase_l (p n) (p (n+1)) (p (n+2)) (Gone_l f t) := by
  let A n := Hold_l (p n) (p (n+1))
  let D n := Phase_l (p n) (p (n+1)) (p (n+2))
  have next (n : Nat) : p n < p (n+1) := a _ _ (Nat.lt_succ_self _)
  have early : Early_l (A 0) := by
    refine ⟨peak_l (p (0+1)),fun i v => ?_⟩
    have w := ordered_l (next 0)
    unfold A Hold_l Waiting_l TwoPieces_l at v
    omega
  have advance n : A n ≠ A (n+1) := by
    have l := before_l (next n)
    have u := ordered_l (next n)
    have old : ¬ A n (peak_l (p n)) := by
      unfold A Hold_l Waiting_l TwoPieces_l
      omega
    exact fun e => old (e.symm ▸ (show A (n+1) (peak_l (p n)) from Or.inl u))
  have all i : ∃ n, A n i := by
    refine ⟨i,Or.inl ?_⟩
    exact Nat.lt_of_le_of_lt (Nat.le_trans (a.high_l i) (starts_l.high_l _)) (first_l _)
  have link n : Link_l (D n) (A n) (A (n+1)) := phase_l (next n) (next (n+1))
  obtain ⟨f,pf,w⟩ := chain_l A D early advance all link
  obtain ⟨r,v⟩ := w 0
  have late t (h : r ≤ t) : Pieces_l (Gone_l f t) 3 := by
    obtain ⟨_,_,z⟩ := v t h
    exact Phase_l.pieces_l z
  obtain ⟨g,pg,h,same⟩ := sort_first_l pf late
  refine ⟨g,pg,h,fun N => ?_⟩
  obtain ⟨s,u⟩ := w N
  refine ⟨r+s,fun t l => ?_⟩
  rw [same _ (by omega)]
  exact u _ (by omega)

end YesMetaZFC.SetTheory.Supertasks.Peak
