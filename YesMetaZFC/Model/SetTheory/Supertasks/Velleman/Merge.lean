import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Runs

/-! # 区间上限为 k+2 时，无穷多次至多只有 k+1 段 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Often_l (f : Plan) (k : Nat) := ∀ s, ∃ t, s ≤ t ∧ Pieces_l (Gone_l f t) k
defₛ Initial_l (P : Bits) := ∀ x y, x ≤ y → P y → P x

variable {P Q : Bits} {k m x y s t : Nat} {b f : Plan}

theoremₛ Initial_l.one_l (p : Initial_l P) : Pieces_l P 1 := by
  intro m
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,_,⟨a,no⟩,z⟩ := rank_l (Tip_l P) (Nat.lt_trans (by decide : 0 < 1) h)
  obtain ⟨j,_,⟨c,notj⟩,v⟩ := rank_l (Tip_l P) h
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact no (p _ _ l c)
  · subst j
    omega
  exact notj (p _ _ l a)

theoremₛ identity_pieces_l (n : Nat) : Pieces_l (Gone_l id n) 1 := by
  apply Initial_l.one_l
  rintro i j l ⟨j,v,rfl⟩
  exact ⟨i,Nat.lt_of_le_of_lt l v,rfl⟩

theoremₛ runs_pos_l (f : Plan) (t : Nat) (h : Pieces_l (Gone_l f (t+1)) k) :
    1 ≤ k := by
  obtain ⟨n,c⟩ := finite_bound_l f (t+1)
  have yes : Gone_l f (t+1) (f 0) := ⟨0,Nat.succ_pos _,rfl⟩
  have no : ¬ Gone_l f (t+1) n := fun ⟨i,l,e⟩ => Nat.ne_of_lt (c i l) e
  obtain ⟨i,_,⟨u,bad⟩,first⟩ := Arrival.first_l
    (P := fun j => f 0 ≤ j ∧ ¬ Gone_l f (t+1) j) ⟨Nat.le_of_lt (c _ (Nat.succ_pos _)),no⟩
  cases i with
  | zero => exact (bad ((show f 0 = 0 by omega) ▸ yes)).elim
  | succ j =>
    have prev : Gone_l f (t+1) j := Classical.byContradiction fun a =>
      first _ (Nat.lt_succ_self _) ⟨by
        have ne : f 0 ≠ j+1 := fun e => bad (e ▸ yes)
        omega,a⟩
    have e : Tip_l (Gone_l f (t+1)) j := ⟨prev,bad⟩
    have v := tally_lt_l (j := j+1) e (Nat.lt_succ_self _)
    have l := h (j+1)
    omega

theoremₛ drop_l (p : Pieces_l P (k+1)) (tip : Tip_l P x) (lost : ¬ Tip_l Q x)
    (sub : ∀ i, Tip_l Q i → Tip_l P i) : Pieces_l Q k := by
  intro m
  have l := p (m+x+1)
  have p1 : tally_l (fun i => Tip_l Q i ∨ i = x) (m+x+1) ≤ tally_l (Tip_l P) (m+x+1) := by
    apply tally_mono_l
    rintro i _ (v|rfl)
    · exact sub i v
    exact tip
  rw [tally_add_l lost,ite_eq_left (by omega : x < m+x+1)] at p1
  have v := tally_bound_l (Tip_l Q) (show m ≤ m+x+1 by omega)
  omega

theoremₛ merge_l (h : Pieces_l (Gone_l f t) (k+1))
    (l : Gone_l f t x) (center : f t = x+1) (r : Gone_l f t (x+1+1))
    (miss : ¬ Gone_l f t (x+1)) : Pieces_l (Gone_l f (t+1)) k := by
  have now : Gone_l f (t+1) (x+1) := ⟨t,Nat.lt_succ_self _,center⟩
  have keep i (v : Gone_l f t i) : Gone_l f (t+1) i :=
    (gone_succ_l _ _ _).mpr (Or.inl v)
  apply drop_l h (x := x) ⟨l,miss⟩ (fun a => a.2 now)
  rintro i ⟨v,no⟩
  rcases (gone_succ_l _ _ _).mp v with q|e
  · exact ⟨q,fun bad => no (keep _ bad)⟩
  rw [e,center] at no
  exact (no (keep _ r)).elim

theoremₛ Within_l.pos_l (h : Within_l b f) (n : Nat) : 1 ≤ b (n+1) :=
  runs_pos_l f n (h _)

theoremₛ Within_l.identity_l (pos : ∀ n, 1 ≤ b (n+1)) : Within_l b id := by
  intro n
  cases n with
  | zero => exact empty_pieces_l _ _
  | succ n => exact (identity_pieces_l _).weaken_l (pos _)

theoremₛ Within_l.often_l (h : Within_l b f) (no : ¬ Escapes_l b) :
    ∃ k, Often_l f (k+1) := by
  apply Classical.byContradiction
  intro bad
  refine no (fun k => ?_)
  have fail : ¬ Often_l f (k+1) := fun p => bad ⟨k,p⟩
  unfold Often_l at fail
  apply Classical.byContradiction
  intro u
  exact fail fun s => Classical.byContradiction fun v =>
    u ⟨s,fun t l => Nat.le_of_not_gt fun r =>
      v ⟨t,l,(h t).weaken_l (by omega)⟩⟩

theoremₛ gone_later_l (l : s ≤ t) (v : Gone_l f s i) : Gone_l f t i := by
  obtain ⟨j,u,e⟩ := v
  exact ⟨j,Nat.lt_of_lt_of_le u l,e⟩

/-- 一旦看到了下标 0，若还能看到空隙，就等这个有限前段的最后
一个空隙填上。该步必然合并两个区间。 -/
theoremₛ often_drop_l (π : Hotel.Full_l f) (h : Within_l (fun _ => k+2) f) :
    Often_l f (k+1) := by
  intro s
  obtain ⟨d,e⟩ := π.2 0
  let b := s+d+1
  have start : Gone_l f b 0 := ⟨d,by unfold b; omega,e⟩
  by_cases already : Initial_l (Gone_l f b)
  · exact ⟨b,by unfold b; omega,already.one_l.weaken_l (by omega)⟩
  have gap : ∃ x y, x ≤ y ∧ Gone_l f b y ∧ ¬ Gone_l f b x := by
    apply Classical.byContradiction
    exact fun no => already fun x y l a => Classical.byContradiction fun v =>
      no ⟨x,y,l,a,v⟩
  obtain ⟨x,y,xy,yes,no⟩ := gap
  obtain ⟨n,a⟩ := bounds_l π y
  let ready t := ∀ i, i ≤ y → Gone_l f t i
  obtain ⟨t,_,done,first⟩ := Arrival.first_l (P := ready) (a n (Nat.le_refl _))
  have late : b < t := Nat.lt_of_not_ge fun l => no (gone_later_l l (done _ xy))
  cases t with
  | zero => omega
  | succ t =>
    have prev : ¬ ready t := first _ (Nat.lt_succ_self _)
    have missing : ¬ Gone_l f t (f t) := fun ⟨i,l,v⟩ => Nat.ne_of_lt l (π.1 v)
    have le : f t ≤ y := Nat.le_of_not_gt fun l =>
      prev fun i u => Or.resolve_right ((gone_succ_l _ _ _).mp (done i u)) (by omega)
    have move : ∀ i, i ≤ y → i ≠ f t → Gone_l f t i :=
      fun i u q => Or.resolve_right ((gone_succ_l _ _ _).mp (done i u)) q
    have before : b ≤ t := by omega
    have lo : 0 < f t := Nat.pos_of_ne_zero fun w =>
      missing (w.symm ▸ gone_later_l before start)
    have hi : f t < y := Nat.lt_of_le_of_ne le fun w =>
      missing (w.symm ▸ gone_later_l before yes)
    let i := f t - 1
    have eq : f t = i+1 := by unfold i; omega
    refine ⟨t+1,by unfold b at before; omega,merge_l (h t) (x := i) ?_ eq ?_ ?_⟩
    · exact move _ (by omega) (by omega)
    · exact move _ (by omega) (by omega)
    rw [← eq]
    exact missing

end YesMetaZFC.SetTheory.Supertasks.Velleman
