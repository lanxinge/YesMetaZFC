import YesMetaZFC.Model.SetTheory.Supertasks.GammaCofinality

/-! # 保持最小势仍可破坏双目标覆盖

若目标与全零列不是下密度零，就在见证中强制出现正下密度的 1。
只在刚好达不到配额时补位。补位的代价可以由原先的一致位数控制。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical
universe u

noncomputable def filled_l (X : Bits) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => filled_l X p n + if X n ∨ p * filled_l X p n ≤ n then 1 else 0

defₛ fill_l (X : Bits) (p : Nat) : Bits := fun n => X n ∨ p * filled_l X p n ≤ n

theoremₛ filled_count_l (X : Bits) (p n : Nat) :
    tally_l (fill_l X p) n = filled_l X p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally_l,ih,filled_l]
    unfold fill_l
    split <;> rfl

theoremₛ filled_bound_l (X : Bits) {p : Nat} (pos : 0 < p) (n : Nat) :
    n ≤ p * filled_l X p n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [filled_l,Nat.mul_add]
    split
    · rw [Nat.mul_one]; omega
    · rw [Nat.mul_zero]; omega

theoremₛ filled_agree_l (X Y : Bits) (p n : Nat) :
    agree_l (fill_l X p) Y n + agree_l (fun _ => False) Y n ≤
      2*agree_l X Y n + filled_l X p n := by
  rw [← filled_count_l]
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold agree_l at *
    have sub : X n → fill_l X p n := fun t => Or.inl t
    simp only [tally_l]
    by_cases x : X n <;> by_cases y : Y n <;> by_cases z : fill_l X p n <;>
      simp [x,y,z] at sub ih ⊢ <;> omega

theoremₛ fill_cost_l {Y : Bits} {p b : Nat} (pos : 0 < p)
    (lo : ∀ n, b ≤ n → n ≤ p*agree_l (fun _ => False) Y n) (X : Bits) (n : Nat) :
    agree_l (fill_l X p) Y n ≤ 2*agree_l X Y n + b+1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases fast : n < b
    · have h := tally_compl_l (fun i => fill_l X p i ↔ Y i) (n+1)
      unfold agree_l; omega
    by_cases low : p*filled_l X p n ≤ n
    · have d := Nat.le_of_mul_le_mul_left (Nat.le_trans low (lo n (by omega))) pos
      have h := filled_agree_l X Y p n
      unfold agree_l at *
      simp only [tally_l]
      split <;> split <;> omega
    · have e : fill_l X p n ↔ X n := or_iff_left low
      unfold agree_l at *
      simp only [tally_l,e]
      split <;> omega

theoremₛ fill_preserves_l {Y X : Bits} {p b : Nat} (pos : 0 < p)
    (lo : ∀ n, b ≤ n → n ≤ p*agree_l (fun _ => False) Y n)
    (h : Zero_l X Y) : Zero_l (fill_l X p) Y := by
  intro d a
  obtain ⟨n,l,v⟩ := h (4*d) (a+2*(d*(b+1)))
  refine ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_left d
    (fill_cost_l pos lo X n)) ?_⟩
  rw [Nat.add_assoc,Nat.mul_add,Nat.mul_left_comm d 2]
  change 4*d*agree_l X Y n ≤ n at v
  rw [Nat.mul_assoc] at v
  omega

theoremₛ no_ones_l (X : Bits) {p : Nat} (pos : 0 < p) :
    ¬ Zero_l (fill_l X p) (fun _ => True) := by
  intro low
  obtain ⟨n,l,e⟩ := low (2*p) 1
  have h := filled_bound_l X pos n
  simp only [iff_true,filled_count_l,Nat.mul_assoc] at e
  omega

theoremₛ no_self_l (Y : Bits) : ¬ Zero_l Y Y := by
  intro h
  obtain ⟨n,p,e⟩ := h 2 1
  simp only [iff_self,tally_full_l] at e
  omega

defₛ ManyTargets_l {I : Type u} (F : I → Bits) : Prop :=
  ∀ Y Z : Bits, ∃ i, Zero_l (F i) Y ∧ Zero_l (F i) Z

/-- 从任意逐个覆盖族出发，只做可数次复制，得到连指定的一对目标
（全零列和全一列）都不能同时覆盖的逐个覆盖族。 -/
theoremₛ break_pairs_l {I : Type u} {F : I → Bits} (h : CoversZero_l F) :
    ∃ H : I × Nat → Bits, CoversZero_l H ∧ ¬ ManyTargets_l H := by
  let H (w : I × Nat) : Bits := if w.2 = 0 then fun _ => False else fill_l (F w.1) w.2
  refine ⟨H,fun Y => ?_,fun both => ?_⟩
  · obtain ⟨i,e⟩ := h Y
    by_cases v : Zero_l (fun _ => False) Y
    · exact ⟨(i,0),v⟩
    have u : ∃ p : Nat, ¬ Often_l (fun n => p*agree_l (fun _ => False) Y n ≤ n) :=
      Classical.byContradiction fun no => v fun p => Classical.byContradiction fun bad =>
        no ⟨p,bad⟩
    obtain ⟨p,q⟩ := u
    obtain ⟨b,g⟩ := not_often_l q
    have pos : 0 < p := Nat.zero_lt_of_ne_zero fun z => g b (Nat.le_refl _)
      (by rw [z,Nat.zero_mul]; exact Nat.zero_le _)
    exact ⟨(i,p),by simpa only [H,Nat.ne_of_gt pos,ite_false] using
      fill_preserves_l pos (fun n (l : b ≤ n) => Nat.le_of_not_ge (g n l)) e⟩
  · obtain ⟨⟨i,p⟩,a,b⟩ := both (fun _ => False) (fun _ => True)
    by_cases e : p = 0
    · subst p
      exact no_self_l _ a
    · simp only [H,e,ite_false] at b
      exact no_ones_l _ (Nat.zero_lt_of_ne_zero e) b

end YesMetaZFC.SetTheory.Supertasks.Gamma
