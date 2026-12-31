import YesMetaZFC.Model.SetTheory.Supertasks.GammaScale

/-! # 有界函数族的共同命中与下密度零

把基数比较写成同一指标类型上的量词式。前一段二倍放大是
Monin–Nies, Muchnik degrees and cardinal characteristics, Lemma 4.3(i)
的命中形式。最后一步让所有固定精度共用一张区间表。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical
universe u

def alphabet_l (n : Nat) : Nat := 2^(2^n)

/-- 对应 |I| < 𝔡(≠*, h)。 -/
defₛ Hit_l (I : Type u) (h : Plan) : Prop :=
  ∀ Y : I → Plan, (∀ i n, Y i n < h n) →
    ∃ X : Plan, ∀ i, Often_l (fun n => X n = Y i n)

defₛ Zero_l (X Y : Bits) : Prop :=
  ∀ p : Nat, Often_l (fun n => p * tally_l (fun j => X j ↔ Y j) n ≤ n)

/-- 对应 |I| < 𝔡(0)。 -/
defₛ CommonZero_l (I : Type u) : Prop :=
  ∀ Y : I → Bits, ∃ X : Bits, ∀ i, Zero_l X (Y i)

variable {I : Type u}

theoremₛ Hit_l.double_l {h : Plan} (hit : Hit_l I h)
    (mono : ∀ n, h n ≤ h (n+1)) (q : I → I × I) (onto : Function.Surjective q) :
    Hit_l I (fun n => h (2*n)) := by
  intro Y fits
  let u (i : I) n := if n%2 = 0 then Y (q i).1 (n/2) else Y (q i).2 (n/2)
  have fit i n : u i n < h n := by
    unfold u
    split
    · exact Nat.lt_of_lt_of_eq (fits _ _) (congrArg h (by omega))
    · exact Nat.lt_of_lt_of_le (fits _ _) (Nat.le_trans (mono _) (Nat.le_of_eq (congrArg h (by omega))))
  obtain ⟨X,a⟩ := hit u fit
  by_cases even : ∀ i, Often_l (fun n => X (2*n) = Y i n)
  · exact ⟨fun n => X (2*n),even⟩
  have miss : ∃ i, ¬ Often_l (fun n => X (2*n) = Y i n) :=
    Classical.byContradiction fun no => even fun i => Classical.byContradiction fun bad =>
      no ⟨i,bad⟩
  obtain ⟨i,bad⟩ := miss
  obtain ⟨b,no⟩ := not_often_l bad
  refine ⟨fun n => X (2*n+1),fun j m => ?_⟩
  obtain ⟨k,e⟩ := onto (i,j)
  obtain ⟨n,l,ok⟩ := a k (2*(b+m))
  simp only [u,e] at ok
  split at ok
  · exact (no (n/2) (by omega) (by rw [show 2*(n/2) = n by omega]; exact ok)).elim
  · exact ⟨n/2,by omega,by dsimp only; rw [show 2*(n/2)+1 = n by omega]; exact ok⟩

theoremₛ alphabet_le_l {n m} (l : n ≤ m) : alphabet_l n ≤ alphabet_l m :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) l)

theoremₛ Hit_l.amplify_l (hit : Hit_l I alphabet_l)
    (q : I → I × I) (onto : Function.Surjective q) (t : Nat) :
    Hit_l I (fun n => alphabet_l (2^t*n)) := by
  induction t with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using hit
  | succ t ih =>
    have a := ih.double_l (fun n => alphabet_le_l
      (Nat.mul_le_mul_left _ (Nat.le_succ n))) q onto
    simpa only [Nat.pow_succ,Nat.mul_assoc] using a

/-- 各排只需从第二格开始满足大小限制。 -/
theoremₛ Hit_l.rows_l (hit : Hit_l I alphabet_l)
    (q : I → I × I) (onto : Function.Surjective q)
    (Y : I → Nat → Plan) (c : Plan)
    (fit : ∀ i t j, 0 < j → Y i t j < alphabet_l (2^(c t)*j)) :
    ∃ X : Nat → Plan, ∀ t i, Often_l (fun j => X t j = Y i t j) := by
  refine Classical.axiomOfChoice (r := fun t (X : Plan) => ∀ i, Often_l (fun j => X j = Y i t j)) ?_
  intro t
  obtain ⟨X,a⟩ := hit.amplify_l q onto (c t) (fun i j => if 0 < j then Y i t j else 0)
    (fun i j => by split; exact fit _ _ _ ‹_›; exact Nat.two_pow_pos _)
  refine ⟨X,fun i b => ?_⟩
  obtain ⟨j,h,e⟩ := a i (b+1)
  exact ⟨j,by omega,by simpa only [ite_eq_left (show 0 < j by omega)] using e⟩

noncomputable def word_l (P : Bits) (k : Nat) := code_l (fun j _ => P j) k 0

theoremₛ unpack_l {P Q : Bits} {k} (e : word_l P k = word_l Q k) :
    ∀ i, i < k → (P i ↔ Q i) := by
  intro i l
  let T (j x : Nat) := if x = 0 then P j else Q j
  have a n : code_l T n 0 = code_l (fun j _ => P j) n 0 ∧
      code_l T n 1 = code_l (fun j _ => Q j) n 0 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp only [code_l,ih.1,ih.2,T,ite_true,Nat.one_ne_zero,ite_false,and_self]
  have eq := (a (k)).1.trans (e.trans (a (k)).2.symm)
  simpa [T] using code_agree_l eq i l

theoremₛ short_l {P : Bits} {m n} (off : ∀ j, m ≤ j → j < n → ¬ P j) :
    tally_l P n ≤ m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases l : m ≤ n
    · rw [tally_l,ite_eq_right (off _ l (Nat.lt_succ_self n)),Nat.add_zero]
      exact ih fun i u h => off i u (Nat.lt_succ_of_lt h)
    · have b := tally_mono_l (P := P) (Q := fun _ => True) (fun _ _ _ => trivial) (n := n+1)
      rw [tally_full_l] at b
      omega

defₛ Inside_l (k x : Nat) := stop_l (k-1) ≤ x ∧ x < stop_l k

theoremₛ Inside_l.unique_l {k a x} (h : Inside_l k x) (g : Inside_l a x) : k = a := by
  have le {i j} (r : Inside_l i x) (s : Inside_l j x) : j ≤ i :=
    Nat.le_of_not_lt fun v => Nat.not_lt_of_ge
      (Nat.le_trans (stop_le_l (show i ≤ j-1 by omega)) s.1) r.2
  exact Nat.le_antisymm (le g h) (le h g)

/-- 比下密度零更强。每排无穷多次逐位给出目标在整块上的补。 -/
theoremₛ Hit_l.blocks_l (hit : Hit_l I alphabet_l)
    (q : I → I × I) (onto : Function.Surjective q) (Y : I → Bits) :
    ∃ X : Bits, ∀ i t, Often_l (fun j => ∀ x, Inside_l (row_l t j) x → ¬ (X x ↔ Y i x)) := by
  let v (i : I) t j := word_l (Y i) (stop_l (row_l t j))
  obtain ⟨g,good⟩ := hit.rows_l q onto v (fun t => t+3)
    (fun i t j h => Nat.lt_of_lt_of_le (code_lt_l _ _ _)
      (Nat.pow_le_pow_right (by decide) (stop_row_le_l t h)))
  let X x := ∃ t j i, Inside_l (row_l t j) x ∧ g t j = v i t j ∧ ¬ Y i x
  refine ⟨X,fun i t b => ?_⟩
  obtain ⟨j,h,e⟩ := good t i b
  refine ⟨j,h,fun x l agree => ?_⟩
  have neg : ¬ Y i x := by
    intro pos
    obtain ⟨s,m,k,u,a,no⟩ := agree.mpr pos
    obtain ⟨rfl,rfl⟩ := row_unique_l (u.unique_l l)
    exact no ((unpack_l (P := Y i) (Q := Y k) (e.symm.trans a) x l.2).mp pos)
  exact neg (agree.mp ⟨t,j,i,l,e,neg⟩)

/-- 若 |I| < 𝔡(≠*, 2^(2^n)) 且指标类型能吸收有序对，则 |I| < 𝔡(0)。 -/
theoremₛ Hit_l.common_zero_l (hit : Hit_l I alphabet_l)
    (q : I → I × I) (onto : Function.Surjective q) : CommonZero_l I := by
  intro Y
  obtain ⟨X,a⟩ := hit.blocks_l q onto Y
  refine ⟨X,fun i p b => ?_⟩
  obtain ⟨j,h,op⟩ := a i p b
  have l : b ≤ stop_l (row_l p j) := Nat.le_trans h (Nat.le_of_lt
    (Nat.lt_trans (row_large_l p j) (stop_large_l _)))
  refine ⟨_,l,Nat.le_trans (Nat.mul_le_mul (show p ≤ 2^(p+1) by
    have := Nat.lt_two_pow_self (n := p+1); omega)
    (short_l (P := fun x => X x ↔ Y i x) (fun x u v => op x ⟨u,v⟩))) ?_⟩
  exact Nat.le_of_eq (stop_ratio_l _ _).symm

end YesMetaZFC.SetTheory.Supertasks.Gamma
