import YesMetaZFC.Model.SetTheory.Supertasks.Urn

/-! # 可数多次掩码测试与逐段平衡

每个掩码只保留指定位置。以任意前缀的保留位数为读数，误差按整个
区间的长度归一化。每个区间同时对前若干个掩码分色，色内交替取值。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Masks
open Urn Classical

abbrev Bits := Nat → Prop
abbrev Mask := Nat → Nat → Prop

/-- 前 k 个测试在给定位置的共同取值。 -/
noncomputable def code_l (T : Nat → Bits) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => 2*code_l T k x + if T k x then 1 else 0

theoremₛ code_lt_l (T : Nat → Bits) (k x : Nat) : code_l T k x < 2^k := by
  induction k with
  | zero => exact Nat.lt_succ_self _
  | succ k ih => rw [code_l,Nat.pow_succ]; split <;> omega

theoremₛ code_agree_l {T : Nat → Bits} {k x y} (e : code_l T k x = code_l T k y) :
    ∀ i, i < k → (T i x ↔ T i y) := by
  induction k with
  | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | succ k ih =>
    simp only [code_l] at e
    have same : code_l T k x = code_l T k y := by split at e <;> split at e <;> omega
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · by_cases p : T i x <;> by_cases q : T i y <;>
        simp only [p,q,ite_true,ite_false] at e ⊢ <;> first | rfl | omega
    · exact ih same i a

theoremₛ tally_disjoint_l {P Q : Bits} (apart : ∀ i, P i → ¬ Q i) (n : Nat) :
    tally_l (fun i => P i ∨ Q i) n = tally_l P n + tally_l Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases v : P n
    · simp only [tally_l,ih,v,apart n v,ite_true,ite_false,true_or]
      omega
    · simp only [tally_l,ih,v,ite_false,false_or]
      omega

theoremₛ tally_empty_l (n : Nat) : tally_l (fun _ => False) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally_l,ih]

theoremₛ tally_full_l (n : Nat) : tally_l (fun _ => True) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally_l,ih]

noncomputable def stripe_l (f : Nat → Nat) (x : Nat) : Prop :=
  tally_l (fun y => f y = f x) x % 2 = 0

/-- 选取每种颜色第 1、3、5……次出现的位置。每一前缀的偏差不超过 1。 -/
theoremₛ stripe_count_l (f : Nat → Nat) (a n : Nat) :
    let t := tally_l (fun x => f x = a) n
    2*tally_l (fun x => f x = a ∧ stripe_l f x) n = t + t%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    by_cases h : f n = a
    · have eq : stripe_l f n ↔ tally_l (fun x => f x = a) n % 2 = 0 := by
        unfold stripe_l
        rw [h]
      simp only [tally_l,h,ite_true,true_and,eq]
      split <;> omega
    · simp only [tally_l,h,ite_false,false_and,Nat.add_zero]
      exact ih

/-- 允许测试是颜色类的任意并。结论同时控制所有前缀。 -/
theoremₛ balance_l (f : Nat → Nat) (P : Bits)
    (sat : ∀ i j, f i = f j → (P i ↔ P j)) (b : Nat) (bd : ∀ i, f i < b) (n : Nat) :
    let v := tally_l P n
    let m := tally_l (fun i => P i ∧ stripe_l f i) n
    v ≤ 2*m ∧ 2*m ≤ v+b := by
  let A (t i : Nat) := P i ∧ f i < t
  let B (t i : Nat) := A t i ∧ stripe_l f i
  have step t : tally_l (A t) n ≤ 2*tally_l (B t) n ∧
      2*tally_l (B t) n ≤ tally_l (A t) n+t := by
    induction t with
    | zero =>
      have e : A 0 = fun _ => False := funext fun i => propext (by simp [A])
      simp [B,e,tally_empty_l]
    | succ t ih =>
      by_cases seen : ∃ i, f i = t ∧ P i
      · obtain ⟨j,l,p⟩ := seen
        have e : A (t+1) = fun i => A t i ∨ f i = t := by
          funext i
          apply propext
          unfold A
          constructor
          · rintro ⟨v,s⟩
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with a | a
            · exact Or.inr a
            · exact Or.inl ⟨v,a⟩
          · rintro (⟨v,s⟩|q)
            · exact ⟨v,Nat.lt_succ_of_lt s⟩
            · exact ⟨(sat i j (q.trans l.symm)).mpr p,by omega⟩
        have u : B (t+1) = fun i => B t i ∨ (f i = t ∧ stripe_l f i) := by
          funext i
          by_cases v : stripe_l f i <;> simp [B,e,v]
        rw [e,u,tally_disjoint_l (P := A t) (Q := fun i => f i = t)
          (fun _ s => Nat.ne_of_lt s.2),tally_disjoint_l (P := B t)
          (Q := fun i => f i = t ∧ stripe_l f i) (fun _ s q => Nat.ne_of_lt s.1.2 q.1)]
        have q := stripe_count_l f t n
        dsimp only at q
        omega
      · have e : A (t+1) = A t := by
          refine funext fun i => propext ⟨?_,fun ⟨v,s⟩ => ⟨v,Nat.lt_succ_of_lt s⟩⟩
          rintro ⟨v,s⟩
          exact ⟨v,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s) fun a => seen ⟨i,a,v⟩⟩
        have u : B (t+1) = B t := by unfold B; rw [e]
        rw [e,u]
        omega
  have e : A b = P := funext fun i => propext (and_iff_left (bd i))
  simpa only [B,e] using step b

def size_l (k : Nat) := 2^k * 2^k

defₛ Near_l (p width x y : Nat) : Prop :=
  p * x ≤ p * y + width ∧ p * y ≤ p * x + width

theoremₛ near_of_le_l {p b w i j} (bd : p*b ≤ w) (l : i ≤ j+b) (r : j ≤ i+b) :
    Near_l p w i j := by
  have a := Nat.mul_le_mul_left p l
  have c := Nat.mul_le_mul_left p r
  rw [Nat.mul_add] at a c
  unfold Near_l
  omega

noncomputable defₛ kept_l (T X : Mask) (k n : Nat) := tally_l (fun i => T k i ∧ X k i) n

/-- 在前缀上测试，只忽略相对于整段长度趋于零的误差。 -/
defₛ Same_l (T X Y : Mask) : Prop :=
  ∀ p : Nat, ∃ b, ∀ k, b ≤ k → ∀ n, n ≤ size_l k →
    Near_l p (size_l k) (kept_l T X k n) (kept_l T Y k n)

defₛ Half_l (T X : Mask) : Prop :=
  ∀ p : Nat, ∃ b, ∀ k, b ≤ k → ∀ n, n ≤ size_l k →
    Near_l p (size_l k) (2*kept_l T X k n) (tally_l (T k) n)

defₛ Eventual_l (r s : Bits) : Prop := ∃ b, ∀ k, b ≤ k → (r k ↔ s k)

noncomputable def lines_l (T : Nat → Mask) : Mask :=
  fun k => stripe_l (code_l (fun i => T i k) k)

noncomputable def encode_l (D : Mask) (r : Bits) : Mask :=
  fun k i => if r k then D k i else ¬ D k i

theoremₛ kept_complement_l (T D : Mask) (k n : Nat) :
    kept_l T D k n + tally_l (fun i => T k i ∧ ¬ D k i) n = tally_l (T k) n := by
  unfold kept_l
  rw [← tally_disjoint_l (fun _ a b => b.2 a.2)]
  have eq : (fun i => T k i ∧ D k i ∨ T k i ∧ ¬ D k i) = T k := by
    funext i
    by_cases v : D k i <;> simp [v]
  rw [eq]

theoremₛ encoded_count_l (T D : Mask) (r : Bits) (k n : Nat) :
    (r k → kept_l T (encode_l D r) k n = kept_l T D k n) ∧
    (¬ r k → kept_l T (encode_l D r) k n + kept_l T D k n = tally_l (T k) n) := by
  constructor
  · intro v
    simp [kept_l,encode_l,v]
  · intro v
    simpa only [kept_l,encode_l,v,ite_false] using
      (Nat.add_comm _ _).trans (kept_complement_l T D k n)

theoremₛ Half_l.encode_l {T D : Mask} (h : Half_l T D) (r : Bits) :
    Half_l T (Masks.encode_l D r) := by
  intro p
  obtain ⟨b,ok⟩ := h p
  refine ⟨b,fun k l n t => ?_⟩
  have sel := encoded_count_l T D r k n
  by_cases v : r k
  · rw [sel.1 v]
    exact ok k l n t
  have e := congrArg (p * ·) (sel.2 v)
  rw [Nat.mul_add] at e
  have z := ok k l n t
  unfold Near_l at *
  rw [Nat.mul_left_comm p 2] at z ⊢
  omega

theoremₛ Half_l.same_l {T X Y} (p : Half_l T X) (q : Half_l T Y) : Same_l T X Y := by
  intro m
  obtain ⟨b,h⟩ := p m
  obtain ⟨c,g⟩ := q m
  refine ⟨b+c,fun k l n t => ?_⟩
  have e := h k (by omega) n t
  have f := g k (by omega) n t
  unfold Near_l at *
  rw [Nat.mul_left_comm m 2] at e f
  omega

theoremₛ half_l (T : Nat → Mask) (j : Nat) : Half_l (T j) (lines_l T) := by
  intro p
  refine ⟨j+1+p,fun k l n _ => ?_⟩
  have m := balance_l (code_l (fun i => T i k) k) (T j k)
    (fun _ _ e => code_agree_l e j (by omega)) (2^k) (code_lt_l _ _) n
  dsimp only at m
  have b : p * 2^k ≤ size_l k :=
    Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := k); omega)
  exact near_of_le_l b m.2 (Nat.le_trans m.1 (Nat.le_add_right _ _))

theoremₛ majority_l (T : Nat → Mask) (k n : Nat) :
    n ≤ 2*tally_l (lines_l T k) n := by
  have h := balance_l (code_l (fun i => T i k) k) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (2^k) (code_lt_l _ _) n
  simpa only [tally_full_l,true_and,lines_l] using h.1

theoremₛ reads_l (D : Mask) (r : Bits) (k n : Nat) :
    kept_l D (encode_l D r) k n = if r k then tally_l (D k) n else 0 := by
  by_cases v : r k <;> simp [kept_l,encode_l,v,tally_empty_l]

theoremₛ detects_l (T : Nat → Mask) (r s : Bits) :
    Same_l (lines_l T) (encode_l (lines_l T) r) (encode_l (lines_l T) s) ↔ Eventual_l r s := by
  constructor
  · intro same
    obtain ⟨b,p⟩ := same 3
    refine ⟨b,fun k l => ?_⟩
    have e := p k l (size_l k) (Nat.le_refl _)
    have t := majority_l T k (size_l k)
    have pos : 0 < size_l k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    rw [reads_l,reads_l] at e
    unfold Near_l at e
    by_cases v : r k <;> by_cases w : s k <;>
      simp only [v,w,ite_true,ite_false] at e ⊢ <;> first | rfl | omega
  · rintro ⟨b,p⟩ m
    refine ⟨b,fun k l n _ => ?_⟩
    rw [reads_l,reads_l]
    have e := p k l
    by_cases v : r k
    · rw [ite_eq_left v,ite_eq_left (e.mp v)]
      unfold Near_l
      omega
    · rw [ite_eq_right v,ite_eq_right (fun h => v (e.mpr h))]
      unfold Near_l
      omega

/-- 任意预给的可数个掩码对所有消息看到同一个半数读数。
新增一个共同掩码后，能区分恰好所有相差无穷多位的消息。 -/
theoremₛ hidden_l (T : Nat → Mask) :
    ∃ (X : Bits → Mask) (D : Mask),
      (∀ j r, Half_l (T j) (X r)) ∧
      (∀ j r s, Same_l (T j) (X r) (X s)) ∧
      ∀ r s, Same_l D (X r) (X s) ↔ Eventual_l r s :=
  ⟨encode_l (lines_l T),lines_l T,fun j r => (half_l T j).encode_l r,
    fun j r s => ((half_l T j).encode_l r).same_l ((half_l T j).encode_l s),detects_l T⟩

end YesMetaZFC.SetTheory.Supertasks.Masks
