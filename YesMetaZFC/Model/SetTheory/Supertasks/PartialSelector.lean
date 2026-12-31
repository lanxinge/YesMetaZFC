import YesMetaZFC.Model.SetTheory.Supertasks.MaskCover
import YesMetaZFC.Model.SetTheory.Supertasks.EventCode

/-! # EDfin 的星一致数与无限局部选择

按 Hrušák、Meza-Alcántara、Minami 的选择子判据，在指标类型上
给出两向换算。反向只需能容纳有限串和一个自然数。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Selectors
open Urn Masks Classical
universe u

/-- 任何这个大小的无限目标族都能由同一个窄集逐一无限命中。 -/
defₛ Small_l (I : Type u) : Prop :=
  ∀ A : I → Mask, (∀ i, Infinite_l (A i)) →
    ∃ D : Mask, Narrow_l D ∧ ∀ i, Infinite_l (fun k j => A i k j ∧ D k j)

/-- 任意一致逐行有界的部分请求族都有同一个选择子，
在每个请求自己的无限定义域上命中无穷多次。 -/
defₛ Predict_l (I : Type u) : Prop :=
  ∀ (P : I → Bits) (v : I → Plan) (b : Plan),
    (∀ i, Often_l (P i)) → (∀ i n, P i n → v i n ≤ b n) →
      ∃ g : Plan, ∀ i, Often_l (fun n => P i n ∧ g n = v i n)

defₛ Split_l (I : Type u) : Prop :=
  ∀ P : I → Bits, (∀ i, Often_l (P i)) →
    ∃ B : Bits, ∀ i, Often_l (fun n => P i n ∧ B n) ∧ Often_l (fun n => P i n ∧ ¬ B n)

variable {I : Type u}

theoremₛ Predict_l.small_l (p : Predict_l I) : Small_l I := by
  intro A inf
  let P i k := ∃ j, j < k+1 ∧ A i k j
  have pick i k : ∃ j, P i k → j < k+1 ∧ A i k j := by
    by_cases h : P i k
    · exact h.imp fun _ q _ => q
    · exact ⟨0,fun u => (h u).elim⟩
  obtain ⟨v,h⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice (pick i)
  obtain ⟨g,t⟩ := p P v id inf (fun i k u => Nat.le_of_lt_succ (h i k u).1)
  refine ⟨fun k j => j = g k,⟨1,fun k => ?_⟩,fun i => (t i).mono_l ?_⟩
  · have m := Energy.sum_single_l (g k) (k+1)
    rw [Energy.sum_bit_l] at m
    exact Int.ofNat_le.mp m
  · rintro k ⟨a,b⟩
    exact ⟨v i k,(h i k a).1,(h i k a).2,b.symm⟩

private defₛ Rising_l (f : Plan) : Prop := ∀ i j, i < j → f i < f j

private theorem Rising_l.high_l {f} (r : Rising_l f) (n) : n ≤ f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (r _ _ (Nat.lt_succ_self n))

private theorem Rising_l.lower_l {f} (r : Rising_l f) {n m} (l : f n ≤ f m) : n ≤ m :=
  Nat.le_of_not_lt fun a => Nat.not_le_of_lt (r _ _ a) l

private theorem inside_l {P : Bits} (h : Often_l P) :
    ∃ g : Plan, Rising_l g ∧ ∀ n, P (g n) := by
  obtain ⟨g,p⟩ := Infinitely_l.enumerate_l (c := P) h
  exact ⟨g,fun i j l => (p (j+1)).increasing_l l (Nat.lt_succ_self _),
    fun n => (p (n+1) _ (Nat.lt_succ_self _)).1⟩

private def branch_l (g : I → Plan) : List I → Plan
  | [] => id
  | i::l => branch_l g l ∘ g i

private theorem branch_rise_l {g : I → Plan} (p : ∀ i, Rising_l (g i)) (l : List I) :
    Rising_l (branch_l g l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact fun n m t => ih _ _ (p i _ _ t)

theoremₛ Small_l.reduce_l {A : Type u} (p : Small_l I) (q : I → A) (onto : Function.Surjective q) :
    Small_l A := by
  intro W w
  obtain ⟨D,d,e⟩ := p (fun i => W (q i)) (fun i => w _)
  refine ⟨D,d,fun a => ?_⟩
  obtain ⟨i,rfl⟩ := onto a
  exact e i

/-- 若一族无限行集不可分裂，就在它的所有有限次递归抽取上，
逐一要求同一个窄集命中所有固定列。递归抽取会逐列用尽其宽度。 -/
theoremₛ split_of_small_l (p : Small_l (List I × Nat)) : Split_l I := by
  intro P inf
  obtain ⟨g,ok⟩ := Classical.axiomOfChoice fun i => inside_l (inf i)
  let F := branch_l g
  have rise (l : List I) : Rising_l (F l) := branch_rise_l (fun i => (ok i).1) _
  let W (z : List I × Nat) (k j : Nat) := j = z.2 ∧ ∃ n, F z.1 n = k
  have wide z : Infinite_l (W z) := by
    intro b
    let n := b+z.2
    have l := (rise z.1).high_l n
    exact ⟨F z.1 n,Nat.le_trans (Nat.le_add_right _ _) l,z.2,
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) l),rfl,n,rfl⟩
  obtain ⟨D,⟨m,bound⟩,hit⟩ := p W wide
  apply Classical.byContradiction
  intro no
  have fill (s : Nat) :
      ∃ (l : List I) (k : Nat), ∀ n, k ≤ n → ∀ j, j < s → D (F l n) j := by
    induction s with
    | zero => exact ⟨[],0,fun _ _ _ v => (Nat.not_lt_zero _ v).elim⟩
    | succ s ih =>
      obtain ⟨l,b,prev⟩ := ih
      let B (n : Nat) := D (F l n) s
      have yes i : Often_l (fun n => P i n ∧ B n) := by
        intro n
        obtain ⟨k,e,j,_,⟨eq,v,t⟩,a⟩ := hit (i::l,s) (F l n)
        change j = s at eq
        change F l (g i v) = k at t
        subst j k
        exact ⟨g i v,(rise l).lower_l e,(ok i).2 v,a⟩
      have some : ∃ i, ¬ Often_l (fun n => P i n ∧ ¬ B n) := by
        apply Classical.byContradiction
        exact fun bad => no ⟨B,fun i => ⟨yes i,Classical.byContradiction fun v => bad ⟨i,v⟩⟩⟩
      obtain ⟨i,miss⟩ := some
      obtain ⟨k,holds⟩ := Masks.not_often_l miss
      refine ⟨i::l,b+k,fun n nn j l' => ?_⟩
      have large := Nat.le_trans nn ((ok i).1.high_l n)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l') with rfl | lt
      · exact Classical.byContradiction fun off => holds (g i n) (by omega) ⟨(ok i).2 n,off⟩
      · exact prev _ (by omega : b ≤ g i n) j lt
  obtain ⟨l,k,all⟩ := fill (m+1)
  let r := F l (k+m)
  have le : m+1 ≤ r+1 := Nat.succ_le_succ
    (Nat.le_trans (Nat.le_add_left _ _) ((rise l).high_l _))
  have t : tally_l (fun _ => True) (m+1) ≤ tally_l (D r) (m+1) :=
    tally_mono_l (fun i v _ => all (k+m) (Nat.le_add_right _ _) i v)
  rw [tally_full_l] at t
  exact Nat.not_succ_le_self m (Nat.le_trans t (Nat.le_trans (tally_bound_l _ le) (bound r)))

theoremₛ Split_l.colors_l (split : Split_l I) (P : I → Bits) (inf : ∀ i, Often_l (P i)) (m : Nat) :
    ∃ c : Plan, ∀ i j, j < m → Often_l (fun n => P i n ∧ c n = j) := by
  induction m generalizing P with
  | zero => exact ⟨id,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨B,h⟩ := split P inf
    obtain ⟨g,t⟩ := ih (fun i n => P i n ∧ ¬ B n) (fun i => (h i).2)
    refine ⟨fun n => if B n then m else g n,fun i j l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · exact (h i).1.mono_l (fun _ v => ⟨v.1,ite_eq_left v.2⟩)
    · exact (t i j a).mono_l (fun _ v => ⟨v.1.1,(ite_eq_right v.1.2).trans v.2⟩)

private theorem taller_l (b : Plan) : ∃ f : Plan, Rising_l f ∧ ∀ n, b n ≤ f n := by
  let f : Plan := Nat.rec (b 0) (fun n u => u+1+b (n+1))
  have step n : f n < f (n+1) := Nat.le_add_right _ _
  refine ⟨f,?_,?_⟩
  · intro i j l
    induction j with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
      · exact step _
      · exact Nat.lt_trans (ih a) (step _)
  · rintro (_|n)
    · exact Nat.le_refl _
    · exact Nat.le_add_left _ _

theoremₛ Small_l.predict_l (small : Small_l I) (split : Split_l I) : Predict_l I := by
  intro P v b h bd
  obtain ⟨f,rise,tall⟩ := taller_l b
  let W i k j := ∃ n, P i n ∧ f n = k ∧ v i n = j
  have inf i : Infinite_l (W i) := by
    intro m
    obtain ⟨n,l,t⟩ := h i m
    exact ⟨f n,Nat.le_trans l (rise.high_l n),v i n,
      Nat.lt_succ_of_le (Nat.le_trans (bd i n t) (tall n)),n,t,rfl,rfl⟩
  obtain ⟨D,⟨m,width⟩,hit⟩ := small W inf
  let R i j n := P i n ∧ D (f n) (v i n) ∧ tally_l (D (f n)) (v i n) = j
  have enough i : Often_l (fun n => ∃ j, j < m ∧ R i j n) := by
    intro l
    obtain ⟨k,a,t,e,⟨n,p,rfl,rfl⟩,d⟩ := hit i (f l)
    exact ⟨n,rise.lower_l a,_,Nat.lt_of_lt_of_le (tally_lt_l d e) (width _),p,d,rfl⟩
  obtain ⟨a,ok⟩ := Classical.axiomOfChoice fun i =>
    Often_l.finite_l (p := R i) (enough i)
  obtain ⟨c,color⟩ := split.colors_l (fun i => R i (a i)) (fun i => (ok i).2) m
  let Q n j := D (f n) j ∧ tally_l (D (f n)) j = c n
  have choose n : ∃ j, ∀ k, Q n k → j = k := by
    by_cases yes : ∃ k, Q n k
    · obtain ⟨t,d,e⟩ := yes
      exact ⟨t,fun k v => same_rank_l d v.1 (e.trans v.2.symm)⟩
    · exact ⟨0,fun k v => (yes ⟨k,v⟩).elim⟩
  obtain ⟨g,read⟩ := Classical.axiomOfChoice choose
  refine ⟨g,fun i => (color i _ (ok i).1).mono_l ?_⟩
  rintro n ⟨⟨p,d,e⟩,z⟩
  exact ⟨p,read n _ ⟨d,e.trans z.symm⟩⟩

/-- 对无限基数，有限索引串及附加的一个自然数不增大基数。 -/
theoremₛ selector_iff_l (q : I → List I × Nat) (onto : Function.Surjective q) :
    Small_l I ↔ Predict_l I :=
  ⟨fun s => s.predict_l (split_of_small_l (s.reduce_l q onto)),Predict_l.small_l⟩

end YesMetaZFC.SetTheory.Supertasks.Selectors
