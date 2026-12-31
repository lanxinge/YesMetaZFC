import YesMetaZFC.Model.SetTheory.Supertasks.GammaExclude

/-! # 原有的同时覆盖如何在排除可数多个方向后保留

对有限个禁用方向，若其前缀一致数在一个小初段之后都不太低，
就只可能改动那一小段及其余方向的稀疏保留位。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
open Urn Masks Energy Classical

defₛ Controlled_l (X Z Y B : Bits) (w : Nat) : Prop :=
  ∀ k r a : Nat, ∃ n v, a ≤ n ∧ r*(agree_l Z Y n + v) ≤ n ∧
    ∀ j, j < k → ¬ B j → ∀ m, m < n → m ≤ v+w*agree_l X (positive_l j) m

defₛ Safe_l (X Y B : Bits) (w : Nat) := Controlled_l X X Y B w

variable {p n w k v : Nat} {X B Y E : Bits}

theoremₛ early_l (p0 : 0 < p) (large : 4*w ≤ p)
    (good : ∀ j, j < k → ¬ B j → ∀ m, m < n → m ≤ v+w*agree_l X (positive_l j) m) :
    tally_l (Marks_l E X B p) n ≤ 2*v+1 + tally_l (ranked_l E (Multiple_l (2^k))) n := by
  let P m := m < 2*v+1
  have u : tally_l P n ≤ 2*v+1 := short_l fun _ e _ => Nat.not_lt_of_ge e
  apply Nat.le_trans _ (Nat.add_le_add_right u (tally_l (ranked_l E (Multiple_l (2^k))) n))
  let T m := P m ∨ ranked_l E (Multiple_l (2^k)) m
  apply Nat.le_trans _ (tally_cover_l (P := T) (fun _ h => h) n)
  apply tally_mono_l
  rintro m l ⟨j,g,edit,⟨i,e⟩,small⟩
  by_cases q : j < k
  · left
    have h := good j q g m l
    have f := Nat.le_trans (Nat.mul_le_mul_right _ large) small
    rw [Nat.mul_assoc] at f
    unfold P
    omega
  · right
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
    refine ⟨edit,p*2^a*(2*i+1),Nat.mul_pos (Nat.mul_pos p0 (Nat.two_pow_pos _)) (by omega),?_⟩
    rw [e,row_l,Nat.pow_add]
    grind

theoremₛ Controlled_l.carry_l {Z Q : Bits} (h : Controlled_l X Z Y B w)
    (p0 : 0 < p) (large : 4*w ≤ p)
    (le : ∀ m, agree_l Q Y m ≤ agree_l Z Y m + tally_l (Marks_l E X B p) m) :
    Zero_l Q Y := by
  intro r a
  obtain ⟨n,v,l,e,t⟩ := h (4*r) (8*r) (a+4*r)
  have d := Nat.le_trans (le n)
    (Nat.add_le_add_left (early_l (E := E) p0 large t) (agree_l Z Y n))
  have thin := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := 4*r))))
    (Nat.le_trans (ranked_multiple_l E (Nat.two_pow_pos _) n) (rank_le_l E n))
  refine ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_left r d) ?_⟩
  rw [Nat.mul_assoc] at thin
  rw [Nat.mul_assoc,Nat.mul_add r] at e
  rw [Nat.mul_add,Nat.mul_add r,Nat.mul_add r,Nat.mul_one,Nat.mul_left_comm r 2]
  omega

theoremₛ Safe_l.keeps_l (h : Safe_l X Y B w) (p0 : 0 < p) (large : 4*w ≤ p) :
    Zero_l (edit_l E X B p) Y :=
  Controlled_l.carry_l h p0 large (count_after_l _ _ _ _ _)

defₛ NearIndex_l (X Y : Bits) (j r : Nat) :=
  Often_l fun n => r*(agree_l X Y n + agree_l X (positive_l j) n) ≤ n

/-- 参照列可以随精度以及有限禁用清单变化。 -/
theoremₛ near_safe_l (h : ∀ k r, ∃ i, (B i ∨ k ≤ i) ∧ NearIndex_l X Y i r) :
    Safe_l X Y B 2 := by
  intro k r a
  obtain ⟨i,out,near⟩ := h k (4*r)
  obtain ⟨n,l,c⟩ := near (a+2*r*2^(i+k))
  refine ⟨n,2^(i+k)+2*agree_l X (positive_l i) n,by omega,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_add r] at c
    rw [Nat.mul_add,Nat.mul_add r,Nat.mul_left_comm r 2]
    rw [Nat.mul_assoc 2 r] at l
    omega
  intro j u g m e
  have ne : i ≠ j := by
    rintro rfl
    exact out.elim g (Nat.not_le_of_lt u)
  have d := distance_l i j X m
  have y := (correlation_l (k := i+k) (by omega) (by omega) ne m).2
  have bound : agree_l X (positive_l i) m ≤ agree_l X (positive_l i) n :=
    tally_bound_l _ (Nat.le_of_lt e)
  omega

theoremₛ away_safe_l (lo : Zero_l X Y) (h : ∀ j, ¬ NearIndex_l X Y j w) (B : Bits) :
    Safe_l X Y B w := by
  obtain ⟨b,late⟩ := Classical.axiomOfChoice fun j => not_often_l (h j)
  intro k r a
  obtain ⟨u,cap⟩ := finite_bound_l b k
  obtain ⟨n,s,l⟩ := lo (2*r*(w+1)) (a+2*r*u)
  refine ⟨n,u+w*agree_l X Y n,by omega,?_,?_⟩
  · change 2*r*(w+1)*agree_l X Y n ≤ n at l
    rw [Nat.mul_assoc,Nat.succ_mul w,Nat.mul_assoc 2 r,Nat.mul_add r] at l
    rw [Nat.mul_assoc 2 r] at s
    rw [Nat.mul_add,Nat.mul_add r]
    omega
  intro j u' _ m e
  by_cases q : b j ≤ m
  · have d := late j m q
    rw [Nat.mul_add] at d
    have v : agree_l X Y m ≤ agree_l X Y n := tally_bound_l _ (Nat.le_of_lt e)
    have x := Nat.mul_le_mul_left w v
    omega
  · have := cap j u'
    omega

private theorem uniform_l (none : ∀ i, ¬ Together_l X Y (positive_l i))
    (bounded : ¬ ∀ k r, ∃ i, k ≤ i ∧ NearIndex_l X Y i r) :
    ∃ w, ∀ j, ¬ NearIndex_l X Y j w := by
  have part : ∃ k r, ∀ i, k ≤ i → ¬ NearIndex_l X Y i r := by
    apply Classical.byContradiction
    intro no
    exact bounded fun k r => Classical.byContradiction fun stop =>
      no ⟨k,r,fun i l e => stop ⟨i,l,e⟩⟩
  obtain ⟨k,r,late⟩ := part
  have fail i : ∃ p, ¬ NearIndex_l X Y i p :=
    Classical.byContradiction fun no => none i (fun p => Classical.byContradiction fun e =>
      no ⟨p,e⟩)
  obtain ⟨p,g⟩ := Classical.axiomOfChoice fail
  obtain ⟨d,q⟩ := finite_bound_l p k
  refine ⟨r+d,fun j z => ?_⟩
  have down s (v : s ≤ r+d) : NearIndex_l X Y j s := by
    intro a
    obtain ⟨n,l,h⟩ := z a
    exact ⟨n,l,Nat.le_trans (Nat.mul_le_mul_right _ v) h⟩
  by_cases l : k ≤ j
  · exact late j l (down r (by omega))
  · have := q j (by omega)
    exact g j (down (p j) (by omega))

/-- 对每个已覆盖目标，至多需要保留一个参照编号。
此编号和最小参数可在允许集 B 给定之前选出。 -/
theoremₛ one_needed_edit_l (E : Bits) (h : Zero_l X Y) :
    ∃ i a, ∀ B : Bits, B i → ∀ p, a ≤ p → 0 < p → Zero_l (edit_l E X B p) Y := by
  by_cases near : ∃ i, Together_l X Y (positive_l i)
  · obtain ⟨i,v⟩ := near
    exact ⟨i,8,fun B ok p u q =>
      (near_safe_l (X := X) (Y := Y) (B := B)
        (fun _ r => ⟨i,Or.inl ok,v r⟩)).keeps_l q u⟩
  have none i : ¬ Together_l X Y (positive_l i) := fun e => near ⟨i,e⟩
  by_cases drift : ∀ k r, ∃ i, k ≤ i ∧ NearIndex_l X Y i r
  · refine ⟨0,8,fun B _ p u q => Safe_l.keeps_l (w := 2) (near_safe_l ?_) q u⟩
    intro k r
    obtain ⟨i,s,v⟩ := drift k r
    exact ⟨i,Or.inr s,v⟩
  obtain ⟨w,l⟩ := uniform_l none drift
  exact ⟨0,4*w,fun B _ p u q => (away_safe_l h l B).keeps_l q u⟩

theoremₛ Safe_l.backward_l (h : Safe_l (edit_l E X B p) Y B 2) (big : 16 ≤ p) :
    Zero_l X Y := by
  have pos : 0 < p := by omega
  refine Controlled_l.carry_l (w := 4) ?_ pos big (count_before_l E X B Y p)
  intro k r a
  obtain ⟨n,v,l,e,lim⟩ := h k (2*r) a
  refine ⟨n,2*v,l,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_add r] at e
    rw [Nat.mul_add,Nat.mul_left_comm r 2]
    omega
  intro j u g m q
  have t := lim j u g m q
  have z := count_after_l E X B (positive_l j) p m
  have le := Nat.le_trans (Nat.mul_le_mul_right _ big) (marks_l E X B pos m)
  omega

theoremₛ protect_l {i : Nat} (h : Zero_l X (positive_l i)) (good : B i) :
    Safe_l X (positive_l i) B 2 :=
  near_safe_l fun _ r => ⟨i,Or.inl good,h.twice_l r⟩

theoremₛ one_needed_l (h : Zero_l X Y) :
    ∃ i a, ∀ B : Bits, B i → ∀ p, a ≤ p → 0 < p → Zero_l (modify_l X B p) Y :=
  one_needed_edit_l (fun _ => True) h

/-- 只改 E 上的位时，强制保留的方向不受筛选，其余方向做精确交。 -/
theoremₛ filter_l (E X B : Bits) (big : 16 ≤ p) (i : Nat) :
    Zero_l (edit_l E X B p) (positive_l i) ↔
      Locked_l E X i ∨ (B i ∧ Zero_l X (positive_l i)) := by
  constructor
  · intro h
    by_cases b : B i
    · exact Or.inr ⟨b,(protect_l h b).backward_l big⟩
    exact Or.inl (locked_of_banned_l (by omega : 0 < p) b h)
  · rintro (v|⟨b,h⟩)
    · exact ((edits_l E X B p).bounds_l i).1 v
    · exact (protect_l h b).keeps_l (by omega) (by omega)

/-- 所有位置都可修改时，取精确交。 -/
theoremₛ intersection_l (X B : Bits) (big : 16 ≤ p) (i : Nat) :
    Zero_l (modify_l X B p) (positive_l i) ↔ B i ∧ Zero_l X (positive_l i) := by
  have no : ¬ Locked_l (fun _ => True) X i := by
    intro h
    obtain ⟨n,l,d⟩ := h 2 1
    rw [tally_full_l] at d
    omega
  exact (filter_l _ _ _ big _).trans (or_iff_right no)

end YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
