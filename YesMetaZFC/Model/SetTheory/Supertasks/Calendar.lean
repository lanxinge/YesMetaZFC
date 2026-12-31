import YesMetaZFC.Model.SetTheory.Supertasks.UrnAnalytic

/-! # 稀疏的例外轮次

其余时刻严格按原题，第 n 次就取第 n 个球（均从零数起）。
若下一例外球尚不可取，则该处的全部早期欠账都已清零。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ Calendar_l (h : Plan) : Prop := ∀ i j, i < j → h i < h j
defₛ Fixed_l (h r : Plan) : Prop := ∀ x, (∀ i, h i ≠ x) → r x = x
defₛ Barrier_l (h : Plan) (k : Nat) : Prop := 10*(h k+1) ≤ h (k+1)
defₛ Open_l (h : Plan) : Prop := ∀ k, h (k+1) < 10*(h k+1)

variable {h r : Plan} {i j k x n : Nat}

theoremₛ Calendar_l.le_l (u : Calendar_l h) (l : i ≤ j) : h i ≤ h j := by
  rcases Nat.eq_or_lt_of_le l with rfl | a
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (u _ _ a)

theoremₛ Calendar_l.high_l (u : Calendar_l h) (i : Nat) : i ≤ h i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (u _ _ (Nat.lt_succ_self i))

theoremₛ Calendar_l.inj_l (u : Calendar_l h) : Function.Injective h := by
  intro i j e
  rcases Nat.lt_trichotomy i j with l | a | l
  · exact (Nat.ne_of_lt (u _ _ l) e).elim
  · exact a
  · exact (Nat.ne_of_lt (u _ _ l) e.symm).elim

theoremₛ Calendar_l.hole_l (u : Calendar_l h) (low : h k < x) (high : x < h (k+1)) :
    ∀ i, h i ≠ x := by
  intro i e
  by_cases b : i ≤ k
  · have a := u.le_l b
    omega
  · have a := u.le_l (by omega : k+1 ≤ i)
    omega

theoremₛ barrier_bound_l (u : Calendar_l h) (legal : Legal_l 10 r) (fixed : Fixed_l h r)
    (stop : Barrier_l h k) (l : i ≤ h k) : r i ≤ h k := by
  apply Nat.le_of_not_lt
  intro s
  have hi : r i < h (k+1) := Nat.lt_of_lt_of_le (legal.2 i)
    (Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.succ_le_succ l)) stop)
  have e := legal.1 (fixed (r i) (u.hole_l s hi))
  omega

theoremₛ barrier_clears_l (u : Calendar_l h) (legal : Legal_l 10 r) (fixed : Fixed_l h r)
    (stop : Barrier_l h k) (l : x ≤ h k) : Gone_l r (h k+1) x := by
  let n := h k+1
  have total : tally_l (Gone_l r n) n = n := gone_count_l legal.1
    (fun _ t => Nat.lt_succ_of_le (barrier_bound_l u legal fixed stop (Nat.le_of_lt_succ t)))
  have count := tally_compl_l (Gone_l r n) n
  apply Classical.byContradiction
  intro miss
  have gt := tally_lt_l (P := fun j => ¬ Gone_l r n j) miss (by omega : x < n)
  omega

theoremₛ forced_empty_l (u : Calendar_l h) (often : Often_l (Barrier_l h))
    (legal : Legal_l 10 r) (fixed : Fixed_l h r) : ∀ x, ¬ Left_l r x := by
  intro x v
  obtain ⟨k,l,b⟩ := often x
  obtain ⟨i,_,e⟩ := barrier_clears_l u legal fixed b (Nat.le_trans l (u.high_l _))
  exact v i e

theoremₛ forced_id_l (u : Calendar_l h) (all : ∀ k, Barrier_l h k)
    (legal : Legal_l 10 r) (fixed : Fixed_l h r) : r = id := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases m : ∃ i, h i = x
    · obtain ⟨i,rfl⟩ := m
      have b := barrier_bound_l u legal fixed (all i) (Nat.le_refl _)
      rcases Nat.eq_or_lt_of_le b with e | lt
      · exact e
      · exact (Nat.ne_of_lt lt (legal.1 (ih _ lt))).elim
    · exact fixed _ (fun i p => m ⟨i,p⟩)

/-- n 次操作内有几次允许例外。这也给出命中格子的逆下标。 -/
noncomputable def before_l (h : Plan) (n : Nat) := tally_l (fun i => h i < n) n

theoremₛ Calendar_l.before_law_l (u : Calendar_l h) (k n : Nat) :
    k < before_l h n ↔ h k < n := by
  let P i := h i < n
  constructor
  · intro l
    obtain ⟨i,_,p,e⟩ := rank_l P l
    have le : k ≤ i := by have := tally_compl_l P i; omega
    exact Nat.lt_of_le_of_lt (u.le_l le) p
  · intro l
    have full j (s : j ≤ k) : tally_l P j = j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [tally_l,ite_eq_left (show P j from Nat.lt_of_le_of_lt (u.le_l (by omega : j ≤ k)) l),
          ih (by omega)]
    have v := tally_lt_l (P := P) l (Nat.lt_of_le_of_lt (u.high_l _) l)
    rwa [full k (Nat.le_refl _)] at v

theoremₛ Calendar_l.before_at_l (u : Calendar_l h) (k : Nat) : before_l h (h k) = k := by
  have no : ¬ k < before_l h (h k) := fun l => Nat.lt_irrefl _ ((u.before_law_l _ _).mp l)
  exact Nat.le_antisymm (Nat.le_of_not_lt no) (Nat.le_of_not_lt fun l =>
    Nat.lt_irrefl _ ((u.before_law_l _ _).mpr (u _ _ l)))

/-- 将任意一次暂留日程嵌入指定的例外轮集合。 -/
noncomputable def dilate_l (h r : Plan) (x : Nat) : Nat :=
  if h (before_l h x) = x then h (r (before_l h x)) else x

noncomputable def compress_l (h r : Plan) (i : Nat) : Nat := before_l h (r (h i))

theoremₛ dilate_on_l (u : Calendar_l h) (r : Plan) (i : Nat) :
    dilate_l h r (h i) = h (r i) := by simp only [dilate_l,u.before_at_l,ite_true]

theoremₛ fixed_l (h r : Plan) : Fixed_l h (dilate_l h r) :=
  fun x miss => ite_eq_right (miss (before_l h x))

theoremₛ compress_dilate_l (u : Calendar_l h) (r : Plan) :
    compress_l h (dilate_l h r) = r := by
  funext i
  simp only [compress_l,dilate_on_l u,u.before_at_l]

theoremₛ dilate_inj_l (u : Calendar_l h) (inj : Function.Injective r) :
    Function.Injective (dilate_l h r) := by
  intro i j eq
  by_cases a : ∃ k, h k = i
  · obtain ⟨k,rfl⟩ := a
    rw [dilate_on_l u] at eq
    by_cases b : ∃ l, h l = j
    · obtain ⟨l,rfl⟩ := b
      rw [dilate_on_l u] at eq
      exact congrArg h (inj (u.inj_l eq))
    · rw [fixed_l _ _ j (fun i e => b ⟨i,e⟩)] at eq
      exact (b ⟨_,eq⟩).elim
  · rw [fixed_l _ _ i (fun k e => a ⟨k,e⟩)] at eq
    by_cases b : ∃ l, h l = j
    · obtain ⟨l,rfl⟩ := b
      rw [dilate_on_l u] at eq
      exact (a ⟨_,eq.symm⟩).elim
    · rwa [fixed_l _ _ j (fun k e => b ⟨k,e⟩)] at eq

theoremₛ dilate_legal_l (u : Calendar_l h) (room : Open_l h) (c : Nat → Prop) :
    Legal_l 10 (dilate_l h (take_l c)) := by
  refine ⟨dilate_inj_l u (hold_legal_l c).1,fun i => ?_⟩
  by_cases a : ∃ k, h k = i
  · obtain ⟨k,rfl⟩ := a
    rw [dilate_on_l u]
    apply Nat.lt_of_le_of_lt _ (room k)
    apply u.le_l
    have t := hold_le_l c k
    unfold take_l
    split <;> omega
  · rw [fixed_l _ _ i (fun k e => a ⟨k,e⟩)]
    omega

theoremₛ gone_at_l (u : Calendar_l h) (r : Plan) (i n : Nat) :
    Gone_l (dilate_l h r) n (h i) ↔ Gone_l r (before_l h n) i := by
  constructor
  · rintro ⟨j,l,e⟩
    by_cases hit : ∃ k, h k = j
    · obtain ⟨k,rfl⟩ := hit
      rw [dilate_on_l u] at e
      exact ⟨k,(u.before_law_l _ _).mpr l,u.inj_l e⟩
    · rw [fixed_l _ _ j (fun k a => hit ⟨k,a⟩)] at e
      exact (hit ⟨i,e.symm⟩).elim
  · rintro ⟨k,l,v⟩
    exact ⟨_,(u.before_law_l _ _).mp l,(dilate_on_l u _ _).trans (congrArg h v)⟩

theoremₛ gone_off_l (u : Calendar_l h) (r : Plan) (off : ∀ i, h i ≠ x) (n : Nat) :
    Gone_l (dilate_l h r) n x ↔ x < n := by
  refine ⟨?_,fun l => ⟨x,l,fixed_l _ _ x off⟩⟩
  rintro ⟨j,l,e⟩
  by_cases hit : ∃ k, h k = j
  · obtain ⟨k,rfl⟩ := hit
    rw [dilate_on_l u] at e
    exact (off _ e).elim
  · rw [fixed_l _ _ j (fun k a => hit ⟨k,a⟩)] at e
    exact e ▸ l

theoremₛ left_at_l (u : Calendar_l h) (r : Plan) (i : Nat) :
    Left_l (dilate_l h r) (h i) ↔ Left_l r i := by
  constructor
  · intro p j v
    exact p (h j) ((dilate_on_l u _ _).trans (congrArg h v))
  · intro p k e
    obtain ⟨j,_,t⟩ := (gone_at_l u r i (k+1)).mp ⟨k,Nat.lt_succ_self _,e⟩
    exact p j t

theoremₛ dilate_empty_l (u : Calendar_l h) (r : Plan) :
    (∀ x, ¬ Left_l (dilate_l h r) x) ↔ ∀ x, ¬ Left_l r x := by
  refine ⟨fun a i p => a _ ((left_at_l u r i).mpr p),?_⟩
  intro all x v
  by_cases hit : ∃ k, h k = x
  · obtain ⟨k,rfl⟩ := hit
    exact all k ((left_at_l u _ _).mp v)
  · exact v x (fixed_l _ _ _ (fun k e => hit ⟨k,e⟩))

/-- 任一阶段的已取编号表相对标准前缀只交换一球，a=b 表示没有差异。 -/
defₛ OneChange_l (r : Plan) : Prop :=
  ∀ n, ∃ a b, n ≤ b ∧ (a = b ∨ a < n) ∧ ∀ x, Gone_l r n x ↔ (x < n ∨ x = b) ∧ x ≠ a

theoremₛ one_change_l (u : Calendar_l h) (c : Nat → Prop) :
    OneChange_l (dilate_l h (take_l c)) := by
  intro n
  let k := before_l h n
  have high : n ≤ h k := Nat.le_of_not_lt fun l => Nat.lt_irrefl k ((u.before_law_l _ _).mpr l)
  refine ⟨h (hold_l c k),h k,high,?_,?_⟩
  · rcases Nat.eq_or_lt_of_le (hold_le_l c k) with e | l
    · exact Or.inl (congrArg h e)
    · exact Or.inr ((u.before_law_l _ _).mp l)
  · intro x
    by_cases inside : ∃ i, h i = x
    · obtain ⟨i,rfl⟩ := inside
      rw [gone_at_l u,hold_gone_l,← u.before_law_l]
      simp only [Ne,u.inj_l.eq_iff,k]
      omega
    · rw [gone_off_l u _ (fun i e => inside ⟨i,e⟩)]
      have miss j : x ≠ h j := fun e => inside ⟨j,e.symm⟩
      simp [miss]

end YesMetaZFC.SetTheory.Supertasks.Urn
