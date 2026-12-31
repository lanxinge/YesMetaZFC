import YesMetaZFC.Model.SetTheory.Supertasks.Calendar

/-! # 改动时刻的临界条件

若无穷多段无法把一只球推迟到下一次例外时刻，一切合法日程都清空。
反之，即使只允许在这些时刻改变次序、逐阶段最多换一球，清空输入集
也能遍历全部解析集。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn

variable {h : Plan} {A : Plan → Plan → Prop}

/-- 除指定日历外按原题取球，且任何阶段至多换一球。
每批有限目标有一个与输入无关的共同完成步数。 -/
structure Sparse_l (h : Plan) (A : Plan → Plan → Prop) : Prop where
  closed : ClosedPair_l A
  law : ∀ x r, A x r → Legal_l 10 r ∧ Fixed_l h r ∧ OneChange_l r
  finite : ∀ n, ∃ m, ∀ x, ∃ r, A x r ∧ ∀ i, i < n → Gone_l r m i

defₛ Spread_l (h : Plan) (A : Plan → Plan → Prop) (x r : Plan) : Prop :=
  ∃ s, A x s ∧ r = dilate_l h s

theoremₛ spread_closed_l (u : Calendar_l h) (closed : ClosedPair_l A) :
    ClosedPair_l (Spread_l h A) := by
  intro x r cl
  have agree (m : Nat) (s : Plan) (e : Agree_l (h m+1) (dilate_l h s) r) :
      Agree_l (m+1) s (compress_l h r) := by
    intro i l
    have t : h i < h m+1 := Nat.lt_succ_of_le (u.le_l (Nat.le_of_lt_succ l))
    exact (congrFun (compress_dilate_l u s) i).symm.trans
      (congrArg (before_l h) (e _ t))
  refine ⟨compress_l h r,closed _ _ ?_,?_⟩
  · intro m
    obtain ⟨y,_,⟨s,p,rfl⟩,a,b⟩ := cl (h m+1)
    exact ⟨y,s,p,a.weaken_l (Nat.le_succ_of_le (u.high_l _)),
      (agree m s b).weaken_l (Nat.le_succ _)⟩
  · funext i
    by_cases on : ∃ k, h k = i
    · obtain ⟨k,rfl⟩ := on
      obtain ⟨y,_,⟨s,_,rfl⟩,_,b⟩ := cl (h k+1)
      rw [dilate_on_l u,← agree k s b k (Nat.lt_succ_self _),← dilate_on_l u s]
      exact (b _ (Nat.lt_succ_self _)).symm
    · obtain ⟨_,_,⟨s,_,rfl⟩,_,b⟩ := cl (i+1)
      have miss j : h j ≠ i := fun v => on ⟨j,v⟩
      exact (b i (Nat.lt_succ_self _)).symm.trans ((fixed_l h s _ miss).trans
        (fixed_l h _ _ miss).symm)

theoremₛ spread_clears_l (u : Calendar_l h) (A : Plan → Plan → Prop) (x : Plan) :
    Clears_l (Spread_l h A) x ↔ Clears_l A x := by
  constructor
  · rintro ⟨_,⟨s,p,rfl⟩,e⟩
    exact ⟨s,p,(dilate_empty_l u s).mp e⟩
  · rintro ⟨s,p,e⟩
    exact ⟨_,⟨s,p,rfl⟩,(dilate_empty_l u s).mpr e⟩

theoremₛ Single_l.spread_l (single : Single_l A) (u : Calendar_l h)
    (openStep : Open_l h) : Sparse_l h (Spread_l h A) := by
  refine ⟨spread_closed_l u single.closed,?_,?_⟩
  · rintro x _ ⟨s,p,rfl⟩
    obtain ⟨c,rfl⟩ := single.one _ _ p
    exact ⟨dilate_legal_l u openStep c,fixed_l _ _,one_change_l u _⟩
  · intro n
    refine ⟨h (n+2),fun x => ?_⟩
    obtain ⟨s,p,early⟩ := single.finite x n
    refine ⟨_,⟨s,p,rfl⟩,?_⟩
    intro i l
    by_cases on : ∃ k, h k = i
    · obtain ⟨k,rfl⟩ := on
      rw [gone_at_l u,u.before_at_l]
      exact early k (Nat.lt_of_le_of_lt (u.high_l k) l)
    · exact (gone_off_l u s (fun k e => on ⟨k,e⟩) _).mpr
        (Nat.lt_of_lt_of_le l (Nat.le_trans (by omega : n ≤ n+2) (u.high_l _)))

theoremₛ Sparse_l.all_l (s : Sparse_l h A) (u : Calendar_l h) (bar : Often_l (Barrier_l h))
    (x : Plan) : Clears_l A x := by
  obtain ⟨_,v⟩ := s.finite 0
  obtain ⟨r,p,_⟩ := v x
  obtain ⟨legal,fixed,_⟩ := s.law _ _ p
  exact ⟨r,p,forced_empty_l u bar legal fixed⟩

theoremₛ Sparse_l.more_l {g} (s : Sparse_l h A) (sub : ∀ i, ∃ j, h i = g j) :
    Sparse_l g A := by
  refine ⟨s.closed,?_,s.finite⟩
  intro x r a
  obtain ⟨legal,fixed,one⟩ := s.law x r a
  refine ⟨legal,fun i miss => fixed i (fun j => ?_),one⟩
  obtain ⟨k,t⟩ := sub j
  exact fun e => miss k (t.symm.trans e)

theoremₛ open_tail_l (u : Calendar_l h) (pass : ¬ Often_l (Barrier_l h)) :
    ∃ g : Plan, Calendar_l g ∧ Open_l g ∧ ∀ i, ∃ j, g i = h j := by
  have e : ∃ k, ∀ i, k ≤ i → ¬ Barrier_l h i := by
    apply Classical.byContradiction
    intro no
    exact pass (fun n => Classical.byContradiction fun miss =>
      no ⟨n,fun i l b => miss ⟨i,l,b⟩⟩)
  obtain ⟨k,good⟩ := e
  exact ⟨fun i => h (k+i),fun i j l => u _ _ (Nat.add_lt_add_left l k),
    fun i => Nat.lt_of_not_ge (good (k+i) (by omega)),fun i => ⟨k+i,rfl⟩⟩

/-- 只要截断关口只有有限个，尾部照样可以实现全部解析集。 -/
theoremₛ sparse_iff_analytic_l (u : Calendar_l h) (pass : ¬ Often_l (Barrier_l h))
    (P : Plan → Prop) :
    (∃ A, Sparse_l h A ∧ ∀ x, Clears_l A x ↔ P x) ↔ Analytic_l P := by
  constructor
  · rintro ⟨A,s,eq⟩
    exact (show Clears_l A = P from funext fun x => propext (eq x)) ▸ clears_analytic_l s.closed
  · intro a
    obtain ⟨g,v,good,sub⟩ := open_tail_l u pass
    obtain ⟨A,s,eq⟩ := (single_iff_analytic_l P).mpr a
    exact ⟨_,(s.spread_l v good).more_l sub,fun x => (spread_clears_l v _ x).trans (eq x)⟩

/-- 存在非 Borel 清空问题与最终可以逐次传递暂留球等价。 -/
theoremₛ threshold_l (u : Calendar_l h) :
    (∃ A, Sparse_l h A ∧ ¬ Borel_l (Clears_l A)) ↔ ¬ Often_l (Barrier_l h) := by
  constructor
  · rintro ⟨A,s,hard⟩ many
    have eq : Clears_l A = (fun x => Agree_l 0 x id) :=
      funext fun x => propext (iff_of_true (s.all_l u many x)
        (fun _ l => (Nat.not_lt_zero _ l).elim))
    exact hard (eq ▸ Borel_l.cylinder 0 id)
  · intro pass
    obtain ⟨A,s,law⟩ := (sparse_iff_analytic_l u pass _).mpr diagonal_analytic_l
    have eq : Clears_l A = Diagonal_l := funext fun x => propext (law x)
    exact ⟨A,s,fun b => diagonal_not_borel_l (eq ▸ b)⟩

/-- 第 10、100、1000、… 轮。内部使用零起始下标。 -/
def powers_l (k : Nat) := 10^(k+1)-1

/-- 整体提前一轮，第 9、99、999、… 轮。 -/
def prior_l (k : Nat) := 10^(k+1)-2

private theorem decade_lower_l (k : Nat) : 10 ≤ 10^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem decade_strict_l {i j} (l : i < j) : 10^(i+1) < 10^(j+1) := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ j ih =>
    have next : 10^(j+1) < 10^(j+1+1) := by
      have := decade_lower_l j
      rw [Nat.pow_succ _ (j+1)]
      omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · exact next
    · exact Nat.lt_trans (ih a) next

theoremₛ powers_calendar_l : Calendar_l powers_l := by
  intro i j l
  have := decade_strict_l l
  have := decade_lower_l i
  unfold powers_l
  omega

theoremₛ prior_calendar_l : Calendar_l prior_l := by
  intro i j l
  have := decade_strict_l l
  have := decade_lower_l i
  unfold prior_l
  omega

theoremₛ powers_open_l : Open_l powers_l := by
  intro k
  have := decade_lower_l k
  unfold powers_l
  rw [Nat.pow_succ _ (k+1)]
  omega

theoremₛ prior_barriers_l (k : Nat) : Barrier_l prior_l k := by
  have := decade_lower_l k
  unfold Barrier_l prior_l
  rw [Nat.pow_succ _ (k+1)]
  omega

/-- 同一份显式对角检验，只允许在十的幂次轮改变取球次序，就得到非 Borel 问题。
把这些轮次各提前一步，合法取球日程只剩原题。 -/
theoremₛ one_step_l :
    (∀ k, prior_l k + 1 = powers_l k) ∧
    (∀ r, Legal_l 10 r → Fixed_l prior_l r → r = id) ∧
    let A := Spread_l powers_l (fun x => Allowed_l (DiagTree_l x))
    Sparse_l powers_l A ∧ ¬ Borel_l (Clears_l A) := by
  refine ⟨?_,fun _ => forced_id_l prior_calendar_l prior_barriers_l,
    non_borel_l.1.spread_l powers_calendar_l powers_open_l,?_⟩
  · intro k
    have := decade_lower_l k
    unfold prior_l powers_l
    omega
  · intro b
    have e : Clears_l (Spread_l powers_l (fun x => Allowed_l (DiagTree_l x))) = DiagClear_l :=
      funext fun x => propext (spread_clears_l powers_calendar_l _ x)
    exact non_borel_l.2.2 (e ▸ b)

end YesMetaZFC.SetTheory.Supertasks.Urn
