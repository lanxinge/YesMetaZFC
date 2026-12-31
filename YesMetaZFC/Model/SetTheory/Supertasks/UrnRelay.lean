import YesMetaZFC.Model.SetTheory.Supertasks.UrnSlack
import YesMetaZFC.Model.SetTheory.Supertasks.SparseTime

/-! # 任意基准日程上的一次终态歧义与完整解析复杂度 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

/-- 可改位置中，下一轮原来取走的球在前一轮就已到达。 -/
structure Relay_l (K : Nat) (r : Plan) (E : Nat → Prop) (h : Plan) : Prop where
  calendar : Calendar_l h
  editable : ∀ i, E (h i)
  early : ∀ i, r (h (i+1)) < K*(h i+1)

defₛ Ambiguous_l (K : Nat) (r : Plan) (E : Nat → Prop) : Prop :=
  (∃ f, Legal_l K f ∧ Edit_l r E f ∧ ∀ x, ¬ Left_l f x) ∧
  (∃ g, Legal_l K g ∧ Edit_l r E g ∧ ∃ x, Left_l g x)

variable {r f g h : Plan} {K : Nat} {E D : Nat → Prop}

theoremₛ relay_of_slack_l (legal : Legal_l K f)
    (room : ∃ b, ∀ n, b ≤ n → 1 ≤ slack_l K f E n) :
    ∃ h, Relay_l K f E h := by
  obtain ⟨b,wide⟩ := room
  have next n (le : b ≤ n) : ∃ i, n ≤ i ∧ E i ∧ f i < K*n := by
    have a := wide n le
    rw [slack_count_l legal] at a
    obtain ⟨x,s,⟨i,l,v,rfl⟩,_⟩ := rank_l _ (k := 0) a
    exact ⟨i,l,v,s⟩
  obtain ⟨a,l,v,_⟩ := next b (Nat.le_refl _)
  have one n : ∃ j, b ≤ n → n < j ∧ E j ∧ f j < K*(n+1) := by
    by_cases ok : b ≤ n
    · exact (next (n+1) (Nat.le_succ_of_le ok)).imp fun _ t _ => t
    · exact ⟨0,fun p => (ok p).elim⟩
  obtain ⟨s,p⟩ := Classical.axiomOfChoice one
  let h : Plan := Nat.rec a (fun _ x => s x)
  have good i : b ≤ h i := by
    induction i with
    | zero => exact l
    | succ i ih => exact Nat.le_trans ih (Nat.le_of_lt (p _ ih).1)
  have step i : h i < h (i+1) := (p _ (good i)).1
  refine ⟨h,⟨?_,?_,fun i => (p _ (good i)).2.2⟩⟩
  · intro i j ij
    induction j with
    | zero => exact (Nat.not_lt_zero _ ij).elim
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ij) with rfl | t
      · exact step _
      · exact Nat.lt_trans (ih t) (step _)
  · rintro (_ | i)
    · exact v
    · exact (p _ (good i)).2.1

theoremₛ relay_of_ambiguity_l (a : Ambiguous_l K r E) :
    ∃ f h, Legal_l K f ∧ Edit_l r E f ∧ (∀ x, ¬ Left_l f x) ∧ Relay_l K f E h := by
  obtain ⟨⟨f,lf,ef,empty⟩,g,lg,eg,x,survive⟩ := a
  have can : CanAdd_l K f E (Left_l g) := by
    refine ⟨fun i _ => empty _,g,fun i e => (eg i e).trans (ef i e).symm,lg,?_⟩
    exact fun i => ⟨Or.inr,fun v => v.resolve_left (empty i)⟩
  have gap n (l : x+1 ≤ n) : 1 ≤ slack_l K f E n := by
    have u : n ≤ K*n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (legal_positive_l lf)
    have v := tally_lt_l survive (Nat.le_trans l u)
    exact Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _) v) ((can.bound_l lf).2 n)
  obtain ⟨h,t⟩ := relay_of_slack_l lf ⟨x+1,gap⟩
  exact ⟨f,h,lf,ef,empty,t⟩

theoremₛ Relay_l.exercise_l (p : Relay_l K f E h) (legal : Legal_l K f) (c : Nat → Prop) :
    Legal_l K (f ∘ dilate_l h (take_l c)) ∧ Edit_l f E (f ∘ dilate_l h (take_l c)) := by
  have bound j : take_l c j ≤ j+1 := by
    have := hold_le_l c j
    unfold take_l
    split <;> omega
  refine ⟨⟨legal.1.comp (dilate_inj_l p.calendar (hold_legal_l c).1),?_⟩,?_⟩
  · intro i
    by_cases hit : ∃ j, h j = i
    · obtain ⟨j,rfl⟩ := hit
      rw [Function.comp_apply,dilate_on_l p.calendar]
      rcases Nat.eq_or_lt_of_le (bound j) with e | l
      · rw [e]
        exact p.early _
      · have le := p.calendar.le_l (Nat.le_of_lt_succ l)
        exact Nat.lt_of_lt_of_le (legal.2 _) (Nat.mul_le_mul_left K (Nat.succ_le_succ le))
    · rw [Function.comp_apply,fixed_l _ _ i (fun j e => hit ⟨j,e⟩)]
      exact legal.2 _
  · intro i miss
    exact congrArg f (fixed_l _ _ _ (fun j e => miss (e ▸ p.editable j)))

/-- 先嵌入例外时刻，再把编号按 f 置换。 -/
defₛ Post_l (f : Plan) (A : Plan → Plan → Prop) (x y : Plan) : Prop :=
  ∃ r, A x r ∧ y = f ∘ r

theoremₛ post_closed_l {A} (cl : ClosedPair_l A) (inj : Function.Injective f) :
    ClosedPair_l (Post_l f A) := by
  intro x y all
  have hit i : ∃ j, y i = f j := by
    obtain ⟨_,_,⟨r,_,rfl⟩,_,a⟩ := all (i+1)
    exact ⟨r i,(a _ (Nat.lt_succ_self i)).symm⟩
  obtain ⟨z,eq⟩ := Classical.axiomOfChoice hit
  refine ⟨z,cl _ _ ?_,funext eq⟩
  intro n
  obtain ⟨u,_,⟨r,c,rfl⟩,a,b⟩ := all n
  exact ⟨u,r,c,a,fun i l => inj ((b i l).trans (eq i))⟩

theoremₛ post_clears_l (A : Plan → Plan → Prop) (inj : Function.Injective f)
    (empty : ∀ x, ¬ Left_l f x) (x : Plan) : Clears_l (Post_l f A) x ↔ Clears_l A x := by
  have onto := (surj_iff_empty_l f).mpr empty
  constructor
  · rintro ⟨_,⟨r,v,rfl⟩,done⟩
    exact ⟨r,v,fun i p => done (f i) (fun j e => p j (inj e))⟩
  · rintro ⟨r,v,done⟩
    exact ⟨_,⟨r,v,rfl⟩,(surj_iff_empty_l _).mp (onto.comp ((surj_iff_empty_l _).mpr done))⟩

/-- 更一般的观察环境。日程从同一基准出发，例外集外逐步固定。
每个输入都要能在同一个有限期限内清除前 n 球。 -/
structure Admissible_l (K : Nat) (r : Plan) (E : Nat → Prop) (A : Plan → Plan → Prop) : Prop where
  closed : ClosedPair_l A
  law : ∀ x y, A x y → Legal_l K y ∧ Edit_l r E y
  finite : ∀ n, ∃ m, ∀ x, ∃ y, A x y ∧ ∀ i, i < n → Gone_l y m i

/-- 固定同一条清空参考日程 f。相对于它，允许的每条轨迹在每个时刻
的已取集合至多替换一球。 -/
defₛ OneRelative_l (K : Nat) (r : Plan) (E : Nat → Prop) (A : Plan → Plan → Prop) : Prop :=
  ∃ f, Legal_l K f ∧ Edit_l r E f ∧ (∀ i, ¬ Left_l f i) ∧
    ∀ x y, A x y → ∃ t, y = f ∘ t ∧ OneChange_l t

theoremₛ Relay_l.lift_l {A} (p : Relay_l K f E h)
    (law : Legal_l K f) (edit : Edit_l r E f) (empty : ∀ i, ¬ Left_l f i) (one : Single_l A) :
    let C := Post_l f (Spread_l h A)
    Admissible_l K r E C ∧ OneRelative_l K r E C ∧ ∀ x, Clears_l C x ↔ Clears_l A x := by
  have u := p.calendar
  refine ⟨⟨post_closed_l (spread_closed_l u one.closed) law.1,?_,?_⟩,
    ⟨f,law,edit,empty,?_⟩,fun x => (post_clears_l _ law.1 empty x).trans (spread_clears_l u _ x)⟩
  · rintro x _ ⟨_,⟨s,a,rfl⟩,rfl⟩
    obtain ⟨c,rfl⟩ := one.one _ _ a
    obtain ⟨l,t⟩ := p.exercise_l law c
    exact ⟨l,fun i v => (t i v).trans (edit _ v)⟩
  · intro n
    obtain ⟨g,inverse⟩ := Classical.axiomOfChoice ((surj_iff_empty_l f).mpr empty)
    obtain ⟨b,bd⟩ := finite_bound_l g n
    refine ⟨h (b+2),fun x => ?_⟩
    obtain ⟨t,a,done⟩ := one.finite x b
    refine ⟨_,⟨_,⟨t,a,rfl⟩,rfl⟩,fun i l => ?_⟩
    have v := bd i l
    have cover : Gone_l (dilate_l h t) (h (b+2)) (g i) := by
      by_cases hit : ∃ j, h j = g i
      · obtain ⟨j,e⟩ := hit
        rw [← e,gone_at_l u,u.before_at_l]
        exact done j (Nat.lt_of_le_of_lt (u.high_l _) (e ▸ v))
      · exact (gone_off_l u t (fun j e => hit ⟨j,e⟩) _).mpr
          (Nat.lt_of_lt_of_le v (Nat.le_trans (by omega : b ≤ b+2) (u.high_l _)))
    obtain ⟨j,s,t'⟩ := cover
    exact ⟨j,s,(congrArg f t').trans (inverse i)⟩
  · rintro x _ ⟨_,⟨s,a,rfl⟩,rfl⟩
    obtain ⟨c,rfl⟩ := one.one _ _ a
    exact ⟨_,rfl,one_change_l u c⟩

theoremₛ Ambiguous_l.complete_l (a : Ambiguous_l K r E) (P : Plan → Prop) :
    (∃ A, Admissible_l K r E A ∧ OneRelative_l K r E A ∧ ∀ x, Clears_l A x ↔ P x) ↔
      Analytic_l P := by
  constructor
  · rintro ⟨A,ok,_,eq⟩
    exact (show Clears_l A = P from funext fun x => propext (eq x)) ▸ clears_analytic_l ok.closed
  · intro hyp
    obtain ⟨A,s,t⟩ := (single_iff_analytic_l P).mpr hyp
    obtain ⟨f,h,l,e,empty,p⟩ := relay_of_ambiguity_l a
    obtain ⟨ad,one,iff⟩ := p.lift_l l e empty s
    exact ⟨_,ad,one,fun x => (iff x).trans (t x)⟩

/-- 二分定理。两个相容日程只要在是否清空上答案相反，即可统一实现全部
解析集。没有此歧义时，即使放弃一球差异限制，答案也只能恒真或恒假。 -/
theoremₛ ambiguity_iff_l (K : Nat) (r : Plan) (E : Nat → Prop) :
    Ambiguous_l K r E ↔ ∃ A, Admissible_l K r E A ∧ ¬ Borel_l (Clears_l A) := by
  constructor
  · intro a
    obtain ⟨A,ok,_,e⟩ := (a.complete_l _).mpr diagonal_analytic_l
    have eq : Clears_l A = Diagonal_l := funext fun x => propext (e x)
    exact ⟨A,ok,fun b => diagonal_not_borel_l (eq ▸ b)⟩
  · rintro ⟨A,ok,hard⟩
    have yes : ∃ x, Clears_l A x := by
      apply Classical.byContradiction
      intro no
      have eq : Clears_l A = fun y => ¬ Agree_l 0 y id :=
        funext fun x => propext (iff_of_false (fun h => no ⟨x,h⟩)
          (fun h => h (fun _ l => (Nat.not_lt_zero _ l).elim)))
      exact hard (eq ▸ Borel_l.complement (Borel_l.cylinder 0 id))
    have no : ∃ x, ¬ Clears_l A x := by
      apply Classical.byContradiction
      intro all
      have eq : Clears_l A = fun y => Agree_l 0 y id := funext fun x =>
        propext (iff_of_true (Classical.byContradiction fun miss => all ⟨x,miss⟩)
          (fun _ l => (Nat.not_lt_zero _ l).elim))
      exact hard (eq ▸ Borel_l.cylinder 0 id)
    obtain ⟨x,f,fx,empty⟩ := yes
    obtain ⟨y,bad⟩ := no
    obtain ⟨_,control⟩ := ok.finite 0
    obtain ⟨g,gy,_⟩ := control y
    refine ⟨⟨f,(ok.law x f fx).1,(ok.law x f fx).2,empty⟩,
      ⟨g,(ok.law y g gy).1,(ok.law y g gy).2,?_⟩⟩
    exact Classical.byContradiction fun none => bad ⟨g,gy,fun j v => none ⟨j,v⟩⟩

end YesMetaZFC.SetTheory.Supertasks.Urn
