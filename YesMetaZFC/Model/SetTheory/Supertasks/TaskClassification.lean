import YesMetaZFC.Model.SetTheory.Supertasks.TaskRepresentation
import YesMetaZFC.Model.SetTheory.Supertasks.BoundedClass

/-! # 三个层次的精确分类

外部输入只筛选允许的日程。要求每个输入、每批有限任务仍有见证。
固定任务的期限覆盖性质决定所能表达的问题。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Task
open Classical
variable {T : Task} {R : Plan → Plan → Prop}

defₛ Represents_l (T : Task) (P : Plan → Prop) : Prop :=
  ∃ A, T.Admits_l A ∧ ∀ x, T.Solves_l A x ↔ P x

theoremₛ Admits_l.closed_on_l (s : T.Admits_l R) {S} (z : Closed_l S) :
    Closed_l (fun x => ∃ y, R x y ∧ S y) := by
  have cl : ClosedPair_l (fun x y => R x y ∧ S y) := by
    intro x y h
    constructor
    · apply s.1
      intro n
      obtain ⟨u,v,a,p,q⟩ := h n
      exact ⟨u,v,a.1,p,q⟩
    · apply z
      intro n
      obtain ⟨_,v,a,_,q⟩ := h n
      exact ⟨v,a.2,q⟩
  exact cl.project_l T.width fun _ _ p => T.bound _ (s.2.1 _ _ p.1)

theoremₛ Admits_l.fsigma_l (s : T.Admits_l R) (cover : T.Covered_l T.Win_l) :
    FSigma_l (T.Solves_l R) := by
  obtain ⟨B,h⟩ := cover
  refine ⟨fun i x => ∃ y, R x y ∧ T.Fits_l y (B i),fun i => s.closed_on_l (T.fits_closed_l _),
    fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,a,p⟩
    obtain ⟨i,t⟩ := h y p
    exact ⟨i,y,a,t⟩
  · rintro ⟨_,y,a,p⟩
    exact ⟨y,a,p.win_l⟩

theoremₛ non_borel_iff_l (T : Task) :
    (∃ P, T.Represents_l P ∧ ¬ Borel_l P) ↔ ¬ T.Covered_l T.Win_l := by
  constructor
  · rintro ⟨P,⟨A,s,f⟩,no⟩ c
    have e : T.Solves_l A = P := funext fun x => propext (f x)
    exact no (e ▸ (s.fsigma_l c).borel_l)
  · intro large
    exact ⟨_,(admits_analytic_iff_l large _).mpr diagonal_analytic_l,diagonal_not_borel_l⟩

/-- 任何闭的成功片都可添上共同的失败见证族，保证逐输入的有限可行性。 -/
theoremₛ Gap_l.realize_l (g : T.Gap_l) (cl : ClosedPair_l R)
    (legal : ∀ x y, R x y → T.legal y) : T.Represents_l (T.Solves_l R) := by
  obtain ⟨A,s,e⟩ := g.pad_l cl legal
  exact ⟨A,s,fun x => exists_congr (e x)⟩

theoremₛ closed_level_l (gap : T.Gap_l) (some : ∃ y, T.Win_l y)
    (one : T.Bounded_l T.Win_l) (P : Plan → Prop) :
    T.Represents_l P ↔ Closed_l P := by
  constructor
  · rintro ⟨A,s,e⟩
    have eq : T.Solves_l A = P := funext fun x => propext (e x)
    exact eq ▸ s.closed_on_l ((bounded_iff_closed_l _).mp one)
  · intro z
    obtain ⟨w,h⟩ := some
    let A x (y : Plan) := P x ∧ y = w
    have cl : ClosedPair_l A := by
      intro x y all
      constructor
      · apply z
        intro n
        obtain ⟨u,_,v,a,_⟩ := all n
        exact ⟨u,v.1,a⟩
      · funext i
        obtain ⟨_,_,⟨_,rfl⟩,_,e⟩ := all (i+1)
        exact (e _ (Nat.lt_succ_self _)).symm
    have eq : T.Solves_l A = P :=
      funext fun x => propext ⟨fun ⟨_,p,_⟩ => p.1,fun v => ⟨w,⟨v,rfl⟩,h⟩⟩
    exact eq ▸ gap.realize_l cl (fun _ _ a => a.2 ▸ h.1)

theoremₛ outside_limit_l (many : ¬ T.Bounded_l T.Win_l) :
    ∃ z, T.legal z ∧ ¬ T.Win_l z ∧ ∀ i, ∃ y, T.Win_l y ∧ Agree_l i y z := by
  apply Classical.byContradiction
  intro miss
  apply many
  apply (bounded_iff_closed_l T).mpr
  intro y all
  have ok := T.closed y fun n => (all n).imp fun _ p => ⟨p.1.1,p.2⟩
  exact Classical.byContradiction fun no => miss ⟨y,ok,no,all⟩

theoremₛ fsigma_level_l (gap : T.Gap_l) (many : ¬ T.Bounded_l T.Win_l)
    (small : T.Covered_l T.Win_l) (P : Plan → Prop) :
    T.Represents_l P ↔ FSigma_l P := by
  constructor
  · rintro ⟨A,s,e⟩
    exact (show T.Solves_l A = P from funext fun x => propext (e x)) ▸ s.fsigma_l small
  · rintro ⟨C,z,eq⟩
    obtain ⟨w,lost,no,hit⟩ := outside_limit_l many
    obtain ⟨f,p⟩ := Classical.axiomOfChoice hit
    let A x y := y = w ∨ ∃ i, C i x ∧ y = f i
    have cl : ClosedPair_l A := closed_layers_l (fun i => (p i).2) z
    have legal x y (v : A x y) : T.legal y := by
      rcases v with rfl | ⟨i,_,rfl⟩
      · exact lost
      · exact (p i).1.1
    have e : T.Solves_l A = P := by
      refine funext fun x => propext (Iff.trans ?_ (eq x).symm)
      constructor
      · rintro ⟨y,rfl|⟨i,a,_⟩,win⟩
        · exact (no win).elim
        · exact ⟨i,a⟩
      · rintro ⟨i,a⟩
        exact ⟨_,Or.inr ⟨i,a,rfl⟩,(p i).1⟩
    exact e ▸ gap.realize_l cl legal

/-- 若某个输入没有整体见证，允许日程在该输入的截面就是一族失败见证。 -/
theoremₛ Admits_l.forced_l (s : T.Admits_l R) (none : ¬ T.Gap_l) (x : Plan) :
    T.Solves_l R x := by
  apply Classical.byContradiction
  intro no
  apply none
  have closed : Closed_l (R x) := by
    intro y h
    apply s.1
    intro n
    obtain ⟨u,t,e⟩ := h n
    exact ⟨x,u,t,fun _ _ => rfl,e⟩
  exact ⟨_,closed,fun y t => ⟨s.2.1 x y t,fun win => no ⟨y,t,win⟩⟩,fun n => s.2.2 n x⟩

/-- 进一步强化：可以要求每一批有限任务都由与输入无关的同一份日程、
同一个有限时刻来见证，仍然保持全部成功问题。 -/
theoremₛ common_prefix_l (gap : T.Gap_l) {P} (rep : T.Represents_l P) :
    ∃ A, T.Admits_l A ∧ (∀ x, T.Solves_l A x ↔ P x) ∧
      ∀ n, ∃ y k, (∀ x, A x y) ∧ (∀ i, i < n → T.done i k y) ∧ ¬ T.Win_l y := by
  obtain ⟨R,⟨cl,legal,ok⟩,eq⟩ := rep
  obtain ⟨S,z,miss,all⟩ := gap
  have closed : ClosedPair_l (fun _ y => S y) := by
    intro x y hit
    apply z
    intro n
    obtain ⟨_,v,p,_,a⟩ := hit n
    exact ⟨v,p,a⟩
  refine ⟨_,⟨closed_union_l cl closed,
    fun x y h => h.elim (legal _ _) (fun p => (miss _ p).1),
    fun n x => (ok n x).imp fun _ v => ⟨Or.inl v.1,v.2⟩⟩,?_,?_⟩
  · intro x
    refine Iff.trans ?_ (eq x)
    exact exists_congr fun y => and_congr_left fun w =>
      or_iff_left (fun p => (miss _ p).2 w)
  · intro n
    obtain ⟨y,p,f⟩ := all n
    have bound j (l : j ≤ n) : ∃ k, ∀ i, i < j → T.done i k y := by
      induction j with
      | zero => exact ⟨0,fun _ a => (Nat.not_lt_zero _ a).elim⟩
      | succ j ih =>
        obtain ⟨k,h⟩ := ih (by omega)
        obtain ⟨m,v⟩ := f j l
        refine ⟨k+m,fun i t => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl | s
        · exact T.persist _ _ _ _ (Nat.le_add_left _ _) v
        · exact T.persist _ _ _ _ (Nat.le_add_right _ _) (h i s)
    obtain ⟨k,b⟩ := bound n (Nat.le_refl _)
    exact ⟨y,k,fun _ => Or.inr p,b,(miss _ p).2⟩

end YesMetaZFC.SetTheory.Supertasks.Task
