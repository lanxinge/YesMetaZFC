import YesMetaZFC.Model.SetTheory.Supertasks.TaskTree

/-! # 期限不可数时，在同一固定任务上表示任意解析选择问题 -/
namespace YesMetaZFC.SetTheory.Supertasks.Task
open Classical
universe u
variable {T : Task}

/-- 可数多张表不够时，任意指标集能否覆盖由逐点支配完全刻画。 -/
theoremₛ cost_l (large : ¬ T.Covered_l T.Win_l) (I : Type u) :
    (∃ B : I → Plan, ∀ x, T.Win_l x → ∃ i, T.Fits_l x (B i)) ↔
      ∃ g : I → Plan, ∀ p : Plan, ∃ i, ∀ n, p n ≤ g i n := by
  constructor
  · rintro ⟨B,v⟩
    obtain ⟨G⟩ := scheme_l large
    obtain ⟨g,bound⟩ := Classical.axiomOfChoice fun i => G.table_bound_l (B i)
    refine ⟨g,fun p => ?_⟩
    obtain ⟨i,ok⟩ := v _ (G.win_l p)
    exact ⟨i,bound i p ok⟩
  · rintro ⟨g,h⟩
    refine ⟨g,fun x w => ?_⟩
    obtain ⟨b,p⟩ := w.fit_l
    obtain ⟨i,le⟩ := h b
    exact ⟨i,w.1,fun j => T.persist j _ _ _ (le j) (p.2 j)⟩

/-- 一个有限前缀条件的闭包，成功日程上的点不能凭空出现。 -/
defₛ Scheme.Image_l (G : Scheme T) (R : Plan → Plan → Prop) (x y : Plan) : Prop :=
  ∀ n, ∃ u p, R u p ∧ Agree_l n u x ∧ Agree_l n (G.output_l p) y

variable (G : Scheme T) (R : Plan → Plan → Prop)

theoremₛ Scheme.image_closed_l : ClosedPair_l (G.Image_l R) := by
  intro x y all n
  obtain ⟨u,v,h,a,b⟩ := all n
  obtain ⟨g,p,r,c,d⟩ := h n
  exact ⟨g,p,r,c.trans_l a,d.trans_l b⟩

theoremₛ Scheme.legal_l {x y} (m : G.Image_l R x y) : T.legal y := by
  apply T.closed
  intro n
  obtain ⟨_,q,_,_,eq⟩ := m n
  exact ⟨_,(G.win_l q).1,eq⟩

theoremₛ Scheme.back_l (closed : ClosedPair_l R) {x y}
    (m : G.Image_l R x y) (w : T.Win_l y) :
    ∃ p, R x p ∧ G.output_l p = y := by
  obtain ⟨b,pin⟩ := Classical.axiomOfChoice (G.decode_l w)
  obtain ⟨u,t⟩ := Classical.axiomOfChoice m
  obtain ⟨q,p⟩ := Classical.axiomOfChoice t
  let z i := q (b (i+1)) i
  have near k j (l : b k ≤ j) : Agree_l k (q j) z := by
    intro i ik
    let d := b (i+1)
    let a := j+d
    have s := (p a).2.2
    have r := pin k (q j) (q a) ((p j).2.2.weaken_l l)
      (s.weaken_l (Nat.le_trans l (Nat.le_add_right j d)))
    have v := pin (i+1) (q a) (q d) (s.weaken_l (Nat.le_add_left d j)) (p d).2.2
    exact (r i ik).trans (v i (Nat.lt_succ_self _))
  refine ⟨z,closed _ _ ?_,?_⟩
  · intro k
    exact ⟨_,_,(p (k+b k)).1,(p _).2.1.weaken_l (Nat.le_add_right k _),
      near _ _ (Nat.le_add_left _ _)⟩
  · funext i
    let n := i+1+b (i+1)
    have e := G.continuous_l (near (i+1) n (Nat.le_add_left _ _))
    exact (e _ (Nat.lt_succ_self _)).symm.trans ((p n).2.2 i (by unfold n; omega))

defₛ Solves_l (T : Task) (A : Plan → Plan → Prop) (x : Plan) : Prop := ∃ y, A x y ∧ T.Win_l y

theoremₛ Scheme.represents_l (closed : ClosedPair_l R) (x : Plan) :
    T.Solves_l (G.Image_l R) x ↔ ∃ p, R x p := by
  constructor
  · rintro ⟨y,m,w⟩
    exact (G.back_l R closed m w).imp fun _ a => a.1
  · rintro ⟨p,v⟩
    exact ⟨_,fun _ => ⟨x,p,v,fun _ _ => rfl,fun _ _ => rfl⟩,G.win_l p⟩

defₛ First_l (T : Task) (n : Nat) (y : Plan) : Prop :=
  ∀ i, i < n → ∃ b, T.done i b y

/-- 一族完全失败的合法日程，仍能完成任意多项初始任务。 -/
defₛ Gap_l (T : Task) : Prop :=
  ∃ S, Closed_l S ∧ (∀ y, S y → T.legal y ∧ ¬ T.Win_l y) ∧
    ∀ n, ∃ y, S y ∧ T.First_l n y

defₛ Boundary_l (T : Task) (y : Plan) : Prop :=
  T.legal y ∧ ¬ T.Win_l y ∧ ∀ n, ∃ x,
    (T.legal x ∧ ¬ T.Win_l x) ∧ Agree_l n x y ∧ T.First_l n x

defₛ Admits_l (T : Task) (A : Plan → Plan → Prop) : Prop :=
  ClosedPair_l A ∧ (∀ x y, A x y → T.legal y) ∧
    ∀ n, ∀ x, ∃ y, A x y ∧ T.First_l n y

variable {R} {x y : Plan}

theoremₛ First_l.shorter_l {n m} (p : T.First_l m x) (l : n ≤ m) : T.First_l n x :=
  fun i t => p i (Nat.lt_of_lt_of_le t l)

theoremₛ gap_to_boundary_l (g : T.Gap_l) : ∃ y, T.Boundary_l y := by
  obtain ⟨S,z,safe,ok⟩ := g
  obtain ⟨f,p⟩ := Classical.axiomOfChoice ok
  have cmp := z.compact_l T.width (fun _ t => T.bound _ (safe _ t).1)
  obtain ⟨r,s,c⟩ := cmp f (fun i => (p i).1)
  refine ⟨r,(safe _ s).1,(safe _ s).2,fun n => ?_⟩
  obtain ⟨i,l,e⟩ := c n n
  exact ⟨f i,safe _ (p i).1,e,(p i).2.shorter_l l⟩

theoremₛ gap_iff_boundary_l (T : Task) : T.Gap_l ↔ ∃ y, T.Boundary_l y := by
  refine ⟨gap_to_boundary_l,?_⟩
  rintro ⟨y,legal,fail,all⟩
  obtain ⟨f,p⟩ := Classical.axiomOfChoice all
  let S x := x = y ∨ ∃ n, x = f n
  refine ⟨S,?_,?_,fun n => ⟨_,Or.inr ⟨n,rfl⟩,(p n).2.2⟩⟩
  · intro x close
    by_cases e : x = y
    · exact Or.inl e
    have ne : ∃ i, x i ≠ y i := Classical.byContradiction fun no =>
      e (funext fun i => Classical.byContradiction fun bad => no ⟨i,bad⟩)
    obtain ⟨i,di⟩ := ne
    have single j : Closed_l (fun a => a = f j) := by
      intro a h
      funext t
      obtain ⟨_,rfl,b⟩ := h (t+1)
      exact (b _ (Nat.lt_succ_self _)).symm
    have inside : ∃ j, j < i+1 ∧ x = f j := by
      apply Closed_l.bounded_l single (i+1)
      intro m
      obtain ⟨a,h,eq⟩ := close (m+i+1)
      have t := eq i (by omega)
      rcases h with rfl | ⟨j,rfl⟩
      · exact (di t.symm).elim
      · have le : j < i+1 :=
          Nat.lt_succ_of_le (Nat.le_of_not_lt fun l => di (t.symm.trans ((p j).2.1 i l)))
        exact ⟨_,⟨j,le,rfl⟩,eq.weaken_l (by omega)⟩
    exact Or.inr (inside.imp fun _ h => h.2)
  · rintro x (rfl|⟨i,rfl⟩)
    · exact ⟨legal,fail⟩
    · exact (p i).1

defₛ FollowsCore_l (T : Task) (z : Plan) : Prop :=
  ∀ n, ∃ y, T.Core_l y ∧ Agree_l n y z

private theorem FollowsCore_l.legal_l (h : T.FollowsCore_l x) : T.legal x :=
  T.closed x (fun n => (h n).imp fun _ a => ⟨a.1.1.1,a.2⟩)

theoremₛ Core_l.bad_l (c : T.Core_l x) (n : Nat) :
    ∃ y, T.FollowsCore_l y ∧ Agree_l n y x ∧ ¬ T.Win_l y := by
  let S y := T.FollowsCore_l y ∧ Agree_l n y x
  have closed : Closed_l S := by
    intro z good
    refine ⟨fun k => ?_,?_⟩
    · obtain ⟨a,⟨h,_⟩,e⟩ := good k
      obtain ⟨b,v,a'⟩ := h k
      exact ⟨b,v,a'.trans_l e⟩
    · obtain ⟨_,⟨_,h⟩,e⟩ := good n
      exact e.symm_l.trans_l h
  apply Classical.byContradiction
  intro miss
  have success (y : Plan) (s : S y) : T.Win_l y :=
    Classical.byContradiction fun no => miss ⟨y,s.1,s.2,no⟩
  have bounded := bounded_of_compact_l (closed.compact_l T.width (fun _ h =>
    T.bound _ h.1.legal_l)) success
  exact c.remainder_l n (bounded.covered_l.sub_l fun z p => ⟨fun _ => ⟨z,p.1,fun _ _ => rfl⟩,p.2⟩)

theoremₛ gap_of_large_l (large : ¬ T.Covered_l T.Win_l) : T.Gap_l := by
  obtain ⟨z,c⟩ := core_nonempty_l large
  obtain ⟨r,near,_,lost⟩ := c.bad_l 0
  apply (gap_iff_boundary_l T).mpr
  refine ⟨r,near.legal_l,lost,fun n => ?_⟩
  obtain ⟨u,a,e⟩ := near n
  obtain ⟨k,ok⟩ := a.1.prefix_l n
  obtain ⟨y,q,p,no⟩ := a.bad_l (k+n)
  exact ⟨y,⟨q.legal_l,no⟩,(p.weaken_l (by omega : n ≤ k+n)).trans_l e,fun i l =>
    ⟨k,(T.initial _ _ _ _ (p.weaken_l (by omega : k ≤ k+n))).mpr (ok _ l)⟩⟩

theoremₛ closed_union_l {Q : Plan → Plan → Prop} (a : ClosedPair_l R) (b : ClosedPair_l Q) :
    ClosedPair_l (fun x y => R x y ∨ Q x y) := by
  intro x y h
  by_cases r : R x y
  · exact Or.inl r
  have stop : ∃ k, ∀ u v, Agree_l k u x → Agree_l k v y → ¬ R u v := by
    apply Classical.byContradiction
    exact fun no => r (a x y (fun k => Classical.byContradiction
      (fun miss => no ⟨k,fun u v p q z => miss ⟨u,v,z,p,q⟩⟩)))
  obtain ⟨k,s⟩ := stop
  refine Or.inr (b x y (fun n => ?_))
  obtain ⟨u,v,t,p,q⟩ := h (k+n)
  have le := Nat.le_add_right k n
  exact ⟨u,v,t.resolve_left (s _ _ (p.weaken_l le) (q.weaken_l le)),
    p.weaken_l (Nat.le_add_left _ _),q.weaken_l (Nat.le_add_left _ _)⟩

/-- 一份紧的失败子族足以替所有输入提供有限阶段见证，不改变任何成功解。 -/
theoremₛ Gap_l.pad_l (g : T.Gap_l) (c : ClosedPair_l R) (legal : ∀ x y, R x y → T.legal y) :
    ∃ A, T.Admits_l A ∧ ∀ x y, (A x y ∧ T.Win_l y) ↔ (R x y ∧ T.Win_l y) := by
  obtain ⟨S,z,only,all⟩ := g
  have b : ClosedPair_l (fun _ v => S v) := by
    intro x y h
    apply z
    intro n
    obtain ⟨_,v,p,_,q⟩ := h n
    exact ⟨v,p,q⟩
  refine ⟨_,⟨closed_union_l c b,fun x y h => Or.elim h (legal x y) (fun p => (only _ p).1),
    fun n _ => (all n).imp fun _ p => ⟨Or.inr p.1,p.2⟩⟩,?_⟩
  exact fun _ _ => ⟨fun h => ⟨h.1.resolve_right (fun s => (only _ s).2 h.2),h.2⟩,
    fun h => ⟨Or.inl h.1,h.2⟩⟩

theoremₛ Admits_l.analytic_l (s : T.Admits_l R) : Analytic_l (T.Solves_l R) := by
  have eq : T.Solves_l R = (fun x => ∃ y, R x y ∧ ∀ i, ∃ j, T.done i j y) := by
    refine funext fun x => propext (exists_congr fun y => and_congr_right fun m => ?_)
    exact ⟨And.right,fun h => ⟨s.2.1 _ _ m,h⟩⟩
  rw [eq]
  exact witness_analytic_l s.1 T.done T.done_closed_l

theoremₛ admits_analytic_iff_l (large : ¬ T.Covered_l T.Win_l) (P : Plan → Prop) :
    (∃ A, T.Admits_l A ∧ ∀ x, T.Solves_l A x ↔ P x) ↔ Analytic_l P := by
  constructor
  · rintro ⟨A,a,e⟩
    exact (show T.Solves_l A = P from funext fun x => propext (e x)) ▸ a.analytic_l
  · rintro ⟨R,c,e⟩
    obtain ⟨G⟩ := scheme_l large
    obtain ⟨A,p,t⟩ := (gap_of_large_l large).pad_l (G.image_closed_l R) (fun _ _ h => G.legal_l R h)
    exact ⟨A,p,fun x => (exists_congr (t x)).trans ((G.represents_l R c _).trans (e x).symm)⟩

end YesMetaZFC.SetTheory.Supertasks.Task
