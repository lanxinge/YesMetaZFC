import YesMetaZFC.Model.SetTheory.Supertasks.LampFlips
import YesMetaZFC.Model.SetTheory.Supertasks.SparseTime
import YesMetaZFC.Model.SetTheory.Supertasks.UrnCost

/-! # 标准期限表把清空问题从解析层降到哪里 -/
namespace YesMetaZFC.SetTheory.Supertasks
open Classical Urn

variable {P : Plan → Prop}

theoremₛ Closed_l.borel_l (p : Closed_l P) : Borel_l P := by
  let W (j : Nat) (x : Plan) := ∃ n, Yablo.node_l x n = j ∧
    ∀ y, Agree_l n y x → ¬ P y
  have coded (j : Nat) : Borel_l (W j) := by
    by_cases some : ∃ x, W j x
    · obtain ⟨a,n,e,h⟩ := some
      have eq : W j = fun x => Agree_l n x a := by
        refine funext fun x => propext ⟨?_,?_⟩
        · rintro ⟨m,v,_⟩
          obtain ⟨rfl,t⟩ := Yablo.node_eq_l (v.trans e.symm)
          exact t
        · intro r
          exact ⟨n,(Yablo.node_agree_l r).trans e,fun y m => h y (m.trans_l r)⟩
      rw [eq]
      exact Borel_l.cylinder _ _
    · have eq : W j = fun x => ¬ Agree_l 0 x id :=
        funext fun x => propext (iff_of_false (fun h => some ⟨x,h⟩)
          (fun h => h (fun _ l => (Nat.not_lt_zero _ l).elim)))
      rw [eq]
      exact Borel_l.complement (Borel_l.cylinder _ _)
  have eq : P = fun x => ¬ ∃ j, W j x := by
    refine funext fun x => propext ⟨?_,?_⟩
    · rintro v ⟨_,_,_,no⟩
      exact no x (fun _ _ => rfl) v
    · intro none
      apply p
      intro n
      exact Classical.byContradiction fun miss =>
        none ⟨_,n,rfl,fun y a v => miss ⟨y,v,a⟩⟩
  exact eq ▸ Borel_l.complement (Borel_l.union W coded)

theoremₛ FSigma_l.borel_l (p : FSigma_l P) : Borel_l P := by
  obtain ⟨C,h,e⟩ := p
  exact (show P = fun x => ∃ i, C i x from funext fun x => propext (e x)) ▸
    Borel_l.union C (fun i => (h i).borel_l)

theoremₛ ClosedPair_l.project_l {A : Plan → Plan → Prop} (cl : ClosedPair_l A)
    (b : Plan) (bd : ∀ x y, A x y → ∀ n, y n < b n) : Closed_l (fun x => ∃ y, A x y) := by
  intro x all
  obtain ⟨g,ok⟩ := Classical.axiomOfChoice all
  obtain ⟨f,p⟩ := Classical.axiomOfChoice fun n => (ok n).1
  obtain ⟨y,c⟩ := cluster_l b (fun n => bd _ _ (p n))
  refine ⟨y,cl x y ?_⟩
  intro k
  obtain ⟨i,l,v⟩ := c k k
  exact ⟨g i,f i,p i,(ok i).2.weaken_l l,v⟩

namespace Urn

variable {A : Plan → Plan → Prop}

defₛ Timed_l (A : Plan → Plan → Prop) (b : Plan) (x : Plan) : Prop :=
  ∃ r, A x r ∧ Meets_l r b

/-- 对每个肯定输入，只需一条成功日程能满足族中某个表。 -/
defₛ ChoiceCover_l {I : Type} (A : Plan → Plan → Prop) (B : I → Plan) : Prop :=
  ∀ x, Clears_l A x → ∃ i, Timed_l A (B i) x

/-- 较强的版本要求每一份成功日程都受控。 -/
defₛ AllCover_l {I : Type} (A : Plan → Plan → Prop) (B : I → Plan) : Prop :=
  ∀ x r, A x r → (∀ i, ¬ Left_l r i) → ∃ j, Meets_l r (B j)

theoremₛ AllCover_l.weaken_l {I : Type} {B : I → Plan} (h : AllCover_l A B) :
    ChoiceCover_l A B := by
  rintro x ⟨r,a,h'⟩
  obtain ⟨j,s⟩ := h x r a h'
  exact ⟨j,r,a,s⟩

theoremₛ Timed_l.clears_l {b x} (t : Timed_l A b x) : Clears_l A x := by
  obtain ⟨r,a,done⟩ := t
  refine ⟨r,a,fun i no => ?_⟩
  obtain ⟨j,_,h⟩ := done i
  exact no j h

theoremₛ timed_closed_l (cl : ClosedPair_l A) (legal : ∀ x r, A x r → Legal_l 10 r)
    (b : Plan) : Closed_l (Timed_l A b) := by
  let R x r := A x r ∧ Meets_l r b
  have closed : ClosedPair_l R := by
    intro x r h
    refine ⟨cl _ _ (fun n => ?_),fun i => ?_⟩
    · obtain ⟨u,v,a,p,q⟩ := h n
      exact ⟨u,v,a.1,p,q⟩
    · obtain ⟨_,v,a,_,q⟩ := h (b i)
      obtain ⟨j,l,e⟩ := a.2 i
      exact ⟨j,l,(q _ l).symm.trans e⟩
  exact closed.project_l (fun n => 10*(n+1)) (fun _ _ p => (legal _ _ p.1).2)

theoremₛ choice_fsigma_l (cl : ClosedPair_l A) (legal : ∀ x r, A x r → Legal_l 10 r)
    {B : Nat → Plan} (h : ChoiceCover_l A B) : FSigma_l (Clears_l A) :=
  ⟨fun i => Timed_l A (B i),fun _ => timed_closed_l cl legal _,
    fun x => ⟨h x,fun ⟨_,v⟩ => v.clears_l⟩⟩

theoremₛ Single_l.legal_l (one : Single_l A) (x r : Plan) (a : A x r) : Legal_l 10 r := by
  obtain ⟨_,rfl⟩ := one.one _ _ a
  exact hold_legal_l _

theoremₛ held_diagonal_l (B : Nat → Plan) :
    ¬ ChoiceCover_l (Spread_l powers_l (fun x => Allowed_l (DiagTree_l x))) B := by
  intro h
  have s := one_step_l.2.2.1
  exact one_step_l.2.2.2 ((choice_fsigma_l s.closed (fun _ _ a => (s.law _ _ a).1) h).borel_l)

defₛ Protocol_l (R : Plan → Plan → Prop) (x : Plan) := Allowed_l (section_l R x)

theoremₛ Protocol_l.single_l (R : Plan → Plan → Prop) : Single_l (Protocol_l R) :=
  (section_local_l R).single_l

theoremₛ Protocol_l.solutions_l {R : Plan → Plan → Prop} (cl : ClosedPair_l R) (x r : Plan) :
    (Protocol_l R x r ∧ ∀ i, ¬ Left_l r i) ↔ ∃ p, R x p ∧ r = take_l (signals_l p) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,t,e⟩ := clear_codes_l a b
    exact ⟨p,(section_branch_l cl _ p).mp t,e⟩
  · rintro ⟨p,t,rfl⟩
    exact signal_clear_l ((section_branch_l cl _ _).mpr t)

theoremₛ Protocol_l.clears_l {R : Plan → Plan → Prop} (cl : ClosedPair_l R) (x : Plan) :
    Clears_l (Protocol_l R) x ↔ ∃ p, R x p := by
  exact (clear_iff_branch_l _).trans (exists_congr (section_branch_l cl x))

theoremₛ one_iff_closed_l (P : Plan → Prop) :
    (∃ A, Single_l A ∧ (∀ x, Clears_l A x ↔ P x) ∧
      ∃ b : Plan, ∀ x r, A x r → (∀ i, ¬ Left_l r i) → Meets_l r b) ↔ Closed_l P := by
  constructor
  · rintro ⟨F,s,f,b,u⟩
    have eq : Timed_l F b = P := by
      refine funext fun x => propext (Iff.trans ?_ (f x))
      exact ⟨fun t => t.clears_l,fun ⟨r,a,h⟩ => ⟨r,a,u _ _ a h⟩⟩
    exact eq ▸ timed_closed_l s.closed s.legal_l b
  · intro z
    let R x (p : Plan) := P x ∧ ∀ n, p n = 0
    have cl : ClosedPair_l R := by
      intro x p h
      constructor
      · apply z
        intro n
        obtain ⟨u,v,r,a,b⟩ := h n
        exact ⟨_,r.1,a⟩
      · intro n
        obtain ⟨u,v,r,a,b⟩ := h (n+1)
        exact (b _ (Nat.lt_succ_self _)).symm.trans (r.2 n)
    refine ⟨_,Protocol_l.single_l R,fun x => (Protocol_l.clears_l cl x).trans
      ⟨fun ⟨_,t,_⟩ => t,fun v => ⟨fun _ => 0,v,fun _ => rfl⟩⟩,clock_l (fun _ => 0),?_⟩
    intro x r a h
    obtain ⟨p,⟨_,v⟩,rfl⟩ := (Protocol_l.solutions_l cl _ _).mp ⟨a,h⟩
    exact clock_suffices_l (fun i => Nat.le_of_eq (v i))

theoremₛ countable_iff_fsigma_l (P : Plan → Prop) :
    (∃ A, Single_l A ∧ (∀ x, Clears_l A x ↔ P x) ∧ ∃ B : Nat → Plan, AllCover_l A B) ↔
       FSigma_l P := by
  constructor
  · rintro ⟨A,s,v,B,u⟩
    exact (show Clears_l A = P from funext fun x => propext (v x)) ▸
      choice_fsigma_l s.closed s.legal_l u.weaken_l
  · rintro ⟨C,clc,f⟩
    let R (x p : Plan) := C (p 0) x ∧ ∀ k, 0 < k → p k = 0
    have cl : ClosedPair_l R := by
      intro x p all
      constructor
      · apply clc
        intro n
        obtain ⟨y,q,u,e,a⟩ := all (n+1)
        exact ⟨y,(a _ (Nat.zero_lt_succ _)) ▸ u.1,e.weaken_l (Nat.le_succ _)⟩
      · intro k l
        obtain ⟨_,q,t,_,a⟩ := all (k+1)
        exact (a k (Nat.lt_succ_self k)).symm.trans (t.2 _ l)
    let g (i n : Nat) := if n = 0 then i else 0
    refine ⟨_,Protocol_l.single_l R,fun x => (Protocol_l.clears_l cl _).trans (Iff.trans ?_ (f x).symm),
      fun i => clock_l (g i),?_⟩
    · refine ⟨fun ⟨p,v,_⟩ => ⟨p 0,v⟩,fun ⟨i,h⟩ => ⟨g i,h,?_⟩⟩
      intro n l
      simp only [g,Nat.ne_of_gt l,ite_false]
    · intro x r a done
      obtain ⟨p,⟨_,t⟩,rfl⟩ := (Protocol_l.solutions_l cl _ _).mp ⟨a,done⟩
      refine ⟨p 0,clock_suffices_l ?_⟩
      intro i
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => simp [g,t _ (Nat.zero_lt_succ _)]

/-- 一个相反方向的例子。每个输入都能清空，甚至只有一条清空日程，
但要为所有输入预备期限表，仍需逐点支配整个 Baire 空间。 -/
theoremₛ true_but_unbounded_l :
    ∃ A, Single_l A ∧
      (∀ x, ∃ r, A x r ∧ (∀ i, ¬ Left_l r i) ∧
        ∀ s, A x s → (∀ i, ¬ Left_l s i) → s = r) ∧
      ∀ (I : Type), (∃ B : I → Plan, ChoiceCover_l A B) ↔
        ∃ G : I → Plan, ∀ p : Plan, ∃ i, ∀ n, p n ≤ G i n := by
  let R (x y : Plan) := x = y
  have cl : ClosedPair_l R := by
    intro x y all
    funext i
    obtain ⟨a,b,e,u,v⟩ := all (i+1)
    exact (u i (Nat.lt_succ_self i)).symm.trans ((congrFun e i).trans (v i (Nat.lt_succ_self _)))
  have answer (x : Plan) :=
    (Protocol_l.solutions_l cl x (take_l (signals_l x))).mpr ⟨x,rfl,rfl⟩
  have unique x r (a : Protocol_l R x r) (done : ∀ i, ¬ Left_l r i) : r = take_l (signals_l x) := by
    obtain ⟨p,e,v⟩ := (Protocol_l.solutions_l cl _ _).mp ⟨a,done⟩
    exact v.trans (congrArg (fun y => take_l (signals_l y)) (Eq.symm e))
  refine ⟨_,Protocol_l.single_l R,fun x => ⟨_,(answer x).1,(answer x).2,unique x⟩,fun I => ?_⟩
  constructor
  · rintro ⟨B,h⟩
    refine ⟨fun i => wait_bound_l (B i),fun x => ?_⟩
    obtain ⟨i,r,v,b⟩ := h x ⟨_,answer x⟩
    have done (j : Nat) : ¬ Left_l r j := by
      obtain ⟨k,_,e⟩ := b j
      exact fun no => no k e
    rw [unique x r v done] at b
    exact ⟨i,b.forces_bound_l⟩
  · rintro ⟨G,h⟩
    refine ⟨fun i => clock_l (G i),fun x _ => ?_⟩
    obtain ⟨i,g⟩ := h x
    exact ⟨i,_,(answer x).1,clock_suffices_l g⟩

end Urn

end YesMetaZFC.SetTheory.Supertasks
