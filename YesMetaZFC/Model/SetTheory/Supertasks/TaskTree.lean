import YesMetaZFC.Model.SetTheory.Supertasks.TaskBounds

/-! # 在任意不可数表覆盖的成功任务中逐层嵌入自然数树

每个结点选一项能任意拖延的任务，用互不相交的完成时间范围区分孩子。
每深入一层还要确保前若干任务已经完成。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Task
open Classical
variable {T : Task}

structure Cell (T : Task) where
  center : Plan
  level : Nat
  core : T.Core_l center

defₛ Refines_l (p q : Cell T) : Prop :=
  p.level ≤ q.level ∧ Agree_l p.level q.center p.center

defₛ Inside_l (p : Cell T) (r : Plan) := Agree_l p.level r p.center

defₛ Ready_l (p : Cell T) (n : Nat) : Prop :=
  n ≤ p.level ∧ ∀ i, i < n → T.done i p.level p.center

structure Split_l (p : Cell T) (n : Nat) (i : Nat) (s : Nat → Cell T) : Prop where
  down : ∀ j, Refines_l p (s j)
  ready : ∀ j, Ready_l (s j) (n+1)
  complete : ∀ j, T.done i (s j).level (s j).center
  late : ∀ j, j ≤ (s j).level ∧ ¬ T.done i j (s j).center
  disjoint : ∀ j k, j < k → (s j).level < (s k).level ∧ ¬ T.done i (s j).level (s k).center

theoremₛ Win_l.prefix_l {x} (h : T.Win_l x) (m : Nat) :
    ∃ k, ∀ i, i < m → T.done i k x := by
  induction m with
  | zero => exact ⟨0,fun i a => (Nat.not_lt_zero _ a).elim⟩
  | succ n ih =>
    obtain ⟨b,f⟩ := ih
    obtain ⟨u,t⟩ := h.2 n
    refine ⟨b+u,fun i l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · exact T.persist _ _ _ _ (by omega) t
    · exact T.persist _ _ _ _ (by omega) (f i a)

theoremₛ children_l (p : Cell T) (n : Nat) :
    ∃ i, ∃ s, Split_l p n i s := by
  obtain ⟨i,delay⟩ := p.core.delay_l p.level
  have build b : ∃ y : Cell T, Refines_l p y ∧ Ready_l y (n+1) ∧
      T.done i y.level y.center ∧ b < y.level ∧ ¬ T.done i b y.center := by
    obtain ⟨r,c,a,no⟩ := delay b
    obtain ⟨k,yes⟩ := c.1.prefix_l (n+1)
    obtain ⟨m,v⟩ := c.1.2 i
    let l := p.level+n+1+k+m+b+1
    have ge : k ≤ l := by unfold l; omega
    have tall : m ≤ l := by unfold l; omega
    refine ⟨⟨r,l,c⟩,⟨?_,a⟩,⟨?_,fun j t => T.persist _ _ _ _ ge (yes j t)⟩,
      T.persist _ _ _ _ tall v,?_,no⟩ <;> dsimp [l] <;> omega
  obtain ⟨F,ok⟩ := Classical.axiomOfChoice build
  let b : Nat → Nat := Nat.rec 0 (fun _ v => (F v).level)
  have step j : b j < b (j+1) := (ok (b j)).2.2.2.1
  have ge j : j ≤ b j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.lt_of_le_of_lt ih (step _)
  have le j k (l : j ≤ k) : b j ≤ b k := by
    induction l with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (step _))
  refine ⟨i,fun j => F (b j),fun j => (ok _).1,fun j => (ok _).2.1,
    fun j => (ok _).2.2.1,?_,?_⟩
  · intro j
    exact ⟨Nat.le_trans (ge j) (Nat.le_of_lt (step j)),
      fun done => (ok _).2.2.2.2 (T.persist _ _ _ _ (ge j) done)⟩
  · intro j k l
    have a : b (j+1) ≤ b k := le _ _ l
    exact ⟨Nat.lt_of_le_of_lt a (step _),fun done =>
      (ok (b k)).2.2.2.2 (T.persist _ _ _ _ a done)⟩

/-- 一个可选的分裂系统。只在存在性定理内部选取。 -/
structure Scheme (T : Task) where
  root : Cell T
  atNode : Nat → Cell T → Nat × (Nat → Cell T)
  valid : ∀ n p, Split_l p n (atNode n p).1 (atNode n p).2

theoremₛ scheme_l (large : ¬ T.Covered_l T.Win_l) : Nonempty (Scheme T) := by
  obtain ⟨x,c⟩ := core_nonempty_l large
  have step n (p : Cell T) : ∃ a : Nat × (Nat → Cell T), Split_l p n a.1 a.2 := by
    obtain ⟨i,s,h⟩ := children_l p n
    exact ⟨(i,s),h⟩
  obtain ⟨g,h⟩ := Classical.axiomOfChoice fun n => Classical.axiomOfChoice (step n)
  exact ⟨⟨⟨x,0,c⟩,g,h⟩⟩

theoremₛ Refines_l.trans_l {p q s : Cell T} (a : Refines_l p q) (b : Refines_l q s) :
    Refines_l p s := ⟨Nat.le_trans a.1 b.1,(b.2.weaken_l a.1).trans_l a.2⟩

namespace Scheme
variable (G : Scheme T) (p : Plan)

def along_l (n : Nat) : Cell T := Nat.rec G.root (fun i u => (G.atNode i u).2 (p i)) n

def output_l (i : Nat) : Nat := (G.along_l p (i+1)).center i

theoremₛ reaches_l (n : Nat) : Ready_l (G.along_l p n) n := by
  cases n with
  | zero => exact ⟨Nat.zero_le _,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k => exact (G.valid _ _).ready _

theoremₛ follows_l {n m} (l : n ≤ m) : Refines_l (G.along_l p n) (G.along_l p m) := by
  induction l with
  | refl => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | @step j t ih => exact ih.trans_l ((G.valid j _).down _)

theoremₛ extends_l (n : Nat) : Inside_l (G.along_l p n) (G.output_l p) := by
  intro i l
  change (G.along_l p (i+1)).center i = _
  rcases Nat.le_total n (i+1) with a | a
  · exact (G.follows_l p a).2 i l
  · exact ((G.follows_l p a).2 i (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (G.reaches_l p (i+1)).1)).symm

theoremₛ win_l : T.Win_l (G.output_l p) := by
  constructor
  · apply T.closed
    intro n
    exact ⟨_,(G.along_l p n).core.1.1,
      Agree_l.symm_l (Agree_l.weaken_l (G.extends_l p n) (G.reaches_l p n).1)⟩
  · intro i
    let t := G.along_l p (i+1)
    exact ⟨t.level,(T.initial i _ _ _ (G.extends_l p (i+1))).mpr
      ((G.reaches_l p (i+1)).2 i (Nat.lt_succ_self _))⟩

variable {p} in
theoremₛ same_node_l {q : Plan} {n} (e : Agree_l n p q) :
    G.along_l p n = G.along_l q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (G.atNode k (G.along_l p k)).2 (p k) = (G.atNode k (G.along_l q k)).2 (q k)
    rw [ih (e.weaken_l (Nat.le_succ _)),e k (Nat.lt_succ_self k)]

variable {p} in
theoremₛ continuous_l {q : Plan} {n} (e : Agree_l n p q) : Agree_l n (G.output_l p) (G.output_l q) := by
  intro i l
  exact congrArg (fun a => a.center i) (G.same_node_l (e.weaken_l l))

variable {p}

/-- 两个不同孩子之间有一条有限检验，在较早孩子上已完成，
在较晚孩子上尚未完成。 -/
theoremₛ separate_l {q} {n} (e : Agree_l n p q) (l : p n < q n) :
    ∃ m, T.done (G.atNode n (G.along_l p n)).1 m (G.output_l p) ∧
      ¬ T.done (G.atNode n (G.along_l p n)).1 m (G.output_l q) := by
  let a := G.along_l p n
  let s := (G.atNode n a).2
  have rule := G.valid n a
  have ip : Inside_l (s (p n)) (G.output_l p) := G.extends_l p (n+1)
  have iq : Inside_l (s (q n)) (G.output_l q) := by
    have f := G.extends_l q (n+1)
    change Inside_l ((G.atNode n (G.along_l q n)).2 (q n)) _ at f
    rw [← G.same_node_l e] at f
    exact f
  obtain ⟨lt,no⟩ := rule.disjoint _ _ l
  exact ⟨(s (p n)).level,(T.initial _ _ _ _ ip).mpr (rule.complete _),
    fun v => no ((T.initial _ _ _ _ (Agree_l.weaken_l iq (Nat.le_of_lt lt))).mp v)⟩

/-- 任意成功日程 r 的邻域把所有可能经过的枝的前 n 位锁死。
即使 r 尚未被证明是某条枝的输出，也成立。 -/
theoremₛ decode_l {r : Plan} (win : T.Win_l r) (n : Nat) :
    ∃ b, ∀ x y, Agree_l b (G.output_l x) r → Agree_l b (G.output_l y) r → Agree_l n x y := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨b,prev⟩ := ih
    by_cases meet : ∃ x, Agree_l b (G.output_l x) r
    · obtain ⟨u,hu⟩ := meet
      let i := (G.atNode n (G.along_l u n)).1
      obtain ⟨t,done⟩ := win.2 i
      have same (x : Plan) (hx : Agree_l (b+t) (G.output_l x) r) (m : Nat) :
          T.done i m (G.output_l x) ↔ T.done i m r := by
        rcases Nat.le_total m t with l | l
        · exact T.initial _ _ _ _ (hx.weaken_l (by omega))
        · exact iff_of_true (T.persist _ _ _ _ l
            ((T.initial _ _ _ _ (hx.weaken_l (by omega : t ≤ b+t))).mpr done))
            (T.persist _ _ _ _ l done)
      have no x y (hx : Agree_l (b+t) (G.output_l x) r) (hy : Agree_l (b+t) (G.output_l y) r)
          (l : x n < y n) : False := by
        have ex := hx.weaken_l (Nat.le_add_right b t)
        have ey := hy.weaken_l (Nat.le_add_right b t)
        obtain ⟨m,yes,bad⟩ := G.separate_l (prev _ _ ex ey) l
        rw [G.same_node_l (prev _ _ ex hu)] at yes bad
        exact bad ((same _ hy m).mpr ((same _ hx m).mp yes))
      refine ⟨b+t,fun x y hx hy j l => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | lt
      · rcases Nat.lt_trichotomy (x j) (y j) with a | eq | a
        · exact (no _ _ hx hy a).elim
        · exact eq
        · exact (no _ _ hy hx a).elim
      · exact prev _ _ (hx.weaken_l (by omega)) (hy.weaken_l (by omega)) _ lt
    · exact ⟨b,fun x _ h _ => (meet ⟨x,h⟩).elim⟩

theoremₛ injective_l : Function.Injective G.output_l := by
  intro x y e
  funext i
  obtain ⟨_,pin⟩ := G.decode_l (G.win_l y) (i+1)
  exact pin x y (fun k _ => congrFun e k) (fun _ _ => rfl) _ (Nat.lt_succ_self _)

/-- 一张期限表可能允许许多输出，但经过它的全部枝逐点有界。 -/
theoremₛ table_bound_l (b : Plan) :
    ∃ g : Plan, ∀ q, T.Fits_l (G.output_l q) b → ∀ n, q n ≤ g n := by
  have one n : ∃ k, ∀ q, T.Fits_l (G.output_l q) b → q n ≤ k := by
    apply Classical.byContradiction
    intro no
    have high k : ∃ q, T.Fits_l (G.output_l q) b ∧ k < q n := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨k,fun q t => Nat.le_of_not_lt fun l => bad ⟨q,t,l⟩⟩
    obtain ⟨f,v⟩ := Classical.axiomOfChoice high
    obtain ⟨y,h,cl⟩ := T.fits_compact_l b (fun i => G.output_l (f i)) (fun i => (v i).1)
    obtain ⟨t,pin⟩ := G.decode_l (Fits_l.win_l h) (n+1)
    obtain ⟨i,_,a⟩ := cl t 0
    obtain ⟨j,l,c⟩ := cl t (f i n)
    have eq := pin _ _ a c _ (Nat.lt_succ_self n)
    exact Nat.not_lt_of_ge (eq ▸ l) (v j).2
  obtain ⟨g,v⟩ := Classical.axiomOfChoice one
  exact ⟨g,fun q h n => v n q h⟩

end Scheme

end YesMetaZFC.SetTheory.Supertasks.Task
