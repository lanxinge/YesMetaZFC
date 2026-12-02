import HerbrandCollection.GapBatch

/-!
# 索引子推导同时读取 b 及「b 的全部有限前段」时的归约

K₀(i)=p+i，Kᵣ₊₁(n)={Kᵣ(i) : i<n}，Bᵣ={Kᵣ(i) : i∈ω}。
把各 Bᵣ 一起改为 Kᵣ₊₁(N)。如果只改单个 Bᵣ，原子 Bᵣ∈Bᵣ₊₁ 一定翻转；
同时改写时，这个原子和全部被测试的 Kᵣ(i)∈Bᵣ 都可保住。
-/

namespace HerbrandGapBatch
open HerbrandLastConflict
set_option autoImplicit false

private theorem gd_sym_l (x y : gb_set) (e : gb_same x y) : gb_same y x := by
  induction x generalizing y with
  | node ι f ih =>
    cases y with
    | node κ g =>
      exact ⟨fun j miss => e.2 j (fun ⟨i, h⟩ => miss ⟨i, ih i _ h⟩),
        fun i miss => e.1 i (fun ⟨j, h⟩ => miss ⟨j, ih i _ h⟩)⟩

private theorem gd_trans_l (x y z : gb_set) (a : gb_same x y) (b : gb_same y z) :
    gb_same x z := by
  induction x generalizing y z with
  | node ι f ih =>
    cases y with
    | node κ g =>
      cases z with
      | node α u =>
        exact ⟨fun i no => a.1 i (fun ⟨j, h⟩ =>
          b.1 j (fun ⟨k, t⟩ => no ⟨k, ih i _ _ h t⟩)),
          fun k no => b.2 k (fun ⟨j, t⟩ =>
          a.2 j (fun ⟨i, h⟩ => no ⟨i, ih i _ _ h t⟩))⟩

private theorem gd_transport_l {x y z : gb_set} (e : gb_same x y) (h : gb_mem z x) :
    gb_mem z y := by
  cases x with
  | node ι f =>
    cases y with
    | node κ g =>
      exact fun no => h (fun ⟨i, hi⟩ => e.1 i (fun ⟨j, hj⟩ =>
        no ⟨j, gd_trans_l _ _ _ hi hj⟩))

private theorem gd_irrefl_l (x : gb_set) : ¬gb_mem x x := by
  induction x with
  | node ι f ih =>
    intro self
    apply self
    intro ⟨i, e⟩
    have child : gb_mem (f i) (.node ι f) := fun no => no ⟨i, gb_refl_l _⟩
    exact ih i (gd_transport_l e child)

private theorem gd_iter_lt_l (p : gb_set) {i j : Nat} (h : i < j) :
    gb_mem (gb_iter p i) (gb_iter p j) := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    apply (gb_succ_mem_l _ _).mpr
    intro no
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi | eq
    · exact no (.inl (ih hi))
    · subst i
      exact no (.inr (gb_refl_l _))

def gd_cut (f : Nat → gb_set) (n : Nat) : gb_set := .node (Fin n) (fun j => f j.val)

/-- 对任意显式给出的集合族、任意集合形状的观察值，有限多个成员测试终将一起稳定。
    只对本批选择界，无需判定集合的相等或从双重否定中取出全域选择函数。 -/
theorem gd_columns_l (xs : List ((Nat → gb_set) × gb_set)) :
    ¬ ¬ (∃ n, ∀ m, n ≤ m → ∀ t ∈ xs,
      (gb_mem t.2 (.node Nat t.1) ↔ gb_mem t.2 (gd_cut t.1 m))) := by
  have one (f : Nat → gb_set) (x : gb_set) :
      ¬ ¬ (∃ n, ∀ m, n ≤ m → (gb_mem x (.node Nat f) ↔ gb_mem x (gd_cut f m))) := by
    intro reject
    have lift (m : Nat) (h : gb_mem x (gd_cut f m)) : gb_mem x (.node Nat f) :=
      fun no => h (fun ⟨i, e⟩ => no ⟨i.val, e⟩)
    have absent : ¬(∃ i, gb_same x (f i)) := by
      intro ⟨i, e⟩
      exact reject ⟨i+1, fun m h => ⟨fun _ no => no ⟨⟨i, h⟩, e⟩, lift m⟩⟩
    exact reject ⟨0, fun m _ => ⟨fun member => (member absent).elim, lift m⟩⟩
  induction xs with
  | nil =>
    intro reject
    exact reject ⟨0, fun _ _ _ h => by cases h⟩
  | cons t ts ih =>
    intro reject
    apply one t.1 t.2
    intro ⟨k, head⟩
    apply ih
    intro ⟨l, tail⟩
    apply reject
    refine ⟨k+l, fun m h x member => ?_⟩
    cases member with
    | head => exact head m (Nat.le_trans (Nat.le_add_right _ _) h)
    | tail _ inTail => exact tail m (Nat.le_trans (Nat.le_add_left _ _) h) x inTail

def gd_family (p : gb_set) : Nat → Nat → gb_set
  | 0 => gb_iter p
  | r+1 => gd_cut (gd_family p r)

def gd_full (p : gb_set) (r : Nat) : gb_set := .node Nat (gd_family p r)

private theorem gd_cut_mem_l (f : Nat → gb_set) (inj : ∀ i j, gb_same (f i) (f j) → i=j)
    (n i : Nat) : gb_mem (f i) (gd_cut f n) ↔ i < n := by
  constructor
  · intro member
    if hi : i < n then exact hi else
      exact (member (fun ⟨j, hj⟩ => hi ((inj i j.val hj).symm ▸ j.isLt))).elim
  · intro hi no
    exact no ⟨⟨i, hi⟩, gb_refl_l _⟩

private theorem gd_inj_l (p : gb_set) (r : Nat) :
    ∀ i j, gb_same (gd_family p r i) (gd_family p r j) → i=j := by
  induction r with
  | zero =>
    intro i j e
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (gd_irrefl_l _ (gd_transport_l (gd_sym_l _ _ e) (gd_iter_lt_l p lt))).elim
    · exact eq
    · exact (gd_irrefl_l _ (gd_transport_l e (gd_iter_lt_l p gt))).elim
  | succ r ih =>
    let f := gd_family p r
    have sep {i j} (lt : i<j) (eq : gb_same (gd_cut f i) (gd_cut f j)) : False :=
      Nat.lt_irrefl i ((gd_cut_mem_l f ih i i).mp <|
        gd_transport_l (gd_sym_l _ _ eq) ((gd_cut_mem_l f ih j i).mpr lt))
    intro i j e
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (sep lt e).elim
    · exact eq
    · exact (sep gt (gd_sym_l _ _ e)).elim

/-- 每一层的成员表都由同一个 i<N 描述。 -/
theorem gd_member_l (p : gb_set) (r n i : Nat) :
    gb_mem (gd_family p r i) (gd_family p (r+1) n) ↔ i<n :=
  gd_cut_mem_l _ (gd_inj_l p r) n i

/-- 完整候选不同于每一个前段；两个前段相等恰当且仅当截断下标相等。 -/
theorem gd_same_cut_l (p : gb_set) (r n i : Nat) :
    ¬gb_same (gd_full p r) (gd_family p (r+1) i) ∧
    (gb_same (gd_family p (r+1) n) (gd_family p (r+1) i) ↔ n=i) := by
  constructor
  · intro eq
    have child : gb_mem (gd_family p r i) (gd_full p r) := fun no => no ⟨i, gb_refl_l _⟩
    exact Nat.lt_irrefl i ((gd_member_l p r i i).mp (gd_transport_l eq child))
  · exact ⟨gd_inj_l p (r+1) n i, fun eq => eq ▸ gb_refl_l _⟩

/-- 虚拟取值、只切前一层、相邻两层一起切，对同一个成员原子的三种答案。 -/
theorem gd_feedback_l (p : gb_set) (r n : Nat) :
    ¬gb_mem (gd_full p r) (gd_full p (r+1)) ∧
    gb_mem (gd_family p (r+1) n) (gd_full p (r+1)) ∧
    ¬gb_mem (gd_family p (r+1) n) (gd_family p (r+2) n) := by
  constructor
  · intro h
    apply h
    intro ⟨m, e⟩
    exact (gd_same_cut_l p r m m).1 e
  · exact ⟨fun no => no ⟨n, gb_refl_l _⟩,
      fun h => Nat.lt_irrefl n ((gd_member_l p (r+1) n n).mp h)⟩

/-- 单点源的正文。如果 b 是 c 中一个编号为 m 的前段，则返回 m+s；否则取 s+1。
    s 可以就是刚被改为默认值的 g(b)。 -/
def gd_body (p : gb_set) (r : Nat) (b c : gb_set) (s j : Nat) : Prop :=
  (gb_mem b c ∧ ∃ m, gb_same b (gd_family p (r+1) m) ∧ j=m+s) ∨
    (j=s+1 ∧ ¬(gb_mem b c ∧ ∃ m, gb_same b (gd_family p (r+1) m)))

/-- 单改 b、冻结其前段族时，上游正文确实强制 j=N+s。 -/
theorem gd_frozen_l (p : gb_set) (r n s j : Nat) :
    gd_body p r (gd_family p (r+1) n) (gd_full p (r+1)) s j ↔ j=n+s := by
  have member := (gd_feedback_l p r n).2.1
  constructor
  · intro body
    rcases body with ⟨_, m, eq, val⟩ | ⟨_, no⟩
    · exact val.trans (congrArg (fun t => t+s) (gd_inj_l p (r+1) n m eq).symm)
    · exact (no ⟨member, n, gb_refl_l _⟩).elim
  · intro val
    exact .inl ⟨member, n, gb_refl_l _, val⟩

/-- 有限批次同时兑现数值来源、它产生的成员测试以及读整个前段族的来源。
    层号和起始值可以从同批的新赋值产生。 -/
theorem gd_joint_l (p : gb_set) (es : List gb_prog) :
    let n := lc_batch_bnd (gb_queries es)
    0 < n ∧ (∀ e ∈ es, gb_val (lc_at n) e = gb_val Option.isSome e) ∧
      ∀ r s, ∀ x ∈ es.flatMap gb_uses, ∀ y ∈ es.flatMap gb_uses,
        gb_rows (lc_at n) s x y ∧ gb_mem (gd_family p r y) (gd_family p (r+1) n) ∧
        gb_mem (gd_family p r (x+1)) (gd_family p (r+1) n) ∧
        gd_body p r (gd_family p (r+1) n) (gd_family p (r+2) n) s (gb_read (.lookup r) s) := by
  let n := lc_batch_bnd (gb_queries es)
  have h := gb_joint_l es
  refine ⟨h.1, fun e he => (h.2.1 e he).1, ?_⟩
  intro r s x hx y hy
  have xs := gb_internal_l es hx
  have ys := Nat.lt_trans (Nat.lt_succ_self y) (gb_internal_l es hy)
  exact ⟨gb_rows_l n s x y xs ys, (gd_member_l p r n y).mpr ys,
    (gd_member_l p r n _).mpr xs, .inr ⟨rfl, fun present => (gd_feedback_l p r n).2.2 present.1⟩⟩

/-- 同一个测试先读 g(b)，再把它交给读取 b 和前段族的单点源。 -/
def gd_moving : gb_prog := .call .first 0 (fun s => .call (.lookup 0) s gb_prog.ret)

/-- 在具体的 k(n)=ω+n 上，冻结前段族使这条测试无解。同时改写后 j=1，
    且同批其他子推导中参与计算的每个下标也被 b 覆盖。 -/
theorem gd_loop_l (extra : List gb_prog) :
    let es := gd_moving :: extra
    let n := lc_batch_bnd (gb_queries es)
    let b := gd_family gb_omega 1 n
    let j := gb_val (lc_at n) gd_moving
    (¬∃ u, gd_body gb_omega 0 b (gd_full gb_omega 1) 0 u ∧ gb_mem (gb_iter gb_omega u) b) ∧
    j=1 ∧ gd_body gb_omega 0 b (gd_family gb_omega 2 n) 0 j ∧ gb_mem (gb_iter gb_omega j) b ∧
    ∀ u ∈ es.flatMap gb_uses, gb_mem (gb_iter gb_omega u) b := by
  let es := gd_moving :: extra
  let n := lc_batch_bnd (gb_queries es)
  have seen : 1 ∈ es.flatMap gb_uses := gb_source_l (e := gd_moving) (.head _)
    (gb_seen_l (lc_at n) gd_moving)
  have live := (gd_joint_l gb_omega es).2.2 0 0 1 seen 1 seen
  refine ⟨?_, rfl, live.2.2.2, live.2.1, fun u hu => (gd_joint_l gb_omega es).2.2 0 0 1 seen u hu |>.2.1⟩
  intro ⟨u, source, covered⟩
  have eq : u=n := (gd_frozen_l gb_omega 0 n 0 u).mp source
  exact (Nat.ne_of_lt ((gd_member_l gb_omega 0 n u).mp covered)) eq

/-! ## 合并一份归结推导的全部来源

成员、全称读数、最大性、相邻两层的成员读数，以及与指定前段的等式都可在
文字中出现。数值关系允许两端都调用来源程序。收集两个父结点的全部叶子，
只在取好共同截段之后才选择回溯的父结点。
-/

inductive gd_atom where
  | test (flag : gb_flag) (arg : gb_prog)
  | sameCut (level : Nat) (index : gb_prog)
  | numRel (rel : Nat → Nat → Bool) (left right : gb_prog)

private def gd_oracle : Option Nat → Option Nat → Bool
  | none => Option.isSome
  | some n => lc_at n

def gd_val (cut : Option Nat) : gd_atom → Bool
  | .test flag e => gb_flag_val (gd_oracle cut) flag (gb_val (gd_oracle cut) e)
  | .sameCut _ e => match cut with
    | none => false
    | some n => decide (n = gb_val (lc_at n) e)
  | .numRel rel a b => rel (gb_val (gd_oracle cut) a) (gb_val (gd_oracle cut) b)

def gd_args : gd_atom → List gb_prog
  | .test _ e | .sameCut _ e => [e]
  | .numRel _ a b => [a, b]

abbrev gd_clause := List (gd_atom × Bool)

def gd_disj (c : gd_clause) (v : gd_atom → Bool) : Bool :=
  c.any (fun lit => v lit.1 == lit.2)

def gd_leaves {A L : Type} {src : L → (A → Bool) → Bool} {c} :
    lc_cert src c → List L
  | .leaf j => [j]
  | .cut _ left right => gd_leaves left ++ gd_leaves right
  | .norm t _ => gd_leaves t

private theorem gd_origin_in_l {A L : Type} {src : L → (A → Bool) → Bool} {c}
    (v : A → Bool) (t : lc_cert src c) : lc_origin v t ∈ gd_leaves t := by
  induction t with
  | leaf => exact .head _
  | norm _ _ ih => exact ih
  | cut a left right il ir =>
    change (if v a then _ else _) ∈ _ ++ _
    cases v a with
    | false => exact List.mem_append_left _ il
    | true => exact List.mem_append_right _ ir

private theorem gd_flat_l {α β : Type} (f : α → List β) {xs : List α} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ f x) : y ∈ xs.flatMap f := by
  induction hx with
  | head => exact List.mem_append_left _ hy
  | tail a _ ih => exact List.mem_append_right (f a) ih

private theorem gd_atom_replay_l (es : List gb_prog) (a : gd_atom) (h : ∀ e ∈ gd_args a, e ∈ es) :
    gd_val (some (lc_batch_bnd (gb_queries es))) a = gd_val none a := by
  let n := lc_batch_bnd (gb_queries es)
  have replay := (gb_joint_l es).2.1
  cases a with
  | test flag e =>
    have bound := (replay e (h e (.head _))).2
    cases flag with
    | member _ => exact decide_eq_true (Nat.lt_trans (Nat.lt_succ_self _) bound)
    | inNext _ | full | noMax | maximal => rfl
  | sameCut r e =>
    have bound := Nat.lt_trans (Nat.lt_succ_self _) (replay e (h e (.head _))).2
    exact decide_eq_false (fun eq => (Nat.ne_of_lt bound) eq.symm)
  | numRel rel a b =>
    change rel (gb_val (lc_at n) a) (gb_val (lc_at n) b) = rel (gb_val Option.isSome a) (gb_val Option.isSome b)
    rw [(replay a (h a (.head _))).1, (replay b (h b (.tail _ (.head _)))).1]

private theorem gd_disj_congr_l (u v : gd_atom → Bool) (c : gd_clause)
    (agree : ∀ lit ∈ c, u lit.1 = v lit.1) : gd_disj c u = gd_disj c v := by
  induction c with
  | nil => rfl
  | cons lit ls ih =>
    change ((u lit.1 == lit.2) || gd_disj ls u) = ((v lit.1 == lit.2) || gd_disj ls v)
    rw [agree lit (.head _), ih (fun l h => agree l (.tail _ h))]

/-- 对未知真假也逐叶回放。若有限赋值下根为假，实际命中的原始子句
    在完整取值下已经为假；不会因改变回溯路径而忽略另一个父结点的来源。 -/
theorem gd_trace_l {L : Type} (src : L → gd_clause) {c}
    (t : lc_cert (fun l => gd_disj (src l)) c) :
    let es := (gd_leaves t).flatMap (fun l => (src l).flatMap (fun x => gd_args x.1))
    let v := gd_val (some (lc_batch_bnd (gb_queries es)))
    (∀ l ∈ gd_leaves t, gd_disj (src l) v = gd_disj (src l) (gd_val none)) ∧
      (c v = false → gd_disj (src (lc_origin v t)) (gd_val none) = false) := by
  let inputs (l : L) := (src l).flatMap (fun x => gd_args x.1)
  let es := (gd_leaves t).flatMap inputs
  let v := gd_val (some (lc_batch_bnd (gb_queries es)))
  have roots (l : L) (hl : l ∈ gd_leaves t) : gd_disj (src l) v = gd_disj (src l) (gd_val none) :=
    gd_disj_congr_l _ _ _ fun lit h => gd_atom_replay_l es lit.1 fun e he =>
      gd_flat_l inputs hl (gd_flat_l (fun x => gd_args x.1) h he)
  exact ⟨roots, fun miss => (roots _ (gd_origin_in_l v t)).symm.trans (lc_origin_l v t miss)⟩

/-!
**一般有限成员图的纸面延拓，取 p=ω。** 在完整取值里列出两边所有原始实例的全部
闭子项值，先按外延等词合并。令 λ=ω+ω，保留图内全部秩小于 λ 的值。取 N 大于
已用层数，并使 ω+N 大于这些旧值的秩。对 i≥r，Kᵣ(i) 的秩为 ω+i，这由前段
递推直接得到。故改写 Bᵣ 后它与旧值之间的成员、等词均不变。各 Bᵣ 原先同秩 λ，
各新前段同秩 ω+N。不同层的新前段仍不相等：较浅前段沿较短的成员链能到达无限
集合，较深前段在这个长度只能到达有限前段（N 大于各层数）。

其余高秩顶点按正成员边拓扑排序。给每个顶点一个不同的、秩高于所有已固定值的
标记，再收下它的所有正前驱。可取标记为 {ω+N+2, j}。只有对应的新顶点含该标记，
有限步后所有秩仍小于 λ。高秩顶点不能属于旧值或 Bᵣ，因为这些集合的元素都在
V_λ 里。这样在 V_λ 中兑现整个有限图，并沿新参数元组搬运 Skolem 表和正文真值名。
这段延拓需要先有完整取值；无前提保证分支的具体来源由 gd_joint_l 给出。
-/

end HerbrandGapBatch
