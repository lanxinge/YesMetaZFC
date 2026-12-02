import HerbrandCollection.LastConflict

/-!
# 漏项索引和其来源的共同赋值

取 k(n)=ω+n，以 P(n) 表示 k(n)∈b。先在 P 恒真的取值中重算整个证明支持，
再把 b 换成一个有限前段。除首个漏项外，还允许一个读取整列最大下标的生产者。
其「没有最大下标」分支会产生新的正成员义务 P(y+1)。
-/

namespace HerbrandGapBatch

open HerbrandLastConflict
set_option autoImplicit false

/-! ## 完整候选有直接的树表示 -/

inductive gb_set : Type 1 where
  | node (ι : Type) (f : ι → gb_set)

def gb_same (x y : gb_set) : Prop :=
  match x, y with
  | .node _ f, .node _ g =>
    (∀ i, ¬ ¬ (∃ j, gb_same (f i) (g j))) ∧ (∀ j, ¬ ¬ (∃ i, gb_same (f i) (g j)))
termination_by structural x

theorem gb_refl_l (x : gb_set) : gb_same x x := by
  induction x with
  | node ι f ih =>
    exact ⟨fun i no => no ⟨i, ih i⟩, fun i no => no ⟨i, ih i⟩⟩

def gb_mem (z : gb_set) : gb_set → Prop
  | .node _ f => ¬ ¬ (∃ i, gb_same z (f i))

def gb_succ : gb_set → gb_set
  | x@(.node ι f) => .node (Option ι) (fun | none => x | some i => f i)

theorem gb_succ_mem_l (z x : gb_set) :
    gb_mem z (gb_succ x) ↔ ¬ ¬ (gb_mem z x ∨ gb_same z x) := by
  cases x with
  | node ι f =>
    constructor
    · intro h no
      apply h
      intro ⟨i, e⟩
      cases i with
      | none => exact no (.inr e)
      | some i => exact no (.inl (fun miss => miss ⟨i, e⟩))
    · intro h no
      apply h
      intro pick
      rcases pick with old | eq
      · exact old (fun ⟨i, e⟩ => no ⟨some i, e⟩)
      · exact no ⟨none, eq⟩

def gb_iter (p : gb_set) : Nat → gb_set
  | 0 => p
  | n + 1 => gb_succ (gb_iter p n)

def gb_range (p : gb_set) : gb_set := .node Nat (gb_iter p)
def gb_omega : gb_set := gb_range (.node Empty Empty.elim)

/-- j 是本次产生的实际下标。第 j 个分支直接兑现 p+j，即使 j 随上游改值而改变。 -/
theorem gb_range_l (p : gb_set) (j : Nat) : gb_mem (gb_iter p j) (gb_range p) :=
  fun miss => miss ⟨j, gb_refl_l _⟩

/-- 正文可以任意量化。若其见证用自然数编号，实际收集容器取 gb_range p。
    有漏行就用作 h，否则只在本行的双重否定延续内取编号，避免全域选择。 -/
theorem gb_index_source_l {X : Type} (d : X) (a : X → Prop) (r : X → Nat → Prop) (p : gb_set) :
    ¬ ¬ (∃ h, ∀ i, ¬ ¬ (∃ w : Nat, gb_mem (gb_iter p w) (gb_range p) ∧
      ∀ u : Nat, a i → (¬a h ∨ ¬ ¬r h u) → ¬ ¬r i w)) := by
  intro closed
  have covered (i : X) (hi : a i) : ¬ ¬ (∃ w, r i w) := by
    intro miss
    apply closed
    refine ⟨i, fun _ reject => reject ⟨0, gb_range_l _ _, fun u _ gate => ?_⟩⟩
    exact (gate.elim (fun off => off hi) (fun yes => yes (fun hu => miss ⟨u, hu⟩))).elim
  apply closed
  refine ⟨d, fun i reject => ?_⟩
  have ai : ¬ ¬a i := fun off => reject ⟨0, gb_range_l _ _, fun _ hi _ => (off hi).elim⟩
  exact ai fun hi => covered i hi fun ⟨w, yes⟩ =>
    reject ⟨w, gb_range_l _ _, fun _ _ _ miss => miss yes⟩

/-! ## 数值读数及其原始公式

first(d) 返回 d 以上的首个漏项，无漏项时取 d，因此 g(b)=first(0)。
past(d) 若有最大已覆盖下标 x，返回 x+d+1，否则返回 d+1。
higher(x) 是否定「x 最大」时使用的反例。spare 表示未激活的反例项。
lookup 和 inNext 读取候选集合及其前段族；它们的集合论来源见 GapDiagram。
-/

inductive gb_fn where | first | past | higher | spare | lookup (level : Nat)
inductive gb_flag where | member (level : Nat) | inNext (level : Nat) | full | maximal | noMax

def gb_read : gb_fn → Nat → Nat
  | .first, d => d
  | .past, d | .higher, d | .lookup _, d => d + 1
  | .spare, _ => 0

def gb_flag_val (p : Option Nat → Bool) : gb_flag → Nat → Bool
  | .member _, i => p (some i)
  | .full, _ | .noMax, _ => true
  | .maximal, _ | .inNext _, _ => false

/-- 每次调用的续步可以使用刚刚产生的数值；不同来源共用同一套符号解释。 -/
inductive gb_prog where
  | ret (n : Nat)
  | ask (flag : gb_flag) (i : Nat) (yes no : gb_prog)
  | call (fn : gb_fn) (i : Nat) (next : Nat → gb_prog)

def gb_val (p : Option Nat → Bool) : gb_prog → Nat
  | .ret n => n
  | .ask flag i yes no => if gb_flag_val p flag i then gb_val p yes else gb_val p no
  | .call fn i next => gb_val p (next (gb_read fn i))

/-- 记录调用的实参及改写后的返回值，包括随后被丢弃的数；二选一的两个子程序都保留。 -/
def gb_uses : gb_prog → List Nat
  | .ret n => [n]
  | .ask _ i yes no => i :: (gb_uses yes ++ gb_uses no)
  | .call fn i next =>
    let j := gb_read fn i
    i :: j :: gb_uses (next j)

theorem gb_seen_l (p : Option Nat → Bool) (e : gb_prog) : gb_val p e ∈ gb_uses e := by
  induction e with
  | ret n => exact .head _
  | call fn i next ih => exact .tail _ (.tail _ (ih _))
  | ask flag i yes no iy inn =>
    change (if gb_flag_val p flag i then _ else _) ∈ _ :: (_ ++ _)
    cases gb_flag_val p flag i with
    | false => exact .tail i (List.mem_append_right _ inn)
    | true => exact .tail i (List.mem_append_left _ iy)

theorem gb_source_l {e : gb_prog} {es : List gb_prog} (he : e ∈ es) {i : Nat}
    (hi : i ∈ gb_uses e) : i ∈ es.flatMap gb_uses := by
  induction he with
  | head => exact List.mem_append_left _ hi
  | tail q _ ih => exact List.mem_append_right (gb_uses q) ih

/-- 先同时改写所有见证和全称读数，把剩余的成员测试交给已有的问答回放。 -/
def gb_code : gb_prog → lc_query
  | .ret n => .ret (some n)
  | .ask (.member _) i yes no => .ask (some i) (gb_code yes) (gb_code no)
  | .ask .full _ yes _ | .ask .noMax _ yes _ => gb_code yes
  | .ask .maximal _ _ no | .ask (.inNext _) _ _ no => gb_code no
  | .call fn i next => gb_code (next (gb_read fn i))

private theorem gb_code_l (p : Option Nat → Bool) (e : gb_prog) :
    lc_run p (gb_code e) = some (gb_val p e) := by
  induction e with
  | ret n => rfl
  | call fn i next ih => exact ih (gb_read fn i)
  | ask flag i yes no iy inn =>
    cases flag with
    | full | noMax => exact iy
    | maximal | inNext _ => exact inn
    | member _ =>
      change (if p (some i) then _ else _) = some (if p (some i) then _ else _)
      cases p (some i) with
      | false => exact inn
      | true  => exact iy

def gb_first_body (p : Option Nat → Bool) (d y : Nat) : Prop :=
  (d ≤ y ∧ p (some y) = false ∧ ∀ n, d ≤ n → n < y → p (some n) = true) ∨
    (y = d ∧ gb_flag_val p .full d = true)

def gb_past_body (p : Option Nat → Bool) (d y : Nat) : Prop :=
  (∃ x, gb_flag_val p .maximal x = true ∧ y = x+d+1) ∨
    (y = d+1 ∧ gb_flag_val p .noMax 0 = true)

/-- 同时核对所有来源的这组实例。两种单点源收集均可取 ω 作容器，
    下列两项直接给出其正面见证。全称定义的反向见证也使用同一张表。 -/
structure gb_rows (p : Option Nat → Bool) (d i j : Nat) : Prop where
  main : p (some i) = true
  first : gb_first_body p d (gb_read .first d)
  full : gb_flag_val p .full d = true → d ≤ j → p (some j) = true
  fullFail : gb_flag_val p .full d = false →
    d ≤ gb_read .spare d ∧ p (some (gb_read .spare d)) = false
  past : gb_past_body p d (gb_read .past d)
  maximal : gb_flag_val p .maximal i = true →
    p (some i) = true ∧ (i < j → p (some j) = false)
  counter : gb_flag_val p .maximal i = false → p (some i) = true →
    i < gb_read .higher i ∧ p (some (gb_read .higher i)) = true
  noMax : gb_flag_val p .noMax 0 = true → gb_flag_val p .maximal j = false
  noMaxFail : gb_flag_val p .noMax 0 = false → gb_flag_val p .maximal (gb_read .spare 0) = true

theorem gb_rows_l (n d i j : Nat) (hi : i+1 < n) (hj : j < n) :
    gb_rows (lc_at n) d i j where
  main := decide_eq_true (Nat.lt_trans (Nat.lt_succ_self _) hi)
  first := .inr ⟨rfl, rfl⟩
  full := fun _ _ => decide_eq_true hj
  fullFail := fun h => Bool.noConfusion h
  past := .inr ⟨rfl, rfl⟩
  maximal := fun h => Bool.noConfusion h
  counter := fun _ _ => ⟨Nat.lt_succ_self _, decide_eq_true hi⟩
  noMax := fun _ => rfl
  noMaxFail := fun h => Bool.noConfusion h

private theorem gb_map_l {α β : Type} (f : α → β) {e : α} {es : List α} (h : e ∈ es) :
    f e ∈ es.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

/-- 原始项和每次调用的内部测试共用这一列问答。 -/
def gb_queries (es : List gb_prog) : List lc_query :=
  es.map gb_code ++ (es.flatMap gb_uses).map (fun i => lc_query.ret (some i))

/-- 即使最终 j 很小，它的子推导中较大的测试点也要留下后继的空间。 -/
theorem gb_internal_l (es : List gb_prog) {k : Nat} (hk : k ∈ es.flatMap gb_uses) :
    k+1 < lc_batch_bnd (gb_queries es) := by
  have mark := gb_map_l (fun i => lc_query.ret (some i)) hk
  exact ((lc_batch_replay_l (gb_queries es)).2 _ (List.mem_append_right _ mark)).2 k rfl

/-- 一次取遍全部原始叶子的下标及来源测试，得到同一个有限截段。
    数值回放逐项相等，故所有共享数值、等式和函数合同性同时保留；
    每一次否定最大性的测试还实际取得一个更大的已覆盖下标。 -/
theorem gb_joint_l (es : List gb_prog) :
    let n := lc_batch_bnd (gb_queries es)
    0 < n ∧ (∀ e ∈ es, gb_val (lc_at n) e = gb_val Option.isSome e ∧ gb_val (lc_at n) e + 1 < n) ∧
      ∀ d, ∀ i ∈ es, ∀ j ∈ es, gb_rows (lc_at n) d (gb_val (lc_at n) i) (gb_val (lc_at n) j) := by
  let n := lc_batch_bnd (gb_queries es)
  have batch := lc_batch_replay_l (gb_queries es)
  have replay (e : gb_prog) (he : e ∈ es) :
      gb_val (lc_at n) e = gb_val Option.isSome e ∧ gb_val (lc_at n) e + 1 < n := by
    obtain ⟨eq, _⟩ := batch.2 (gb_code e) (List.mem_append_left _ (gb_map_l gb_code he))
    exact ⟨Option.some.inj ((gb_code_l (lc_at n) e).symm.trans (eq.trans (gb_code_l _ e))),
      gb_internal_l es (gb_source_l he (gb_seen_l (lc_at n) e))⟩
  exact ⟨batch.1, replay, fun d i hi j hj =>
    gb_rows_l n d _ _ (replay i hi).2 (Nat.lt_trans (Nat.lt_succ_self _) (replay j hj).2)⟩

end HerbrandGapBatch
