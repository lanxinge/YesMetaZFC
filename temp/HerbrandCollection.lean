import Init

/-!
# 弱收集的有限 Herbrand 实例与重新赋值

源公式见 `YesMetaZFC/SetTheory/Axioms/Common.lean` 中的 `Schema.collectionCore`。
把同一个闭原子在整批中分配到同一坐标；等式、合同性和正文的展开都参加批次求值。
在对象公式中先取收集项 b 和失败前件的候选 h，再取行 i 的见证 wᵢ，最后代入试探项 u。
于是激活条件是 i∈a ∧ (h∉a ∨ φ(h,u))，结论是 wᵢ∈b ∧ φ(i,wᵢ)。
以下从闭实例起处理有限赋值。
-/

namespace HerbrandCollection

set_option autoImplicit false

/-- 依次为 n 个不同的闭原子存放真值。 -/
def hc_bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × hc_bits n

/-- 优先沿用假值；只有整个假分支找不到补全时，才改试真分支。 -/
def hc_fill : (n : Nat) → (hc_bits n → Bool) → hc_bits n
  | 0, _ => ()
  | n + 1, f =>
    let s := hc_fill n (fun t => f (false, t))
    if f (false, s) then (false, s)
    else (true, hc_fill n (fun t => f (true, t)))

/-- 固定任意新外部赋值后，投影同时给出实际的补全。归纳量是剩余私有原子数。 -/
theorem hc_fill_l (n : Nat) (f : hc_bits n → Bool) :
    f (hc_fill n f) = true ↔ ∃ s, f s = true := by
  constructor
  · exact fun h => ⟨_, h⟩
  · induction n with
    | zero =>
      intro ⟨s, h⟩
      cases s
      exact h
    | succ n ih =>
      intro ⟨⟨b, s⟩, h⟩
      unfold hc_fill
      dsimp only
      cases h₀ : f (false, hc_fill n (fun t => f (false, t))) with
      | true => exact h₀
      | false =>
        cases b with
        | false => exact Bool.noConfusion (h₀.symm.trans (ih (fun t => f (false, t)) ⟨s, h⟩))
        | true  => exact ih (fun t => f (true, t)) ⟨s, h⟩

/-- 五个实参分别为 h∈a、φ(h,u)、i∈a、wᵢ∈b、φ(i,wᵢ)。同一 i 的各行共用 wᵢ。 -/
def hc_row (ha hu ia wb iw : Bool) : Bool :=
  (ha && !hu) || !ia || (wb && iw)

private theorem hc_and_l (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

def hc_proj (n : Nat) (f : hc_bits n → Bool) : Bool := f (hc_fill n f)

/-- 找一种可行的外部改值，使固定旧值 e 之后再也无法补全。没有反例即可保留 e。 -/
def hc_retain (k n : Nat) (f : hc_bits k → Bool → hc_bits n → Bool) (e : Bool) : Bool :=
  !(hc_proj k (fun a =>
    hc_proj (n + 1) (fun t => f a t.1 t.2) && !(hc_proj n (f a e))))

private theorem hc_no_extension_l (n : Nat) (f : hc_bits n → Bool) :
    (!(hc_proj n f)) = true ↔ ∀ s, f s = true → False := by
  constructor
  · intro miss s hs
    have yes : hc_proj n f = true := (hc_fill_l n f).mpr ⟨s, hs⟩
    rw [yes] at miss
    contradiction
  · intro no
    cases h : hc_proj n f with
    | false => rfl
    | true =>
      obtain ⟨s, hs⟩ := (hc_fill_l n f).mp h
      exact (no s hs).elim

theorem hc_retain_l (k n : Nat) (f : hc_bits k → Bool → hc_bits n → Bool) (e : Bool) :
    hc_retain k n f e = true ↔
      ∀ a v s, f a v s = true → ∃ t, f a e t = true := by
  apply (hc_no_extension_l k _).trans
  constructor
  · intro no a v s hs
    cases he : hc_proj n (f a e) with
    | true => exact (hc_fill_l n _).mp he
    | false =>
      have old : hc_proj (n + 1) (fun t => f a t.1 t.2) = true :=
        (hc_fill_l (n + 1) (fun t => f a t.1 t.2)).mpr ⟨(v, s), hs⟩
      exact (no a ((hc_and_l _ _).mpr ⟨old, by rw [he]; rfl⟩)).elim
  · intro keep a bad
    obtain ⟨old, miss⟩ := (hc_and_l _ _).mp bad
    obtain ⟨⟨v, s⟩, hs⟩ := (hc_fill_l (n + 1) (fun t => f a t.1 t.2)).mp old
    have yes : hc_proj n (f a e) = true := (hc_fill_l n _).mpr (keep a v s hs)
    rw [yes] at miss
    contradiction

/-- 一次改等式时仍有效的归结。d 是另一条子句中除否定成员文字外的析取。 -/
theorem hc_guard_l (ha hu ia wb iw e m d : Bool)
    (row : hc_row ha hu ia wb iw = true)
    (congr : e = true → wb = m) (other : (!m || d) = true)
    (active : (ia && (!ha || hu) && e) = true) : d = true := by
  obtain ⟨g, he⟩ := (hc_and_l _ _).mp active
  obtain ⟨hi, hg⟩ := (hc_and_l _ _).mp g
  have hh : (ha && !hu) = false := by
    cases ha <;> cases hu <;> first | rfl | contradiction
  unfold hc_row at row
  rw [hh, hi] at row
  have hm := (congr he).symm.trans ((hc_and_l _ _).mp row).1
  rw [hm] at other
  exact other

/-- 顶点是本轮闭项等价类的编号。边从元素指向集合，允许空路。 -/
inductive hc_walk (r : Nat → Nat → Prop) (s : Nat) : Nat → Prop where
  | refl : hc_walk r s s
  | snoc {x y} : hc_walk r s x → r x y → hc_walk r s y

def hc_dag (r : Nat → Nat → Prop) : Prop :=
  ∀ x y, r x y → ¬hc_walk r y x

def hc_column (r : Nat → Nat → Prop) (w : Nat → Prop) (b x y : Nat) : Prop :=
  r x y ∨ (w x ∧ y = b)

private theorem hc_append_l {r : Nat → Nat → Prop} {x y z}
    (p : hc_walk r x y) (q : hc_walk r y z) : hc_walk r x z := by
  induction q with
  | refl => exact p
  | snoc _ e ih => exact .snoc ih e

private theorem hc_lift_l {r : Nat → Nat → Prop} {w : Nat → Prop} {b x y}
    (p : hc_walk r x y) : hc_walk (hc_column r w b) x y := by
  induction p with
  | refl => exact .refl
  | snoc _ e ih => exact .snoc ih (.inl e)

/-- 使用新边的路可只走一次新边。保留第一次新边前的旧路和最后一次新边后的旧路。 -/
private theorem hc_split_l {r : Nat → Nat → Prop} {w : Nat → Prop} {b x y}
    (p : hc_walk (hc_column r w b) x y) :
    hc_walk r x y ∨ ((∃ z, hc_walk r x z ∧ w z) ∧ hc_walk r b y) := by
  induction p with
  | refl => exact .inl .refl
  | @snoc t u _ e ih =>
    rcases e with e | ⟨hw, rfl⟩
    · rcases ih with p | ⟨k, p⟩
      · exact .inl (.snoc p e)
      · exact .inr ⟨k, .snoc p e⟩
    · rcases ih with p | ⟨k, _⟩
      · exact .inr ⟨⟨t, p, hw⟩, .refl⟩
      · exact .inr ⟨k, .refl⟩

/-- 整列收集边同时加入后无环，恰当且仅当旧图无环且 b 在旧图里到不了任何活跃见证。 -/
theorem hc_column_l (r : Nat → Nat → Prop) (w : Nat → Prop) (b : Nat) :
    hc_dag (hc_column r w b) ↔ hc_dag r ∧ ∀ z, w z → ¬hc_walk r b z := by
  constructor
  · intro h
    exact ⟨fun x y e p => h x y (.inl e) (hc_lift_l p),
      fun z hw p => h z b (.inr ⟨hw, rfl⟩) (hc_lift_l p)⟩
  · intro ⟨h, hw⟩ x y e p
    rcases hc_split_l p with q | ⟨⟨z, q, hz⟩, t⟩
    · rcases e with e | ⟨hx, rfl⟩
      · exact h x y e q
      · exact hw x hx q
    · rcases e with e | ⟨_, rfl⟩
      · exact hw z hz (hc_append_l (.snoc t e) q)
      · exact hw z hz q

/-!
**有限集合实现的纸面构造。** 固定一个满足合同性的等词分支，把明确要求的负成员边也记入表。
新增边必须避开所有负边。由上面的充要判据，过关后正边图可作拓扑排序。
设有 q 个顶点，依次令 Mⱼ={q,j}，Xⱼ={Mⱼ}∪{Xᵢ : i→j}（编号视为有限序数）。
每个 Mⱼ 的秩为 q+1，每个 Xᵢ 的秩至少为 q+2，故标记永远不会被误认作顶点。
只有 Xⱼ 含 Mⱼ，故各顶点不同，且 Xᵢ∈Xⱼ 恰为图中的边。最大秩至多 2q+1。
这只兑现本批的闭原子。单独一张命题表若未纳入相应的无环后果，也可能接受循环赋值。
-/

/-- a={0}，正文在 q 成立时取 y=0，否则取 y=1。在 i=0 处同时用 u=0、u=1。
    外部位 p、r 表示 0∈b、1∈b；三个待重赋值的位是 w=0、w=1、w∈b。
    0≠1 的等词约束及两条成员合同性均显式参加求值。 -/
def hc_two (q h p r : Bool) (s : hc_bits 3) : Bool :=
  let (e₀, e₁, m, _) := s
  let v := if q then e₀ else e₁
  hc_row h q true m v && hc_row h (!q) true m v &&
    !(e₀ && e₁) && (!e₀ || (m == p)) && (!e₁ || (m == r))

/-- 消尽三个私有位后，整个批次对两个成员位的精确要求。h∈a 可以任意改值。 -/
theorem hc_two_l (q h p r : Bool) :
    hc_two q h p r (hc_fill 3 (hc_two q h p r)) = (if q then p else r) := by
  cases q <;> cases h <;> cases p <;> cases r <;> rfl

/-- 同一批的成员位 0∈b 可永久取真。即使 b 同时含 0、1，等式位 w=0 仍无法固定。 -/
theorem hc_two_keep_l :
    hc_retain 3 3 (fun a p s => hc_two a.1 a.2.1 p a.2.2.1 s) true = true ∧
    ∀ v, hc_retain 2 2 (fun a e s => hc_two a.1 a.2.1 true true (e, s)) v = false := by
  exact ⟨rfl, fun v => by cases v <;> rfl⟩

/-- 试填 b={0} 时，这个等式分支可补全恰当且仅当正文的开关 q 成立。 -/
theorem hc_singleton_l (q h : Bool) :
    (∃ s, hc_two q h true false s = true) ↔ q = true := by
  have e : hc_two q h true false (hc_fill 3 (hc_two q h true false)) = q := by
    cases q <;> exact hc_two_l _ h true false
  exact ⟨fun a => e ▸ (hc_fill_l 3 _).mpr a,
    fun a => (hc_fill_l 3 _).mp (e.trans a)⟩

/-- 奇数个相邻不等式把等式链的两个端点分开。 -/
def hc_par : (n : Nat) → hc_bits n → Bool
  | 0, _ => false
  | n + 1, (b, s) => b ^^ hc_par n s

def hc_flip : (n : Nat) → Fin n → hc_bits n → hc_bits n
  | 0, ⟨i, h⟩, _ => (Nat.not_lt_zero i h).elim
  | _ + 1, ⟨0, _⟩, (b, s) => (!b, s)
  | n + 1, ⟨i + 1, h⟩, (b, s) =>
    (b, hc_flip n ⟨i, Nat.lt_of_succ_lt_succ h⟩ s)

private theorem hc_par_flip_l (n : Nat) (i : Fin n) (s : hc_bits n) :
    hc_par n (hc_flip n i s) = !(hc_par n s) := by
  induction n with
  | zero => exact (Nat.not_lt_zero i.val i.isLt).elim
  | succ n ih =>
    obtain ⟨i, hi⟩ := i
    obtain ⟨b, s⟩ := s
    cases i with
    | zero =>
      change (!b ^^ hc_par n s) = !(b ^^ hc_par n s)
      cases b <;> cases hc_par n s <;> rfl
    | succ i =>
      let j : Fin n := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      change (b ^^ hc_par n (hc_flip n j s)) = !(b ^^ hc_par n s)
      rw [ih j s]
      cases b <;> cases hc_par n s <;> rfl

/-! 对集合族 {n,n+1} 的并集反向实例取 j<n。两种见证都含 j，且都属于这对集合。
    以真编码 n、假编码 n+1。收集正文固定为 y=p，单点候选 {n} 迫使首项为真；
    另将末项取为 n+1。可见位仅记录相邻两项是否不等。 -/

theorem hc_union_choices_l (n : Nat) (j : Fin n) (v : Bool) :
    let x := if v then n else n + 1
    (x = n ∨ x = n + 1) ∧ j.val < x := by
  cases v with
  | false => exact ⟨Or.inr rfl, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
  | true  => exact ⟨Or.inl rfl, j.isLt⟩

/-- e 是相邻不等式的真值，z 给出后续各并集见证，x、y 是规定的首末值。 -/
def hc_chain : (n : Nat) → hc_bits n → hc_bits n → Bool → Bool → Bool
  | 0, _, _, x, y => x == y
  | n + 1, (d, e), (v, z), x, y =>
    (((x ^^ v) == d) && hc_chain n e z v y)

/-- 消去所有中间等式；反向递推以 x 异或 d 作为下一个具体见证。 -/
theorem hc_chain_l (n : Nat) (e : hc_bits n) (x y : Bool) :
    (∃ z, hc_chain n e z x y = true) ↔ (x ^^ hc_par n e) = y := by
  induction n generalizing x y with
  | zero =>
    constructor
    · intro ⟨_, h⟩
      cases x <;> cases y <;> first | rfl | contradiction
    · intro h
      exact ⟨(), by cases x <;> cases y <;> first | rfl | contradiction⟩
  | succ n ih =>
    obtain ⟨d, e⟩ := e
    have step (v : Bool) : (((x ^^ v) == d) = true) ↔ v = (x ^^ d) := by
      cases x <;> cases d <;> cases v <;> decide
    have assoc : ((x ^^ d) ^^ hc_par n e) = (x ^^ (d ^^ hc_par n e)) := by
      cases x <;> cases d <;> cases hc_par n e <;> rfl
    constructor
    · intro ⟨⟨v, z⟩, h⟩
      obtain ⟨hv, hz⟩ := (hc_and_l _ _).mp h
      obtain rfl := (step v).mp hv
      exact assoc.symm.trans ((ih e _ y).mp ⟨z, hz⟩)
    · intro h
      obtain ⟨z, hz⟩ := (ih e (x ^^ d) y).mpr (assoc.trans h)
      exact ⟨(x ^^ d, z), (hc_and_l _ _).mpr ⟨(step _).mpr rfl, hz⟩⟩

private theorem hc_chain_singleton_l (n : Nat) (s : hc_bits n) :
    (∃ t, hc_chain n s t true false = true) ↔ hc_par n s = true := by
  apply (hc_chain_l n s true false).trans
  cases hc_par n s <;> decide

/-- 固定原子正文 y=p 和一条收集行，翻转任一可见等式都翻转单点候选的可补全性。 -/
theorem hc_flip_completion_l (n : Nat) (i : Fin n) (s : hc_bits n) :
    (∃ t, hc_chain n (hc_flip n i s) t true false = true) ↔
      ¬(∃ t, hc_chain n s t true false = true) := by
  have e : ((!(hc_par n s)) = true) ↔ ¬(hc_par n s = true) := by
    cases hc_par n s <;> decide
  refine (hc_chain_singleton_l _ _).trans ?_
  rw [hc_par_flip_l]
  exact e.trans ⟨fun hn a => hn ((hc_chain_singleton_l _ _).mp a),
    fun hn a => hn ((hc_chain_singleton_l _ _).mpr a)⟩

end HerbrandCollection
