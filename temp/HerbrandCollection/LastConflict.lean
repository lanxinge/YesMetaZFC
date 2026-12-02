import HerbrandCollection

/-!
# 最后一条冲突的来源

一次试填沿整棵归结树共用。先找出这次试填违反的原始叶子，再在新一轮改值。
下面的具体推导把无穷公理的两条实例与收集正文中「存在极大元」的展开接在一起。
-/

namespace HerbrandLastConflict

set_option autoImplicit false

/-- 叶子标签保留原始公理及其实例。换序、合并重复文字由逐赋值的等式记录。 -/
inductive lc_cert {A L : Type} (src : L → (A → Bool) → Bool) :
    ((A → Bool) → Bool) → Type where
  | leaf (j : L) : lc_cert src (src j)
  | cut (p : A) {c d : (A → Bool) → Bool}
      (pos : lc_cert src (fun s => s p || c s)) (neg : lc_cert src (fun s => !(s p) || d s)) :
      lc_cert src (fun s => c s || d s)
  | norm {c d : (A → Bool) → Bool} (t : lc_cert src c) (e : ∀ s, c s = d s) : lc_cert src d

def lc_origin {A L : Type} {src : L → (A → Bool) → Bool} {c} (s : A → Bool) :
    lc_cert src c → L
  | .leaf j => j
  | .cut p pos neg => if s p then lc_origin s neg else lc_origin s pos
  | .norm t _ => lc_origin s t

/-- 根为假时，按主元选出的那个原始实例也为假。 -/
theorem lc_origin_l {A L : Type} {src : L → (A → Bool) → Bool} {c}
    (s : A → Bool) (t : lc_cert src c) (miss : c s = false) :
    src (lc_origin s t) s = false := by
  induction t with
  | leaf _ => exact miss
  | norm _ e ih => exact ih ((e s).trans miss)
  | @cut p c d pos neg ip iq =>
    have parts (a b : Bool) : (a || b) = false → a = false ∧ b = false := by
      cases a <;> cases b <;> decide
    have h := parts (c s) (d s) miss
    cases ep : s p with
    | false =>
      have hp : (s p || c s) = false := by rw [ep, h.1]; rfl
      change src (if s p then lc_origin s neg else lc_origin s pos) s = false
      rw [ep]
      exact ip hp
    | true =>
      have hq : (!(s p) || d s) = false := by rw [ep, h.2]; rfl
      change src (if s p then lc_origin s neg else lc_origin s pos) s = false
      rw [ep]
      exact iq hq

inductive lc_atom where | mem | succMem | edge | maximal
inductive lc_source where | infMem | infEdge | maxMem | maxTest

/-- A 为 w∈I，B 为 s(w)∈I，E 为 w∈s(w)，M 为 w 是 I 的极大元。 -/
def lc_rows : lc_source → (lc_atom → Bool) → Bool
  | .infMem, s  => s .succMem || !(s .mem)
  | .infEdge, s => s .edge || !(s .mem)
  | .maxMem, s  => s .mem || !(s .maximal)
  | .maxTest, s => !(s .succMem) || (!(s .edge) || !(s .maximal))

/-- 三次实际归结只导出 ¬M。最后一步仍保留这个文字。 -/
def lc_max_trace : lc_cert lc_rows (fun s => !(s .maximal)) := by
  have b := lc_cert.cut (src := lc_rows) .succMem
    (c := fun s => !(s .mem)) (d := fun s => !(s .edge) || !(s .maximal))
    (.leaf (src := lc_rows) lc_source.infMem) (.leaf (src := lc_rows) lc_source.maxTest)
  have e := lc_cert.cut (src := lc_rows) .edge
    (c := fun s => !(s .mem)) (d := fun s => !(s .mem) || !(s .maximal))
    (.leaf (src := lc_rows) lc_source.infEdge) (b.norm (by
      intro s
      cases s .mem <;> cases s .edge <;> rfl))
  have a := lc_cert.cut (src := lc_rows) .mem
    (c := fun s => !(s .maximal)) (d := fun s => !(s .maximal))
    (.leaf (src := lc_rows) lc_source.maxMem) (e.norm (by intro s; cases s .mem <;> rfl))
  exact a.norm (by intro s; cases s .maximal <;> rfl)

/-- 实际给出错误叶子的标签；不需要假定已存在一份 ZF 的空子句证明。 -/
theorem lc_failed_source_l (s : lc_atom → Bool) (h : s .maximal = true) :
    lc_rows (lc_origin s lc_max_trace) s = false := by
  apply lc_origin_l
  rw [h]
  rfl

/-! ## 一般收集来源的两次试填

先令 b 为空、所有行见证都取默认值，保留 h 可变。q(h) 是这时原推导实际
代入前件的那些试探项。负支只需守住这张表；正支可改写 b 及所有行见证。
两条推导都在双重否定下进行，不判定集合论正文，也不选择全域的 Skolem 函数。
-/

/-- 揭开负支后，正支在第 i 行真正需要的只是 q(i) 里的一项。 -/
theorem lc_probe_cut_l {D : Type} (a : D → Prop) (r : D → D → Prop) (q : D → List D) :
    ¬ ¬ ((∃ h, a h ∧ ∀ u ∈ q h, ¬r h u) ∨
      (∀ i, a i → ¬ ¬ (∃ u, u ∈ q i ∧ r i u))) := by
  intro closed
  apply closed
  right
  intro i hi miss
  exact closed (.inl ⟨i, hi, fun u hu yes => miss ⟨u, hu, yes⟩⟩)

/-- 候选集取全部负试探的有限表 c。直接证明有界前束式的负解释；
    不需要全域选择函数，正面的行 i 仍可任意代入。 -/
theorem lc_bounded_rows_l {D : Type} (d : D) (a : D → Prop) (r : D → D → Prop)
    (c : List D) : ¬ ¬ (∃ h, ∀ i, ¬ ¬ (∃ w, ∀ u ∈ c, a i →
      (¬a h ∨ ¬ ¬r h u) → w ∈ c ∧ ¬ ¬r i w)) := by
  intro closed
  apply lc_probe_cut_l a r (fun _ => c)
  intro cut
  rcases cut with ⟨h, ha, miss⟩ | covered
  · apply closed
    exact ⟨h, fun _ reject => reject ⟨d, fun u hu _ gate =>
      (gate.elim (fun off => off ha) (fun yes => yes (miss u hu))).elim⟩⟩
  · apply closed
    refine ⟨d, fun i reject => ?_⟩
    have ni : ¬ ¬a i := fun off => reject ⟨d, fun _ _ hi _ => (off hi).elim⟩
    exact ni fun hi => covered i hi fun ⟨w, hw, yes⟩ =>
      reject ⟨w, fun _ _ _ _ => ⟨hw, fun miss => miss yes⟩⟩

/-- 单个负试探可以读取整个 b 和行见证函数。先读空候选，正支随后只需单点候选。
    i 任意，故正面的挑战可以随 b、h、w 一起改变。 -/
theorem lc_one_probe_l {D : Type} (d : D) (a : D → Prop) (r : D → D → Prop)
    (read : List D → (D → D) → D) :
    ¬ ¬ (∃ (b : List D) (h : D) (w : D → D), ∀ i, a i →
      (¬a h ∨ ¬ ¬r h (read b w)) → w i ∈ b ∧ ¬ ¬r i (w i)) := by
  let u := read [] (fun _ => d)
  intro closed
  have covered (i : D) (hi : a i) : ¬ ¬r i u := by
    intro miss
    apply closed
    refine ⟨[], i, fun _ => d, fun _ _ gate => ?_⟩
    exact (gate.elim (fun outside => outside hi) (fun yes => yes miss)).elim
  exact closed ⟨[u], d, fun _ => u, fun i hi _ => ⟨.head _, covered i hi⟩⟩

/-- 负试探若是 h 本身，正支取 b=a、w(i)=i，负支仍可取空候选。
    布尔开关直接限定在这两个已有的集合上。 -/
theorem lc_self_counter_l {D : Type} (d : D) (a : D → Prop) (r : D → D → Prop) :
    ¬ ¬ (∃ (keep : Bool) (h : D), ∀ i, a i → (¬a h ∨ ¬ ¬r h h) →
      keep = true ∧ ¬ ¬r i i) := by
  intro closed
  have diagonal (i : D) (hi : a i) : ¬ ¬r i i := by
    intro miss
    exact closed ⟨false, i, fun _ _ gate =>
      (gate.elim (fun off => off hi) (fun yes => yes miss)).elim⟩
  exact closed ⟨true, d, fun i hi _ => ⟨rfl, diagonal i hi⟩⟩

/-!
**多个来源的纸面消去。** 固定原始叶子的支持，把同一组 Skolem 符号的所有调用放在一起。
弱收集记录负试探 u，精确替换记录像集等价式测试的 y。若这些闭项使用另一组的符号，
当前组依赖那一组。没有有向环时按依赖顺序构造有限集合 C，收下本组所有这类试探。
收集令 F 为常值 C，上面的有界前束式处理 h、w。替换在 C 内分离出满足
「存在 x∈a 使 φ(x,y)」的 y。两者都对任意源参数成立，故代入项和正面挑战
可以读取其余组。所有别名一起改写，剩余的非逻辑叶子都是策梅洛公理的实例。
这段是针对有限来源依赖图的纸面论证，下面的循环不满足这个图条件。
-/

/-! 在 V_(ω+ω) 中取 k(n)=ω+n，g(b) 为首个 k(n)∉b 的 n，无漏项时取 0。
    两者均可取自源为 {0} 的收集行。令 b 含 k(0),…,k(m)，在这些值以外不含
    k(n)。主收集行强制 g≤m。另一个原始行要求 g 为首个漏项或在「没有漏项」
    的默认支取零。取其前件试探 m+1 可激活该行。默认支的全称测试取 j≤m
    及 j=g+1；前者已全部满足。以下给出同一批中剩下的精确约束。 -/

def lc_gap_packet (m g : Nat) (full : Bool) : Prop :=
  g ≤ m ∧ ((m < g ∧ ∀ j, j < g → j ≤ m) ∨ (g = 0 ∧ full = true)) ∧
    (full = true → g + 1 ≤ m) ∧ (full = false → m < m + 1)

/-- 旧读数 full=false 的两支都关闭。改写全称读数后，唯一残余是 g=0。 -/
theorem lc_gap_repair_l (m g : Nat) (full : Bool) :
    lc_gap_packet (m+1) g full ↔ g = 0 ∧ full = true := by
  constructor
  · intro ⟨inside, first, _⟩
    exact first.elim (fun ⟨outside, _⟩ => (Nat.not_lt_of_ge inside outside).elim) id
  · intro ⟨hg, hf⟩
    rw [hg, hf]
    exact ⟨Nat.zero_le _, .inr ⟨rfl, rfl⟩, fun _ => Nat.succ_le_succ (Nat.zero_le _),
      fun _ => Nat.lt_succ_self _⟩

/-! ## 有限问答不能总命中有限序数的末项

对一个遗传有限集合先判定它是不是有限序数。some k 表示序数 k，none 表示非序数。
后者在所有试填的有限序数及虚拟的 ω 中，成员测试都答假。
-/

inductive lc_query where
  | ret (x : Option Nat)
  | ask (x : Option Nat) (yes no : lc_query)

def lc_run (v : Option Nat → Bool) : lc_query → Option Nat
  | .ret x => x
  | .ask x yes no => if v x then lc_run v yes else lc_run v no

def lc_at (n : Nat) : Option Nat → Bool
  | none => false
  | some k => decide (k < n)

def lc_bnd : lc_query → Nat
  | .ret none => 1
  | .ret (.some k) => k + 2
  | .ask none _ no => lc_bnd no
  | .ask (.some j) yes _ => (j + 1) + lc_bnd yes

/-- 同一个界保证回放经过完全相同的查询，且序数输出的后继仍在试填的 n 中。 -/
theorem lc_replay_l (d : lc_query) (n : Nat) (h : lc_bnd d ≤ n) :
    lc_run (lc_at n) d = lc_run Option.isSome d ∧
    ∀ k, lc_run (lc_at n) d = some k → k + 1 < n := by
  induction d with
  | ret x =>
    constructor
    · rfl
    · intro k hk
      cases hk
      exact h
  | ask x yes no iy inn =>
    cases x with
    | none => exact inn h
    | some j =>
      have hj : j < n := Nat.le_trans (Nat.le_add_right _ _) h
      have he : lc_at n (some j) = true := decide_eq_true hj
      have runEq : lc_run (lc_at n) (.ask (some j) yes no) = lc_run (lc_at n) yes := by
        change (if lc_at n (some j) then lc_run _ yes else lc_run _ no) = lc_run _ yes
        rw [he]
        rfl
      have tail := iy (Nat.le_trans (Nat.le_add_left _ _) h)
      exact ⟨runEq.trans tail.1, fun k hk => tail.2 k (runEq.symm.trans hk)⟩

def lc_batch_bnd : List lc_query → Nat
  | [] => 1
  | d :: ds => lc_bnd d + lc_batch_bnd ds

/-- 同一个 n 回放整批问答；每个序数输出及其后继都落在 n 中。 -/
theorem lc_batch_replay_l (ds : List lc_query) :
    let n := lc_batch_bnd ds
    0 < n ∧ ∀ d ∈ ds, lc_run (lc_at n) d = lc_run Option.isSome d ∧
      ∀ k, lc_run (lc_at n) d = some k → k + 1 < n := by
  have hp : 0 < lc_batch_bnd ds := by
    induction ds with
    | nil => exact Nat.zero_lt_succ _
    | cons q qs ih => exact Nat.lt_of_lt_of_le ih (Nat.le_add_left _ _)
  have hb : ∀ d ∈ ds, lc_bnd d ≤ lc_batch_bnd ds := by
    clear hp
    induction ds with
    | nil => intro d hd; cases hd
    | cons q qs ih =>
      intro d hd
      cases hd with
      | head => exact Nat.le_add_right _ _
      | tail _ h => exact Nat.le_trans (ih _ h) (Nat.le_add_left _ _)
  exact ⟨hp, fun d h => lc_replay_l d _ (hb d h)⟩

/-- 对整批同时构造正的 n；在 n 中的每个被询问的源点，其后继也在 n 中。 -/
theorem lc_batch_exit_l (ds : List lc_query) :
    let n := lc_batch_bnd ds
    0 < n ∧ ∀ d ∈ ds, ∀ k, lc_run (lc_at n) d = some k → k + 1 < n := by
  have h := lc_batch_replay_l ds
  exact ⟨h.1, fun d hd => (h.2 d hd).2⟩

/-! ## 回到收集项的另一支

用有限序数和一个极限记号计算这些来源的全部有限实例。后继见证只在成员前件
激活时受约束。每一有限批可把极限记号换成大于所有已出现有限值的有限序数。
-/

inductive lc_point where | fin (n : Nat) | lim

def lc_mem : lc_point → lc_point → Prop
  | .fin i, .fin j => i < j
  | .fin _, .lim => True
  | .lim, _ => False

def lc_succ : lc_point → lc_point
  | .fin i => .fin (i+1)
  | .lim => .fin 0

theorem lc_inf_l (x z : lc_point) (hx : lc_mem x .lim) :
    lc_mem (lc_succ x) .lim ∧
    (lc_mem z (lc_succ x) ↔ lc_mem z x ∨ z = x) := by
  cases x with
  | lim => exact hx.elim
  | fin i =>
    refine ⟨True.intro, ?_⟩
    cases z with
    | lim => exact ⟨False.elim, fun h => h.elim id (fun e => lc_point.noConfusion e)⟩
    | fin j =>
      apply Nat.lt_succ_iff_lt_or_eq.trans
      exact ⟨fun h => h.elim Or.inl (fun e => .inr (congrArg lc_point.fin e)),
        fun h => h.elim Or.inl (fun e => .inr (lc_point.fin.inj e))⟩

def lc_maximal (y : lc_point) : Prop :=
  lc_mem y .lim ∧ ∀ z, lc_mem z .lim → ¬lc_mem y z

def lc_body (y : lc_point) : Prop :=
  lc_maximal y ∨ (y = .fin 0 ∧ ∀ z, ¬lc_maximal z)

/-- 每个否定极大性测试的反例取原来的后继见证 s(y)。 -/
theorem lc_no_max_l (y : lc_point) : ¬lc_maximal y := by
  intro ⟨hy, hm⟩
  obtain ⟨hs, he⟩ := lc_inf_l y y hy
  exact hm (lc_succ y) hs (he.mpr (.inr rfl))

/-- 对任意源 a、行 i 和前件试探 u，共用 b={0}、wᵢ=0。包含读回 b 的闭项。 -/
theorem lc_collection_l (a i u : lc_point) :
    (lc_mem (.fin 0) a ∧ ¬lc_body u) ∨ ¬lc_mem i a ∨
      (lc_mem (.fin 0) (.fin 1) ∧ lc_body (.fin 0)) :=
  .inr (.inr ⟨Nat.zero_lt_succ _, .inr ⟨rfl, lc_no_max_l⟩⟩)

end HerbrandLastConflict
