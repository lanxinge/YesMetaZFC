import YesMetaZFC.SetTheory.Filter.Logic

/-! # 在有穷列上逐次取超滤极限，再沿列长取一次极限

每一格有三个自然数。第一列可全部使用，第二、三列只能使用某个固定
支撑集。每行只读一项时，任意选法给出相同的分布。第三列检测第二列
在支撑集以外能否被识别。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace.Columns
universe u v

noncomputable def bind_l {α : Type u} {β : Type v} (D : Filter α)
    (E : α → Filter β) : Filter β where
  sets p := D.sets (fun i => (E i).sets p)
  univ_mem := D.upward D.univ_mem (fun i _ => (E i).univ_mem)
  upward _ _ h le := D.upward h (fun i hi => (E i).upward hi le)
  inter_mem _ _ p q := D.upward (D.inter_mem p q) (fun i h => (E i).inter_mem h.1 h.2)

theoremₛ bind_ultra_l {α : Type u} {β : Type v} {D : Filter α}
    {E : α → Filter β} (d : D.IsUltrafilter) (e : ∀ i, (E i).IsUltrafilter) :
    (bind_l D E).IsUltrafilter := by
  constructor
  · intro bad
    exact d.1 (D.upward bad (fun i hi => (e i).1 hi))
  · intro G le proper p gp
    apply Classical.byContradiction
    intro no
    have h : (bind_l D E).sets (fun i => ¬ p i) :=
      D.upward ((D.neg_iff_l d (fun i => (E i).sets p)).mpr no)
        (fun i hi => ((E i).neg_iff_l (e i) p).mpr hi)
    exact proper (G.upward (G.inter_mem gp (le _ h)) (fun _ hi => hi.2 hi.1))

abbrev Cell := Nat × Nat × Nat
abbrev Stream := Nat → Cell
abbrev Index := Nat × Stream

def push_l (c : Cell) (x : Stream) : Stream
  | 0 => c
  | i+1 => x i

def view_l (a : Nat → Nat) (x : Stream) (i : Nat) : Nat :=
  match a i with
  | 0 => (x i).1
  | 1 => (x i).2.1
  | _ => (x i).2.2

defₛ Agree_l (A : Nat → Prop) (x y : Stream) : Prop :=
  ∀ i, (x i).1 = (y i).1 ∧ (A i → x i = y i)

defₛ Uses_l {α : Type u} (A : Nat → Prop) (f : Index → α) : Prop :=
  ∀ n x y, Agree_l A x y → f (n,x) = f (n,y)

theoremₛ Uses_l.weaken_l {α : Type u} {A B : Nat → Prop} {f : Index → α}
    (p : Uses_l A f) (le : ∀ i, A i → B i) : Uses_l B f :=
  fun n x y h => p n x y (fun i => ⟨(h i).1,fun a => (h i).2 (le _ a)⟩)

private noncomputable def stage_l (U : Filter Nat) : Nat → Filter Stream
  | 0 => Filter.point_l (fun _ => (0,0,0))
  | n+1 => bind_l U fun a => bind_l U fun b => bind_l U fun c =>
      bind_l (stage_l U n) fun x => Filter.point_l (push_l (a,b,c) x)

noncomputable def measure_l (U : Filter Nat) : Filter Index :=
  bind_l U fun n => bind_l (stage_l U n) fun x => Filter.point_l (n,x)

variable {U : Filter Nat} (u : U.IsUltrafilter) (tail : ∀ k, U.sets (fun n => k ≤ n))

include u in
private theorem stage_ultra_l (n : Nat) : (stage_l U n).IsUltrafilter := by
  induction n with
  | zero => exact Filter.point_ultra_l _
  | succ n ih =>
    exact bind_ultra_l u fun _ => bind_ultra_l u fun _ => bind_ultra_l u fun _ =>
      bind_ultra_l ih fun _ => Filter.point_ultra_l _

include u in
theoremₛ ultra_l : (measure_l U).IsUltrafilter :=
  bind_ultra_l u fun n => bind_ultra_l (stage_ultra_l u n) fun _ => Filter.point_ultra_l _

private theorem step_l (n : Nat) (P : Stream → Prop) :
    (stage_l U (n+1)).sets P ↔ U.sets (fun a => U.sets (fun b => U.sets (fun c =>
      (stage_l U n).sets (fun x => P (push_l (a,b,c) x))))) := by
  rw [stage_l]
  exact U.pointwise_l fun _ => U.pointwise_l fun _ => U.pointwise_l fun _ =>
    (stage_l U n).pointwise_l fun _ => Filter.point_mem_l _ _

private theorem measure_iff_l (P : Index → Prop) :
    (measure_l U).sets P ↔ U.sets (fun n => (stage_l U n).sets (fun x => P (n,x))) :=
  U.pointwise_l fun n => (stage_l U n).pointwise_l fun _ => Filter.point_mem_l _ _

private def cons_l (a : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => a
  | i+1 => x i

private def pick_l (k : Nat) (c : Cell) : Nat :=
  match k with
  | 0 => c.1
  | 1 => c.2.1
  | _ => c.2.2

private theorem view_push_l (a : Nat → Nat) (c : Cell) (x : Stream) :
    view_l a (push_l c x) = cons_l (pick_l (a 0) c) (view_l (fun i => a (i+1)) x) := by
  funext i
  cases i <;> rfl

include u in
private theorem marginal_l (m : Nat) (a : Nat → Nat) (P : (Nat → Nat) → Prop) :
    (stage_l U (m+1)).sets (fun x => P (view_l a x)) ↔
      U.sets (fun b => (stage_l U m).sets (fun y => P (cons_l b (view_l (fun i => a (i+1)) y)))) := by
  rw [step_l]
  simp only [view_push_l]
  match a 0 with
  | 0 => simp only [pick_l,U.const_iff_l u.1]
  | 1 => simp only [pick_l,U.const_iff_l u.1]
  | _+2 => simp only [pick_l,U.const_iff_l u.1]

include u in
private theorem view_stage_l (m : Nat) (a b : Nat → Nat) (P : (Nat → Nat) → Prop) :
    (stage_l U m).sets (fun x => P (view_l a x)) ↔
      (stage_l U m).sets (fun x => P (view_l b x)) := by
  induction m generalizing a b P with
  | zero =>
    rw [stage_l,Filter.point_mem_l,Filter.point_mem_l]
    have zero c : view_l c (fun _ => (0,0,0)) = fun _ => 0 := by
      funext i
      unfold view_l
      split <;> rfl
    rw [zero,zero]
  | succ m ih =>
    rw [marginal_l u,marginal_l u]
    exact U.pointwise_l (fun j => ih _ _ (fun v => P (cons_l j v)))

include u in
/-- 每一行任取一个坐标，整个投影在超滤下有完全相同的分布。 -/
theoremₛ view_iff_l (a b : Nat → Nat) (P : (Nat → Nat) → Prop) :
    (measure_l U).sets (fun t => P (view_l a t.2)) ↔
      (measure_l U).sets (fun t => P (view_l b t.2)) := by
  rw [measure_iff_l,measure_iff_l]
  exact U.pointwise_l (fun n => view_stage_l u n a b P)

include u in
private theorem shadow_stage_l (m i : Nat) (P : Stream → Nat → Prop)
    (ind : ∀ x y, Agree_l (fun j => j ≠ i) x y → ∀ v, P x v ↔ P y v) :
    (stage_l U m).sets (fun x => P x (x i).2.1) ↔
      (stage_l U m).sets (fun x => P x (x i).2.2) := by
  induction m generalizing i P with
  | zero => rw [stage_l,Filter.point_mem_l,Filter.point_mem_l]
  | succ m ih =>
    rw [step_l,step_l]
    cases i with
    | zero =>
      apply U.pointwise_l
      intro a
      let T (v : Nat) := (stage_l U m).sets (fun x => P (push_l (a,0,0) x) v)
      have forget b c v : (stage_l U m).sets (fun x => P (push_l (a,b,c) x) v) ↔ T v := by
        apply (stage_l U m).pointwise_l
        intro x
        apply ind
        intro j
        cases j with
        | zero => exact ⟨rfl,fun bad => (bad rfl).elim⟩
        | succ j => exact ⟨rfl,fun _ => rfl⟩
      simp only [show ∀ a b c x, push_l (a,b,c) x 0 = (a,b,c) from fun _ _ _ _ => rfl,
        forget,U.const_iff_l u.1]
    | succ i =>
      refine U.pointwise_l fun a => U.pointwise_l fun b => U.pointwise_l fun c =>
        ih i (fun x => P (push_l (a,b,c) x)) ?_
      intro x y h
      apply ind
      intro j
      cases j with
      | zero => exact ⟨rfl,fun _ => rfl⟩
      | succ j => exact ⟨(h j).1,fun l => (h j).2 (fun e => l (congrArg Nat.succ e))⟩

include u in
/-- 对于只能读取 A 内完整格子的对象，A 外任一格的第二、第三项可互换。 -/
theoremₛ shadow_l {α : Type u} {A : Nat → Prop} {i : Nat} {f : Index → α} (lim : Uses_l A f)
    (miss : ¬ A i) (P : α → Nat → Prop) :
    (measure_l U).sets (fun t => P (f t) (t.2 i).2.1) ↔
      (measure_l U).sets (fun t => P (f t) (t.2 i).2.2) := by
  rw [measure_iff_l,measure_iff_l]
  apply U.pointwise_l
  intro n
  refine shadow_stage_l u n i (fun x => P (f (n,x))) ?_
  intro x y e v
  rw [(lim.weaken_l (B := fun j => j ≠ i) (fun j a h => miss (h ▸ a))) n x y e]

defₛ Sorted_l (n : Nat) (v : Nat → Nat) : Prop :=
  ∀ i j, i < j → j < n → v i < v j

include u tail in
private theorem sorted_stage_l (n b : Nat) (a : Nat → Nat) :
    (stage_l U n).sets (fun x =>
      (∀ i, i < n → b ≤ view_l a x i) ∧ Sorted_l n (view_l a x)) := by
  induction n generalizing b a with
  | zero =>
    rw [stage_l,Filter.point_mem_l]
    exact ⟨fun i l => (Nat.not_lt_zero _ l).elim,fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    apply (marginal_l u n a (fun v => (∀ i, i < n+1 → b ≤ v i) ∧ Sorted_l (n+1) v)).mpr
    apply U.upward (tail b)
    intro j bj
    apply (stage_l U n).upward (ih (j+1) (fun i => a (i+1)))
    rintro x ⟨bound,sorted⟩
    constructor
    · rintro (_ | i) l
      · exact bj
      · exact Nat.le_trans (Nat.le_succ_of_le bj) (bound _ (Nat.lt_of_succ_lt_succ l))
    · rintro i (_ | k) lt l
      · exact (Nat.not_lt_zero _ lt).elim
      · cases i with
        | zero => exact bound k (Nat.lt_of_succ_lt_succ l)
        | succ i => exact sorted _ _ (Nat.lt_of_succ_lt_succ lt) (Nat.lt_of_succ_lt_succ l)

include u tail in
theoremₛ sorted_l (a : Nat → Nat) (k : Nat) :
    (measure_l U).sets (fun t => k < t.1 ∧ Sorted_l t.1 (view_l a t.2)) := by
  rw [measure_iff_l]
  exact U.upward (tail (k+1)) fun n l => (stage_l U n).upward (sorted_stage_l u tail n 0 a)
    (fun _ p => ⟨l,p.2⟩)

include u tail in
theoremₛ lower_l (a : Nat → Nat) (b i : Nat) :
    (measure_l U).sets (fun t => b ≤ view_l a t.2 i) := by
  rw [measure_iff_l]
  exact U.upward (tail (i+1)) fun n l => (stage_l U n).upward (sorted_stage_l u tail n b a)
    (fun _ p => p.1 _ l)

include tail in
private theorem spare_stage_l (n i : Nat) (lt : i < n) :
    (stage_l U n).sets (fun x => (x i).2.1 < (x i).2.2) := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    rw [step_l]
    cases i with
    | zero =>
      exact U.upward U.univ_mem fun _ _ => U.upward U.univ_mem fun b _ =>
        U.upward (tail (b+1)) fun _ l => (stage_l U n).upward (stage_l U n).univ_mem (fun _ _ => l)
    | succ i =>
      exact U.upward U.univ_mem fun _ _ => U.upward U.univ_mem fun _ _ =>
        U.upward U.univ_mem fun _ _ => ih i (Nat.lt_of_succ_lt_succ lt)

include tail in
theoremₛ spare_l (i : Nat) :
    (measure_l U).sets (fun t => (t.2 i).2.1 < (t.2 i).2.2) := by
  rw [measure_iff_l]
  exact U.upward (tail (i+1)) fun n l => spare_stage_l tail n i l

end YesMetaZFC.SetTheory.Multiverse.SparseTrace.Columns
