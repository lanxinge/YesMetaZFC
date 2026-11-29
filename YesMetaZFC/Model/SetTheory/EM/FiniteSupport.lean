import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.SetTheory.Ord.Normal
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Perm

/-! # 有限项的共同递增支撑与实际重索引

生成元分为基集常元与序数指标。有限插入排序只在 Prop 内使用序数三歧性，
不要求可判定成员关系；重索引直接构造规范项，再用可计算的向前展开验证它。
从未选择一个全局的逆位置函数，基集常元在展开前后逐字保持。
-/
namespace YesMetaZFC.SetTheory.Internal
universe u v w

namespace Wt_term_m

/-- 仅收集序数指标；基集常元保留在项中，不参与排序。 -/
def ord_support {A O : Type u} {L : Type v} : Wt_term_m (A ⊕ O) L → List O
  | .gen (.inl _) => []
  | .gen (.inr a) => [a]
  | .app _ _ t => (List.ofFn fun i => (t i).ord_support).flatten

/-- 基集常元按出现顺序收集，允许重复，不要求基集上的可判定相等。 -/
def base_support {A O : Type u} {L : Type v} : Wt_term_m (A ⊕ O) L → List A
  | .gen (.inl a) => [a]
  | .gen (.inr _) => []
  | .app _ _ t => (List.ofFn fun i => (t i).base_support).flatten

/-- 对项的生成元重新编号后，任何序数支撑都来自某个编号的实际像。 -/
theorem ord_support_rename_l {G : Type w} {A O : Type u} {L : Type v} (f : G → A ⊕ O)
    (t : Wt_term_m G L) (P : O → Prop)
    (h : ∀ i x, f i = .inr x → P x) :
    ∀ x, x ∈ (t.subst (fun i => .gen (f i))).ord_support → P x := by
  induction t with
  | gen i =>
    intro x hx
    cases eq : f i with
    | inl a => simp [Wt_term_m.subst,eq,ord_support] at hx
    | inr a =>
      have e : x = a := by simpa only [Wt_term_m.subst,eq,ord_support,List.mem_singleton] using hx
      exact e.symm ▸ h i a eq
  | app l n t ih =>
    intro x hx
    simp only [Wt_term_m.subst,ord_support,List.mem_flatten,List.mem_ofFn] at hx
    obtain ⟨_,⟨i,rfl⟩,hx⟩ := hx
    exact ih i x hx

end Wt_term_m

/-- 有限位置到原指标的展开是普通可计算代换，不选择指标的逆像。 -/
def wt_expand_l {A O : Type u} {L : Type v} (b : List O)
    (t : Wt_term_m (A ⊕ Fin b.length) L) : Wt_term_m (A ⊕ O) L :=
  t.subst (fun x => .gen (Sum.map id b.get x))

/-- 前段槽解释为递增序数，后段槽解释为基集常元。 -/
def wt_parameter_gen_l {A O : Type u} (b : List O) (r : List A) :
    Fin (b.length + r.length) → A ⊕ O :=
  Fin.addCases (fun i => .inr (b.get i)) (fun i => .inl (r.get i))

def wt_parameters_expand_l {A O : Type u} {L : Type v} (b : List O) (r : List A)
    (t : Wt_term_m (Fin (b.length + r.length)) L) : Wt_term_m (A ⊕ O) L :=
  t.subst (fun i => .gen (wt_parameter_gen_l b r i))

private theorem fs_collect_l {X : Type u} {n : Nat} {P : Fin n → X → Prop}
    (h : ∀ i, ∃ x, P i x) : ∃ f : Fin n → X, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun i => h i.succ)
    exact ⟨Fin.cases x f, Fin.cases hx hf⟩

/-- 有序插入同时删除相等项；三歧性的消去始终留在存在命题内。 -/
private theorem fs_insert_l {O : Type u} (r : O → O → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (compare : ∀ a b, a = b ∨ r a b ∨ r b a) (a : O) (b : List O)
    (hb : b.Pairwise r) : ∃ c : List O, c.Pairwise r ∧ ∀ x, x ∈ c ↔ x = a ∨ x ∈ b := by
  induction b with
  | nil => exact ⟨[a], by simp, fun x => by simp⟩
  | cons d b ih =>
    obtain ⟨hd, hb'⟩ := List.pairwise_cons.mp hb
    rcases compare a d with rfl | had | hda
    · exact ⟨a :: b, hb, fun x => by simp only [List.mem_cons, or_self_left]⟩
    · refine ⟨a :: d :: b, List.pairwise_cons.mpr ⟨?_, hb⟩, fun x => List.mem_cons⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact had
      · exact trans a d x had (hd x hx)
    · obtain ⟨c, hc, member⟩ := ih hb'
      refine ⟨d :: c, List.pairwise_cons.mpr ⟨?_, hc⟩, fun x => ?_⟩
      · intro x hx
        rcases (member x).mp hx with rfl | hx
        · exact hda
        · exact hd x hx
      · simp only [List.mem_cons, member]
        exact or_left_comm

private theorem fs_sort_l {O : Type u} (r : O → O → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (compare : ∀ a b, a = b ∨ r a b ∨ r b a) (a : List O) :
    ∃ b : List O, b.Pairwise r ∧ ∀ x, x ∈ b ↔ x ∈ a := by
  induction a with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons x a ih =>
    obtain ⟨b, hb, member⟩ := ih
    obtain ⟨c, hc, insert⟩ := fs_insert_l r trans compare x b hb
    exact ⟨c, hc, fun y => (insert y).trans ((or_congr_right (member y)).trans List.mem_cons.symm)⟩

/-- 支撑包含关系只在此局部构造中使用；公开入口实际产生共同支撑。 -/
private theorem fs_reindex_l {A O : Type u} {L : Type v} (b : List O)
    (t : Wt_term_m (A ⊕ O) L) (cover : ∀ a, a ∈ t.ord_support → a ∈ b) :
    ∃ s : Wt_term_m (A ⊕ Fin b.length) L, wt_expand_l b s = t := by
  induction t with
  | gen a =>
    cases a with
    | inl a => exact ⟨.gen (.inl a), rfl⟩
    | inr a =>
      obtain ⟨i, hi⟩ := List.get_of_mem (cover a (by simp [Wt_term_m.ord_support]))
      exact ⟨.gen (.inr i), congrArg (fun x => Wt_term_m.gen (Sum.inr x)) hi⟩
  | app l n t ih =>
    have covered i a (ha : a ∈ (t i).ord_support) : a ∈ b := by
      apply cover a
      simp only [Wt_term_m.ord_support, List.mem_flatten, List.mem_ofFn]
      exact ⟨(t i).ord_support, ⟨i, rfl⟩, ha⟩
    obtain ⟨s, hs⟩ := fs_collect_l (fun i => ih i (covered i))
    refine ⟨.app l n s, ?_⟩
    exact congrArg (Wt_term_m.app l n) (funext hs)

/-- 将项重编号到指定的序数与基集槽位。 -/
theorem wt_parameters_reindex_l {A O : Type u} {L : Type v} (b : List O) (r : List A)
    (t : Wt_term_m (A ⊕ O) L)
    (cover : ∀ a, a ∈ t.ord_support → a ∈ b)
    (base : ∀ a, a ∈ t.base_support → a ∈ r) :
    ∃ s : Wt_term_m (Fin (b.length + r.length)) L, wt_parameters_expand_l b r s = t := by
  induction t with
  | gen a =>
    cases a with
    | inl a =>
      obtain ⟨i, hi⟩ := List.get_of_mem (base a (by simp [Wt_term_m.base_support]))
      refine ⟨.gen (Fin.natAdd b.length i), ?_⟩
      simp only [wt_parameters_expand_l, Wt_term_m.subst, wt_parameter_gen_l, Fin.addCases_right, hi]
    | inr a =>
      obtain ⟨i, hi⟩ := List.get_of_mem (cover a (by simp [Wt_term_m.ord_support]))
      refine ⟨.gen (Fin.castAdd r.length i), ?_⟩
      simp only [wt_parameters_expand_l, Wt_term_m.subst, wt_parameter_gen_l, Fin.addCases_left, hi]
  | app l n t ih =>
    have covered i a (ha : a ∈ (t i).ord_support) : a ∈ b := by
      apply cover a
      simp only [Wt_term_m.ord_support, List.mem_flatten, List.mem_ofFn]
      exact ⟨(t i).ord_support, ⟨i, rfl⟩, ha⟩
    have based i a (ha : a ∈ (t i).base_support) : a ∈ r := by
      apply base a
      simp only [Wt_term_m.base_support, List.mem_flatten, List.mem_ofFn]
      exact ⟨(t i).base_support, ⟨i, rfl⟩, ha⟩
    obtain ⟨s, hs⟩ := fs_collect_l (fun i => ih i (covered i) (based i))
    exact ⟨.app l n s, congrArg (Wt_term_m.app l n) (funext hs)⟩

/-- 在实参数段前插一个输入槽，原项的解释对该槽的值保持不变。 -/
theorem wt_parameters_cons_l {A O : Type u} {L : Type v} (b : List O) (r : List A)
    (t : Wt_term_m (Fin (b.length + r.length)) L) :
    ∃ t' : Wt_term_m (Fin (b.length + (r.length + 1))) L,
      ∀ x, wt_parameters_expand_l b (x :: r) t' = wt_parameters_expand_l b r t := by
  let f : Fin (b.length + r.length) → Fin (b.length + (r.length + 1)) :=
    Fin.addCases (fun i => Fin.castAdd (r.length + 1) i) (fun i => Fin.natAdd b.length i.succ)
  refine ⟨t.subst (fun i => .gen (f i)),fun x => ?_⟩
  induction t with
  | gen i =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [wt_parameters_expand_l,Wt_term_m.subst,f,wt_parameter_gen_l,Fin.addCases_left]
      exact congrArg Wt_term_m.gen (Fin.addCases_left (m := b.length) (n := r.length + 1) j)
    · simp only [wt_parameters_expand_l,Wt_term_m.subst,f,wt_parameter_gen_l,Fin.addCases_right,List.get_cons_succ']
  | app l n t ih => exact congrArg (Wt_term_m.app l n) (funext ih)

variable {M : Structure.{u}}

/-- 共同有限序数支撑可实际升序去重，输出保留每个原指标。 -/
theorem wt_ordinal_sort_l (hE : Extensional M) {α : M.Domain} (hα : M.IsOrdinal α)
    (a : List {x // M.mem x α}) : ∃ b : List {x // M.mem x α},
      b.Pairwise (fun x y => M.mem x.val y.val) ∧ ∀ x, x ∈ b ↔ x ∈ a := by
  let r (x y : {x // M.mem x α}) := M.mem x.val y.val
  have trans (x y z : {x // M.mem x α}) : r x y → r y z → r x z :=
    hα.wellOrder.linear.trans x.val x.property y.val y.property z.val z.property
  have compare (x y : {x // M.mem x α}) : x = y ∨ r x y ∨ r y x := by
    rcases hα.wellOrder.linear.compare x.val x.property y.val y.property with he | hxy | hyx
    · exact Or.inl (Subtype.ext (hE.eq_of_same_members x.val y.val he))
    · exact Or.inr (Or.inl hxy)
    · exact Or.inr (Or.inr hyx)
  exact fs_sort_l r trans compare a

/-- 真实序数载体上的两个项具有实际共同递增支撑及实际有限位置重索引。 -/
theorem wt_common_support_l (hE : Extensional M) {α : M.Domain} (hα : M.IsOrdinal α)
    {A : Type u} {L : Type v} (s t : Wt_term_m (A ⊕ {x // M.mem x α}) L) :
    ∃ b : List {x // M.mem x α}, b.Pairwise (fun x y => M.mem x.val y.val) ∧
      (∀ x, x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support) ∧
      ∃ s₀ t₀ : Wt_term_m (A ⊕ Fin b.length) L,
        wt_expand_l b s₀ = s ∧ wt_expand_l b t₀ = t := by
  obtain ⟨b, hb, cover⟩ := wt_ordinal_sort_l hE hα (s.ord_support ++ t.ord_support)
  have members x : x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support := (cover x).trans List.mem_append
  obtain ⟨s₀, hs⟩ := fs_reindex_l b s (fun x hx => (members x).mpr (Or.inl hx))
  obtain ⟨t₀, ht⟩ := fs_reindex_l b t (fun x hx => (members x).mpr (Or.inr hx))
  exact ⟨b, hb, members, s₀, t₀, hs, ht⟩

/-- 两个项共同重索引为纯有限槽：序数在前，基集参数在后，与内部真值编码一致。 -/
theorem wt_common_parameters_l (hE : Extensional M) {α : M.Domain} (hα : M.IsOrdinal α)
    {A : Type u} {L : Type v} (s t : Wt_term_m (A ⊕ {x // M.mem x α}) L) :
    ∃ (b : List {x // M.mem x α}) (r : List A),
      b.Pairwise (fun x y => M.mem x.val y.val) ∧
      (∀ x, x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support) ∧
      r = s.base_support ++ t.base_support ∧
      ∃ s₀ t₀ : Wt_term_m (Fin (b.length + r.length)) L,
        wt_parameters_expand_l b r s₀ = s ∧ wt_parameters_expand_l b r t₀ = t := by
  obtain ⟨b, hb, cover⟩ := wt_ordinal_sort_l hE hα (s.ord_support ++ t.ord_support)
  have members x : x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support := (cover x).trans List.mem_append
  let r := s.base_support ++ t.base_support
  obtain ⟨s₀, hs⟩ := wt_parameters_reindex_l b r s (fun x hx => (members x).mpr (Or.inl hx))
    (fun a ha => List.mem_append.mpr (Or.inl ha))
  obtain ⟨t₀, ht⟩ := wt_parameters_reindex_l b r t (fun x hx => (members x).mpr (Or.inr hx))
    (fun a ha => List.mem_append.mpr (Or.inr ha))
  exact ⟨b, r, hb, members, rfl, s₀, t₀, hs, ht⟩

/-- 严格递增且成员相同的支撑列相等，故共同排序与插入过程无关。 -/
theorem wt_support_unique_l {α : M.Domain} (hα : M.IsOrdinal α)
    {b c : List {x // M.mem x α}}
    (hb : b.Pairwise (fun x y => M.mem x.val y.val))
    (hc : c.Pairwise (fun x y => M.mem x.val y.val))
    (same : ∀ x, x ∈ b ↔ x ∈ c) : b = c := by
  have nodup {l : List {x // M.mem x α}} (h : l.Pairwise (fun x y => M.mem x.val y.val)) : l.Nodup := by
    change l.Pairwise (fun x y => x ≠ y)
    exact h.imp (fun {x y} hxy (he : x = y) => hα.wellOrder.linear.irrefl y.val y.property (he ▸ hxy))
  have perm := (List.perm_ext_iff_of_nodup (nodup hb) (nodup hc)).mpr same
  exact List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => False.elim
    (hα.wellOrder.linear.irrefl x.val x.property
      (hα.wellOrder.linear.trans x.val x.property y.val y.property x.val x.property hxy hyx))) hb hc perm

open Definitional.Project
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem fs_num_lt_l (hKP : M.Models KP) {ω a b : M.Domain} (hω : M.IsOmega ω)
    {i j : Nat} (ha : Num_d i a) (hb : Num_d j b) (hab : M.mem a b) : i < j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact lt
  · have eq := num_unique_l hKP.1 (eq ▸ ha) hb
    exact (KP.mem_irrefl_d hKP b (eq ▸ hab)).elim
  · have hba := num_lt_l hKP.1 hb ha gt
    have hao := hω.members_areOrdinals hKP a (num_mem_l hKP.1 hω ha)
    exact (KP.mem_irrefl_d hKP a (hao.transitive b hba a hab)).elim

/-- 严格递增的外部有限元组实际产生内部序列，其索引与数码完全对应。 -/
theorem wt_increasing_sequence_l (hKP : M.Models KP) {ω α : M.Domain} (hω : M.IsOmega ω)
    (hα : M.IsOrdinal α) {n : Nat} (b : Fin n → M.Domain) (sub : ∀ i, M.mem (b i) α)
    (inc : ∀ i j, i < j → M.mem (b i) (b j)) :
    ∃ N s, Num_d n N ∧ Wt_seq_d I b s ∧
      M.IsSetFunctionFromTo I s N α ∧ M.IsIncreasingOrdinalSequence I s N := by
  obtain ⟨N, hN⟩ := num_exists_l hKP n
  obtain ⟨s, hs⟩ := wt_seq_exists_l I hKP b
  have fn := hs.function_l I hKP hN sub
  refine ⟨N, s, hN, hs, fn, ⟨⟨hω.members_areOrdinals hKP N (num_mem_l hKP.1 hω hN),
    fn.1, fn.2.1⟩, ?_⟩, ?_⟩
  · intro i _ x hx
    exact hα.mem (fn.output_mem_of_pairMember hx)
  · intro i _ j _ hij x y hx hy
    obtain ⟨p, hp, rfl⟩ := (hs.entries i x).mp hx
    obtain ⟨q, hq, rfl⟩ := (hs.entries j y).mp hy
    exact inc p q (fs_num_lt_l hKP hω hp hq hij)

/-- 已构造的外部有限支撑产生实际内部递增列，供全公式不可分辨性直接读取。 -/
theorem wt_support_sequence_l (hKP : M.Models KP) {ω α : M.Domain} (hω : M.IsOmega ω)
    (hα : M.IsOrdinal α) (b : List {x // M.mem x α})
    (inc : b.Pairwise (fun x y => M.mem x.val y.val)) :
    ∃ N s, Num_d b.length N ∧ Wt_seq_d I (fun i => (b.get i).val) s ∧
      M.IsSetFunctionFromTo I s N α ∧ M.IsIncreasingOrdinalSequence I s N :=
  wt_increasing_sequence_l I hKP hω hα (fun i => (b.get i).val) (fun i => (b.get i).property)
    (fun i j hij => (List.pairwise_iff_getElem.mp inc) i.val j.val i.isLt j.isLt hij)

/-- 实际重索引保持求值，直接消费既有嵌套项代换定律。 -/
theorem wt_expand_eval_l (hE : Extensional M) {T K : M.Domain} (hK : M.IsSetFunction I K)
    {A O : Type u} (b : List O) (ρ : A ⊕ O → M.Domain)
    (t : Wt_term_m (A ⊕ Fin b.length) {l // M.mem l T}) (x : M.Domain) :
    Wt_eval_d I K ρ (wt_expand_l b t) x ↔
      Wt_eval_d I K (fun a => ρ (Sum.map id b.get a)) t x :=
  wt_eval_subst_l I hE hK (fun a => ρ (Sum.map id b.get a)) ρ
    (fun a => .gen (Sum.map id b.get a)) t (fun _ _ => rfl) x

/-- 纯有限槽规范项的值，恰为原项在同一序数列和基集参数列上的值。 -/
theorem wt_parameters_eval_l (hE : Extensional M) {T K : M.Domain} (hK : M.IsSetFunction I K)
    {A O : Type u} (b : List O) (r : List A) (ρ : A ⊕ O → M.Domain)
    (t : Wt_term_m (Fin (b.length + r.length)) {l // M.mem l T}) (x : M.Domain) :
    Wt_eval_d I K ρ (wt_parameters_expand_l b r t) x ↔
      Wt_eval_d I K (fun i => ρ (wt_parameter_gen_l b r i)) t x :=
  wt_eval_subst_l I hE hK (fun i => ρ (wt_parameter_gen_l b r i)) ρ
    (fun i => .gen (wt_parameter_gen_l b r i)) t (fun _ _ => rfl) x

end YesMetaZFC.SetTheory.Internal
