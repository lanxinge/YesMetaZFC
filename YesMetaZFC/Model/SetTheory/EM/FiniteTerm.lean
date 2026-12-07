import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolem

/-! # 弱 Skolem 图上的真正有限嵌套项

项是宿主的归纳语法，求值始终是关系。有限个子项值由有限次插入编码成模型内
参数函数，再读取已经构造的弱 Skolem 图；不选择模型元素作宿主求值函数。
这里只编码外部给定的有限列，不把模型内部的全部有限列当作外部标准列。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v w z
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 有限次存在量词交换在 Prop 中证明，不提取任何宿主选择函数。 -/
theorem wt_collect_l {α : Type v} {n : Nat} {P : Fin n → α → Prop}
    (h : ∀ i, ∃ x, P i x) : ∃ f : Fin n → α, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨x, hx⟩ := h 0
    obtain_dep ⟨f, hf⟩ := ih (fun i => h i.succ)
    exact ⟨Fin.cases x f, Fin.cases hx hf⟩

theorem wt_set_l (hKP : M.Models KP) {n : Nat} (v : Fin n → M.Domain) :
    ∃ A, ∀ x, M.mem x A ↔ ∃ i, v i = x := by
  induction n with
  | zero =>
    obtain_dep ⟨A, hA⟩ := KP.exists_empty hKP
    exact ⟨A, fun x => ⟨fun hx => (hA x hx).elim, fun ⟨i, _⟩ => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain_dep ⟨A, hA⟩ := ih (fun i => v i.succ)
    obtain_dep ⟨B, hB⟩ := KP.exists_insert hKP A (v 0)
    refine ⟨B, fun x => (hB x).trans ⟨?_, ?_⟩⟩
    · rintro (hx | rfl)
      · obtain_dep ⟨i, hi⟩ := (hA x).mp hx
        exact ⟨i.succ, hi⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Fin.cases (Or.inr rfl) (fun j => Or.inl ((hA _).mpr ⟨j, rfl⟩)) i

theorem wt_num_members_l (hE : Extensional M) {n : Nat} {N : M.Domain}
    (hN : Num_d n N) (x : M.Domain) : M.mem x N ↔ ∃ i : Fin n, Num_d i.val x := by
  induction n generalizing N with
  | zero => exact ⟨fun hx => (hN x hx).elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨K, hK, hN⟩ := hN
    constructor
    · intro hx
      rcases (hN x).mp hx with hx | hx
      · obtain_dep ⟨i, hi⟩ := (ih hK).mp hx
        exact ⟨i.castSucc, hi⟩
      · have e := hE.eq_of_same_members x K hx
        exact ⟨Fin.last n, e.symm ▸ hK⟩
    · rintro ⟨i, hi⟩
      exact num_lt_l hE hi (show Num_d (n+1) N from ⟨K, hK, hN⟩) i.isLt

/-- 外部有限值列的实际图；边式同时给出内部标准下标的完整覆盖。 -/
structure Wt_seq_d {n : Nat} (v : Fin n → M.Domain) (s : M.Domain) : Prop where
  pairs : ∀ p, M.mem p s → ∃ i x, I.Codes p i x
  entries : ∀ i x, M.PairMember I i x s ↔ ∃ j, Num_d j.val i ∧ v j = x

theorem wt_seq_exists_l (hKP : M.Models KP) {n : Nat} (v : Fin n → M.Domain) :
    ∃ s, Wt_seq_d I v s := by
  obtain_dep ⟨k, hk⟩ := wt_collect_l (fun i : Fin n => num_exists_l hKP i.val)
  obtain_dep ⟨p, hp⟩ := wt_collect_l (fun i : Fin n => I.total (k i) (v i))
  obtain_dep ⟨s, hs⟩ := wt_set_l hKP p
  refine ⟨s, ?_, fun i x => ?_⟩
  · intro z hz
    obtain ⟨j, rfl⟩ := (hs z).mp hz
    exact ⟨k j, v j, hp j⟩
  · constructor
    · rintro ⟨z, hz, hzs⟩
      obtain ⟨j, rfl⟩ := (hs z).mp hzs
      obtain ⟨e, rfl⟩ := I.injective (hp j) hz
      exact ⟨j, e ▸ hk j, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have e := num_unique_l hKP.1 (hk j) hj
      exact ⟨p j, e ▸ hp j, (hs _).mpr ⟨j, rfl⟩⟩

theorem Wt_seq_d.function_l (hKP : M.Models KP) {n : Nat} {v : Fin n → M.Domain} {s N X}
    (h : Wt_seq_d I v s) (hN : Num_d n N) (hv : ∀ i, M.mem (v i) X) :
    M.IsSetFunctionFromTo I s N X := by
  refine ⟨⟨h.pairs, ?_⟩, ?_, ?_⟩
  · intro k x y hx hy
    obtain ⟨i, hi, rfl⟩ := (h.entries k x).mp hx
    obtain ⟨j, hj, rfl⟩ := (h.entries k y).mp hy
    have e : i = j := Fin.ext (num_injective_l hKP hi hj)
    exact congrArg v e
  · intro k
    constructor
    · intro hk
      obtain_dep ⟨i, hi⟩ := (wt_num_members_l hKP.1 hN k).mp hk
      exact ⟨v i, (h.entries k _).mpr ⟨i, hi, rfl⟩⟩
    · rintro ⟨x, hx⟩
      obtain_dep ⟨i, hi, _⟩ := (h.entries k x).mp hx
      exact num_lt_l hKP.1 hi hN i.isLt
  · intro k hk
    obtain_dep ⟨i, hi⟩ := (wt_num_members_l hKP.1 hN k).mp hk
    exact ⟨v i, hv i, (h.entries k _).mpr ⟨i, hi, rfl⟩⟩

/-- 标准数码长度的实际函数图可逐位读成外部元组。 -/
theorem wt_seq_decode_l (hKP : M.Models KP) {n : Nat} {N X s : M.Domain}
    (hN : Num_d n N) (fn : M.IsSetFunctionFromTo I s N X) :
    ∃ a : Fin n → M.Domain, Wt_seq_d I a s ∧ ∀ i, M.mem (a i) X := by
  obtain_dep ⟨q,hq⟩ := wt_collect_l (fun i : Fin n => num_exists_l hKP i.val)
  obtain_dep ⟨a,ha⟩ := wt_collect_l (fun i : Fin n => fn.2.2 (q i) (num_lt_l hKP.1 (hq i) hN i.isLt))
  refine ⟨a,⟨fn.1.1,fun j x => ⟨?_,?_⟩⟩,fun i => (ha i).1⟩
  · intro jx
    obtain_dep ⟨i,hi⟩ := (wt_num_members_l hKP.1 hN j).mp (fn.input_mem_of_pairMember jx)
    have eq := num_unique_l hKP.1 (hq i) hi
    exact ⟨i,hi,fn.1.2 j (a i) x (eq ▸ (ha i).2) jx⟩
  · rintro ⟨i,hi,rfl⟩
    exact num_unique_l hKP.1 (hq i) hi ▸ (ha i).2

theorem Wt_seq_d.unique_l (hE : Extensional M) {n : Nat} {v : Fin n → M.Domain} {s t}
    (h : Wt_seq_d I v s) (g : Wt_seq_d I v t) : s = t := by
  apply hE.eq_of_same_members s t
  intro p
  constructor
  · intro hp
    obtain_dep ⟨i, x, hi⟩ := h.pairs p hp
    obtain_dep ⟨q, hq, hqt⟩ := (g.entries i x).mpr ((h.entries i x).mp ⟨p, hi, hp⟩)
    exact I.unique hq hi ▸ hqt
  · intro hp
    obtain_dep ⟨i, x, hi⟩ := g.pairs p hp
    obtain_dep ⟨q, hq, hqs⟩ := (h.entries i x).mpr ((g.entries i x).mp ⟨p, hi, hp⟩)
    exact I.unique hq hi ▸ hqs

/-- 任意有限元数的真正嵌套项；生成元及运算标签与语法本身分离。 -/
inductive Wt_term_m (G : Type v) (L : Type w) : Type (max v w) where
  | gen : G → Wt_term_m G L
  | app : L → (n : Nat) → (Fin n → Wt_term_m G L) → Wt_term_m G L

namespace Wt_term_m

noncomputable def subst {G : Type v} {H : Type z} {L : Type w} (σ : G → Wt_term_m H L) :
    Wt_term_m G L → Wt_term_m H L
  | .gen a => σ a
  | .app l n t => .app l n (fun i => (t i).subst σ)

/-- 有限支撑容许重复，故不需要生成元上的可判定相等。 -/
noncomputable def support {G : Type v} {L : Type w} : Wt_term_m G L → List G
  | .gen a => [a]
  | .app _ _ t => (List.ofFn fun i => (t i).support).flatten

end Wt_term_m

/-- 逐层收集子项值、编码参数列并读取真实图的关系式求值。 -/
noncomputable def Wt_eval_d {G : Type v} {T : M.Domain} (K : M.Domain) (v : G → M.Domain) :
    Wt_term_m G {l // M.mem l T} → M.Domain → Prop
  | .gen a, x => x = v a
  | .app l n t, x => ∃ w : Fin n → M.Domain, ∃ s p,
      (∀ i, Wt_eval_d K v (t i) (w i)) ∧ Wt_seq_d I w s ∧
        I.Codes p l.val s ∧ M.PairMember I p x K

/-- 每个有限嵌套项都有值；只需 KP 编码有限列及已有的真实弱 Skolem 图。 -/
theorem wt_eval_total_l (hKP : M.Models KP) {ω c X u C S T D K : M.Domain}
    (hω : M.IsOmega ω) (h : Wsk_d I ω c X u C S T D K) {G : Type v}
    (v : G → M.Domain) (hv : ∀ a, M.mem (v a) X)
    (t : Wt_term_m G {l // M.mem l T}) : ∃ x, M.mem x X ∧ Wt_eval_d I K v t x := by
  induction t with
  | gen a => exact ⟨v a, hv a, rfl⟩
  | app l n t ih =>
    obtain_dep ⟨w, hw⟩ := wt_collect_l ih
    obtain_dep ⟨s, hs⟩ := wt_seq_exists_l I hKP w
    obtain_dep ⟨N, hN⟩ := num_exists_l hKP n
    have hsS := (h.params s).mpr ⟨N, num_mem_l hKP.1 hω hN, hs.function_l I hKP hN (fun i => (hw i).1)⟩
    obtain_dep ⟨p, hp⟩ := I.total l.val s
    have hpD := (h.domain p).mpr ⟨l.val, l.property, s, hsS, hp⟩
    obtain_dep ⟨x, hx, hpx⟩ := h.graph.2.2 p hpD
    exact_pack ⟨x, hx, w, s, p, fun i => (hw i).2, hs, hp, hpx⟩

theorem wt_eval_unique_l (hE : Extensional M) {T K : M.Domain}
    (hK : M.IsSetFunction I K) {G : Type v} (v : G → M.Domain)
    (t : Wt_term_m G {l // M.mem l T}) {x y : M.Domain}
    (hx : Wt_eval_d I K v t x) (hy : Wt_eval_d I K v t y) : x = y := by
  induction t generalizing x y with
  | gen a => exact hx.trans hy.symm
  | app l n t ih =>
    obtain_dep ⟨a, s, p, ha, hs, hp, hx⟩ := hx
    obtain_dep ⟨b, r, q, hb, hr, hq, hy⟩ := hy
    have e : a = b := funext fun i => ih i (ha i) (hb i)
    subst b
    have e := hs.unique_l I hE hr
    subst r
    have e := I.unique hp hq
    subst q
    exact hK.2 p x y hx hy

theorem wt_eval_bound_l {T X D K : M.Domain} (hK : M.IsSetFunctionFromTo I K D X)
    {G : Type v} (v : G → M.Domain) (hv : ∀ a, M.mem (v a) X)
    {t : Wt_term_m G {l // M.mem l T}} {x : M.Domain} (hx : Wt_eval_d I K v t x) : M.mem x X := by
  cases t with
  | gen a => exact hx ▸ hv a
  | app l n t =>
    obtain_dep ⟨_, _, _, _, _, _, hp⟩ := hx
    exact hK.output_mem_of_pairMember hp

/-- 求值只读取项中实际出现的有限个生成元。 -/
theorem wt_eval_support_l {T K : M.Domain} {G : Type v} (v w : G → M.Domain)
    (t : Wt_term_m G {l // M.mem l T})
    (h : ∀ a, a ∈ t.support → v a = w a) (x : M.Domain) :
    Wt_eval_d I K v t x ↔ Wt_eval_d I K w t x := by
  induction t generalizing x with
  | gen a =>
    change (x = v a) ↔ (x = w a)
    rw [h a (by simp [Wt_term_m.support])]
  | app l n t ih =>
    have same i a (ha : a ∈ (t i).support) : v a = w a := by
      apply h a
      simp only [Wt_term_m.support, List.mem_flatten, List.mem_ofFn]
      exact ⟨(t i).support, ⟨i, rfl⟩, ha⟩
    simp only [Wt_eval_d]
    apply exists_congr
    intro a
    apply exists_congr
    intro s
    apply exists_congr
    intro p
    exact and_congr ⟨fun hv i => (ih i (same i) (a i)).mp (hv i),
      fun hw i => (ih i (same i) (a i)).mpr (hw i)⟩ Iff.rfl

/-- 代换的求值定律；代入项的值由同一关系给出，不引入选择函数。 -/
theorem wt_eval_subst_l (hE : Extensional M) {T K : M.Domain} (hK : M.IsSetFunction I K)
    {G : Type v} {H : Type w} (v : G → M.Domain) (w : H → M.Domain)
    (σ : G → Wt_term_m H {l // M.mem l T}) (t : Wt_term_m G {l // M.mem l T})
    (hσ : ∀ a, a ∈ t.support → Wt_eval_d I K w (σ a) (v a)) (x : M.Domain) :
    Wt_eval_d I K w (t.subst σ) x ↔ Wt_eval_d I K v t x := by
  induction t generalizing x with
  | gen a =>
    have ha := hσ a (by simp [Wt_term_m.support])
    exact ⟨fun hx => wt_eval_unique_l I hE hK w (σ a) hx ha, fun hx => hx ▸ ha⟩
  | app l n t ih =>
    have args i a (ha : a ∈ (t i).support) : Wt_eval_d I K w (σ a) (v a) := by
      apply hσ a
      simp only [Wt_term_m.support, List.mem_flatten, List.mem_ofFn]
      exact ⟨(t i).support, ⟨i, rfl⟩, ha⟩
    simp only [Wt_term_m.subst, Wt_eval_d]
    apply exists_congr
    intro a
    apply exists_congr
    intro s
    apply exists_congr
    intro p
    exact and_congr ⟨fun hv i => (ih i (args i) (a i)).mp (hv i),
      fun hw i => (ih i (args i) (a i)).mpr (hw i)⟩ Iff.rfl

end YesMetaZFC.SetTheory.Internal
