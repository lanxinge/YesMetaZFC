import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Tactic.ObtainDep

/-! # 原模型内的累积层级

统一递归方程为 V_α = ⋃_{β∈α} P(V_β)。算子先从先前值域的并之幂集分离，
所以在所有内部序数序列上实际全定义且唯一，不预设外部良基性或全局选择。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate V_step_d / v_step_m[𝒞] (F V) in M using I :=
  ⟪∀ x, x ∈ V ↔ ∃ β W, Formula.satisfies_orderedPairMem_iff(β, W, F) ∧ x ⊆ W⟫

noncomputable def v_op_l (𝒞 : OrderedPairConvention) : BinarySchema 0 := { code := closedₛ v_step_m 𝒞 (.bound 1) .newest }

theorem v_op_denote_l (ρ : Env M 0) : (v_op_l 𝒞).denote ρ = V_step_d I := by
  funext F V
  exact propext (by
    simp only [schema_read, v_op_l]
    exact v_step_sat_l I ((ρ.push F).push V) _ _)

set_predicate V_d / v_m[𝒞] (α V) in M using I, (v_op_l 𝒞), (fun _ : Fin 0 → M.Domain => V_step_d I), (v_op_denote_l I) :=
  ⟪Formula.satisfies_recursion_read_l(rowₛ[], α, V)⟫

theorem v_step_unique_l (hE : Extensional M) {F V W} (hV : V_step_d I F V) (hW : V_step_d I F W) : V = W :=
  hE.eq_of_same_members V W (fun x => (hV x).trans (hW x).symm)

theorem v_ordinal_l {α V} (h : V_d I α V) : M.IsOrdinal α := h.elim fun _ hF => hF.1.1.1

theorem v_empty_l {e V} (he : ∀ x, ¬ M.mem x e) (hV : V_d I e V) : ∀ x, ¬ M.mem x V := by
  obtain_dep ⟨F, hF, hv⟩ := hV
  intro x hx
  obtain_dep ⟨β, W, hβ, _⟩ := (hv x).mp hx
  exact he β ((hF.1.2.2 β).mpr ⟨W, hβ⟩)

/-- 同一历史中的较早层成员仍由原根方程覆盖，故层值直接传递。 -/
theorem v_transitive_l {α V : M.Domain} (hV : V_d I α V) : M.TransitiveSet V := by
  obtain_dep ⟨F, hf, root⟩ := hV
  intro x hx y hy
  obtain_dep ⟨β, W, hβW, xw⟩ := (root x).mp hx
  obtain_dep ⟨G, rest, step⟩ := hf.2 β ((hf.1.2.2 β).mpr ⟨W, hβW⟩) W hβW
  obtain_dep ⟨γ, U, hγU, yu⟩ := (step y).mp (xw y hy)
  exact (root y).mpr ⟨γ, U, ((rest.2 γ U).mp hγU).2, yu⟩

namespace ZF

/-- 对任意实际集合函数图，先前值域幂集之并都是模型内集合。 -/
theorem v_step_exists_l (hZF : M.Models ZF) {F δ} (hF : M.IsSetFunction I F) (hδ : M.IsDomainOf I δ F) :
    ∃ V, V_step_d I F V := by
  obtain_dep ⟨A, hA⟩ := exists_range_of_setFunction hZF I hF hδ
  obtain_dep ⟨U, hU⟩ := KP.exists_union (modelsKP hZF) A
  obtain_dep ⟨P, hP⟩ := exists_powerSet hZF U
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
      (Formula.subset (.bound 2) .newest))) }
  have hφ x : φ.denote ρ x ↔ ∃ β W, M.PairMember I β W F ∧ M.MemberSubset x W := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨V, hV⟩ := separation_exists_d hZF φ ρ P
  refine ⟨V, fun x => (hV x).trans ?_⟩
  change (M.mem x P ∧ φ.denote ρ x) ↔ _
  rw [hφ x]
  refine ⟨And.right, fun ⟨β, W, hβ, hx⟩ => ⟨?_, β, W, hβ, hx⟩⟩
  exact (hP x).mpr (fun y hy => (hU y).mpr ⟨W, (hA W).mpr ⟨β, hβ⟩, hx y hy⟩)

theorem v_step_class_l (hZF : M.Models ZF) : M.IsClassFunctionOnTransfiniteSequences I (V_step_d I) := by
  rintro F ⟨δ, hF⟩
  obtain_dep ⟨V, hV⟩ := v_step_exists_l I hZF hF.2.1 hF.2.2
  exact ⟨V, hV, fun W hW => v_step_unique_l I hZF.1 hW hV⟩

/-- 任意内部序数处的层级实际存在，递归算子已由前一定理完整实现。 -/
theorem v_exists_l (hZF : M.Models ZF) {α} (hα : M.IsOrdinal α) : ∃ V, V_d I α V := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => α⟩
  have hOp := v_op_denote_l I ρ
  have hClass : M.IsClassFunctionOnTransfiniteSequences I ((v_op_l 𝒞).denote ρ) := by
    rw [hOp]
    exact v_step_class_l I hZF
  obtain_dep ⟨V, hV⟩ := recursionValue_exists hZF I ρ (v_op_l 𝒞) hClass hα
  exact ⟨V, by simpa only [V_d, hOp] using hV⟩

theorem v_unique_l (hZF : M.Models ZF) {α V W} (hV : V_d I α V) (hW : V_d I α W) : V = W := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => α⟩
  have hOp := v_op_denote_l I ρ
  have hClass : M.IsClassFunctionOnTransfiniteSequences I ((v_op_l 𝒞).denote ρ) := by
    rw [hOp]
    exact v_step_class_l I hZF
  exact recursionValue_unique hZF I ρ (v_op_l 𝒞) hClass
    (by simpa only [V_d, hOp] using hV) (by simpa only [V_d, hOp] using hW)

/-- 层级成员由较早层的子集刻画；所有较早层都由实际递归值关系给出。 -/
theorem v_unfold_l (hZF : M.Models ZF) {α V} (hV : V_d I α V) (x) :
    M.mem x V ↔ ∃ β W, M.mem β α ∧ V_d I β W ∧ M.MemberSubset x W := by
  obtain_dep ⟨F, hF, hv⟩ := hV
  refine (hv x).trans ⟨?_, ?_⟩
  · rintro ⟨β, W, hβ, hx⟩
    have hβα := (hF.1.2.2 β).mpr ⟨W, hβ⟩
    exact ⟨β, W, hβα, hF.recursionValue_of_pairMember hβα hβ, hx⟩
  · rintro ⟨β, W, hβα, hW, hx⟩
    obtain_dep ⟨U, hU⟩ := (hF.1.2.2 β).mp hβα
    have he := v_unique_l I hZF (hF.recursionValue_of_pairMember hβα hU) hW
    subst U
    exact ⟨β, W, hU, hx⟩

theorem v_mono_l (hZF : M.Models ZF) {α β V W} (hV : V_d I α V) (hW : V_d I β W)
    (hαβ : M.MemberSubset α β) : M.MemberSubset V W := by
  intro x hx
  obtain_dep ⟨γ, U, hγ, hU, hxU⟩ := (v_unfold_l I hZF hV x).mp hx
  exact (v_unfold_l I hZF hW x).mpr ⟨γ, U, hαβ γ hγ, hU, hxU⟩

theorem v_mem_l (hZF : M.Models ZF) {α β V W} (hV : V_d I α V) (hW : V_d I β W)
    (hαβ : M.mem α β) : M.mem V W :=
  (v_unfold_l I hZF hW V).mpr ⟨α, V, hαβ, hV, fun _ hx => hx⟩

/-- 后继层恰是前一层的内部幂集。 -/
theorem v_successor_l (hZF : M.Models ZF) {α β V W} (hV : V_d I α V) (hW : V_d I β W)
    (hβ : M.SuccessorOf β α) : M.IsPowerSetOf W V := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨γ, U, hγ, hU, hxU⟩ := (v_unfold_l I hZF hW x).mp hx
    have hγα : M.MemberSubset γ α := by
      rcases (hβ γ).mp hγ with hγ | hγ
      · exact (v_ordinal_l I hV).transitive.memberSubset hγ
      · exact fun y hy => (hγ y).mp hy
    exact fun y hy => v_mono_l I hZF hU hV hγα y (hxU y hy)
  · intro hx
    exact (v_unfold_l I hZF hW x).mpr ⟨α, V, hβ.predecessor_mem, hV, hx⟩

/-- 没有最后索引时，当前层正是所有较早层的并；也包含零长度情形。 -/
theorem v_limit_mem_l (hZF : M.Models ZF) {α V} (hV : V_d I α V)
    (hlim : ∀ β, M.mem β α → ∃ γ, M.mem γ α ∧ M.mem β γ) (x) :
    M.mem x V ↔ ∃ β W, M.mem β α ∧ V_d I β W ∧ M.mem x W := by
  constructor
  · intro hx
    obtain_dep ⟨β, W, hβ, hW, hxW⟩ := (v_unfold_l I hZF hV x).mp hx
    obtain_dep ⟨γ, hγ, hβγ⟩ := hlim β hβ
    obtain_dep ⟨U, hU⟩ := v_exists_l I hZF ((v_ordinal_l I hV).mem hγ)
    exact ⟨γ, U, hγ, hU, (v_unfold_l I hZF hU x).mpr ⟨β, W, hβγ, hW, hxW⟩⟩
  · rintro ⟨β, W, hβ, hW, hx⟩
    exact v_mono_l I hZF hW hV ((v_ordinal_l I hV).transitive.memberSubset hβ) x hx

/-- 极限层中的有限参数列有同一个严格较低的层界；不要求不可数共尾度。 -/
theorem v_list_bound_l (hZF : M.Models ZF) {δ Z} (rank : V_d I δ Z)
    (limit : M.IsLimitOrdinal δ) (xs : List M.Domain)
    (inside : ∀ x, x ∈ xs → M.mem x Z) :
    ∃ κ V, M.mem κ δ ∧ V_d I κ V ∧ ∀ x, x ∈ xs → M.mem x V := by
  induction xs with
  | nil =>
    obtain ⟨κ,hκ⟩ := limit.2.1
    obtain_dep ⟨V,hV⟩ := v_exists_l I hZF (limit.1.mem hκ)
    exact ⟨κ,V,hκ,hV,by simp⟩
  | cons x xs ih =>
    obtain_dep ⟨κ,V,hκ,hV,bound⟩ := ih (fun a ha => inside a (by simp [ha]))
    obtain_dep ⟨β,W,hβ,hW,hx⟩ := (v_limit_mem_l I hZF rank limit.2.2 x).mp (inside x (by simp))
    have join {α U} (hα : M.mem α δ) (hU : V_d I α U)
        (left : M.MemberSubset W U) (right : M.MemberSubset V U) :
        ∃ κ V, M.mem κ δ ∧ V_d I κ V ∧ ∀ a, a ∈ x :: xs → M.mem a V :=
      ⟨α,U,hα,hU,fun a ha => (List.mem_cons.mp ha).elim
        (fun eq => eq ▸ left x hx) (fun ha => right a (bound a ha))⟩
    rcases limit.1.wellOrder.linear.compare β hβ κ hκ with eq | lt | gt
    · exact join hκ hV (v_mono_l I hZF hW hV (fun a ha => (eq a).mp ha)) (fun _ h => h)
    · exact join hκ hV (v_mono_l I hZF hW hV ((limit.1.mem hκ).transitive β lt)) (fun _ h => h)
    · exact join hβ hW (fun _ h => h) (v_mono_l I hZF hV hW ((limit.1.mem hβ).transitive κ gt))

end ZF
end YesMetaZFC.SetTheory
