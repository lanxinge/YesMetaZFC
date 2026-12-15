import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProofTree
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ProofTreeReplay

/-! # 完整证明树检查器的逐节点规格 -/
namespace YesMetaZFC.Automation.ObjectProofTree
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open ObjectHorn ObjectCodeProjection
set_option autoImplicit false

@[simp] theoremₛ payload_free (shape : Shape) (values : Fin (shape.extra + 2) → Nat) :
    field (payloadValue shape values) 0 = values 0 := by
  simp [payloadValue, List.ofFn_succ]

@[simp] theoremₛ payload_formula (shape values) :
    field (payloadValue shape values) 1 = values 1 := by
  simp [payloadValue, List.ofFn_succ]

theoremₛ payload_children (shape) (h : shape ∈ shapes) (values) :
    ProofTreeCode.childCodes (payloadValue shape values) = shape.children.map values := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [logicalShape, theoryShape, mpShape, forallShape, strengtheningShape,
    substitutionShape, payloadValue, List.ofFn_succ, ProofTreeCode.childCodes]

theoremₛ node_iff (localCheck : Nat → Bool) (code : Nat) :
    nodeChecked localCheck code = true ↔ localCheck code = true ∧
      ∃ shape, shape ∈ shapes ∧ ∃ values : Fin (shape.extra + 2) → Nat,
        code = payloadValue shape values ∧
        ∀ i, i ∈ shape.children → nodeChecked localCheck (values i) = true := by
  constructor
  · intro h
    obtain ⟨hl, r, hr, v, _, he, _, hp⟩ :=
      (ObjectCheckedTrace.check_eq_true_iff _ _ _ descending _).mp h
    obtain ⟨shape, hs, hr⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Expr.eval] at he
    refine ⟨by simpa [rowCheck] using hl, shape, hs, v, he, fun i hi => ?_⟩
    exact hp _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · rintro ⟨hl, shape, hs, v, rfl, hc⟩
    exact node_intro localCheck shape hs v hl hc

theoremₛ root_iff (localCheck) (code conclusion : Nat) :
    checked localCheck code conclusion = true ↔
      ∃ shape, shape ∈ shapes ∧ ∃ values : Fin (shape.extra + 2) → Nat,
        code = payloadValue shape values ∧ conclusion = values 1 ∧ values 0 = 0 ∧
        nodeChecked localCheck code = true := by
  constructor
  · intro h
    obtain ⟨_, r, hr, v, _, he, hg, hp⟩ :=
      (ObjectCheckedTrace.check_eq_true_iff _ _ _ descending _).mp h
    obtain ⟨shape, hs, hr⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Expr.eval] at he
    obtain ⟨rfl, rfl⟩ := he
    have hz : v 0 < 1 := hg _ List.mem_cons_self
    refine ⟨shape, hs, v, rfl, rfl, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz), ?_⟩
    simpa only [nodeChecked, Expr.node_eval, List.map_cons, List.map_nil, Expr.eval, payload_eval]
      using hp _ List.mem_cons_self
  · rintro ⟨shape, hShape, values, hCode, hConclusion, hZero, hNode⟩
    rw [hCode, hConclusion]
    exact root_intro localCheck shape hShape values hZero (hCode ▸ hNode)

/-- 根连接同时检查闭上下文与结论码，不接受仅有形状正确的开证明。 -/
theoremₛ checked_of_node (localCheck code conclusion)
    (hClosed : field code 0 = 0) (hConclusion : field code 1 = conclusion)
    (hNode : nodeChecked localCheck code = true) : checked localCheck code conclusion = true := by
  obtain_dep ⟨_, shape, hShape, values, hCode, _⟩ := (node_iff localCheck code).mp hNode
  have hZero : values 0 = 0 := by simpa only [hCode, payload_free] using hClosed
  have hFormula : conclusion = values 1 := by simpa only [hCode, payload_formula] using hConclusion.symm
  exact (root_iff localCheck code conclusion).mpr ⟨shape, hShape, values, hCode, hFormula, hZero, hNode⟩

end YesMetaZFC.Automation.ObjectProofTree
