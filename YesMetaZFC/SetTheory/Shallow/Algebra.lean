import YesMetaZFC.SetTheory.Shallow.Operations
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部二元运算

乘法与加法使用相同的函数图语义。输入域必须是给定底集的笛卡尔平方。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

set_predicate Eval₂_d / eval₂_m[𝒞] (F x y z) in M using I :=
  ⟪∃ p, OrderedPairConvention.Interpretation.satisfies_code_iff(p, x, y) ∧
    Formula.satisfies_orderedPairMem_iff(p, z, F)⟫

set_predicate Binary_d / binary_m[𝒞] (F A) in M using I :=
  ⟪∃ D, Formula.satisfies_isCartesianProduct_iff(D, A, A) ∧
    Formula.satisfies_isFunctionFromTo_iff(F, D, A)⟫

set_predicate Assoc_d / assoc_m[𝒞] (F A) in M using I :=
  ⟪∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∃ a b c,
    Eval₂_d(F, x, y, a) ∧ Eval₂_d(F, y, z, b) ∧ Eval₂_d(F, a, z, c) ∧ Eval₂_d(F, x, b, c)⟫

set_predicate Comm_d / comm_m[𝒞] (F A) in M using I :=
  ⟪∀ x ∈ A, ∀ y ∈ A, ∃ z, Eval₂_d(F, x, y, z) ∧ Eval₂_d(F, y, x, z)⟫

set_predicate Unit_d / unit_m[𝒞] (F A e) in M using I :=
  ⟪∀ x ∈ A, Eval₂_d(F, e, x, x) ∧ Eval₂_d(F, x, e, x)⟫

set_predicate LeftInv_d / left_inv_m[𝒞] (F A e G) in M using I :=
  ⟪∀ x ∈ A, ∀ y, Formula.satisfies_orderedPairMem_iff(x, y, G) → Eval₂_d(F, y, x, e)⟫

end

variable {I : 𝒞.Interpretation M} {F A x y z w : M.Domain}

/-- 只打开函数图提供的值，全过程留在命题内。 -/
theorem Binary_d.total_l (f : Binary_d I F A) (hx : M.mem x A) (hy : M.mem y A) :
    ∃ z, M.mem z A ∧ Eval₂_d I F x y z := by
  obtain ⟨D, hD, h⟩ := f
  obtain ⟨p, hp⟩ := I.total x y
  obtain ⟨z, hz, e⟩ := h.2.2 p ((hD p).mpr ⟨x,hx,y,hy,hp⟩)
  exact ⟨z, hz, p, hp, e⟩

theorem Binary_d.out_l (f : Binary_d I F A) (e : Eval₂_d I F x y z) : M.mem z A := by
  obtain ⟨_, _, h⟩ := f
  obtain ⟨_, _, xy⟩ := e
  exact h.output_mem_of_pairMember xy

theorem Binary_d.unique_l (f : Binary_d I F A) (a : Eval₂_d I F x y z)
    (b : Eval₂_d I F x y w) : z = w := by
  obtain ⟨_, _, h⟩ := f
  obtain ⟨p, hp, e⟩ := a
  obtain ⟨q, hq, g⟩ := b
  obtain rfl := I.unique hp hq
  exact h.1.2 p z w e g

end YesMetaZFC.SetTheory.Shallow
