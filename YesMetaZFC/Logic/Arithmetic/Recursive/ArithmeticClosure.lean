import YesMetaZFC.Logic.Arithmetic.Recursive.Jump
import YesMetaZFC.Tactic.ObtainDep

/-! # 图灵理想中的算术闭包

向下封闭把到通用跳跃的多一归约变成族内实数。有限并让布尔运算同时读取两个
集参数；单次存在数投影则只需在一个 oracle 上取可枚举集。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def EnumClosed_d (F : (Nat → Bool) → Prop) : Prop :=
  ∀ X, F X → ∀ P : Nat → Prop, Ce_d X P → Family_d F P

noncomputable def JumpClosed_d (F : (Nat → Bool) → Prop) : Prop :=
  ∀ X, F X → Family_d F (Jump.jump_d X)

variable {F : (Nat → Bool) → Prop} {P Q R : Nat → Prop}

theorem EnumClosed_d.ideal_m (closed : EnumClosed_d F) (nf : ∃ X, F X)
    (join : ∀ X Y, F X → F Y → F (join_l X Y)) : Ideal_d F := by
  refine ⟨nf, join, fun X Y hx h => (family_real_m Y).mp ?_⟩
  exact closed X hx _ ((h.fiber_m 1).congr_m (fun i => by cases e : Y i <;> simp [bit_l, e]))

theorem enum_jump_iff_m (down : Down_d F) : EnumClosed_d F ↔ JumpClosed_d F := by
  refine ⟨fun h X hx => h X hx _ (Jump.ce_m X), ?_⟩
  intro closed X hx P hp
  obtain_dep ⟨J, hj, eJ⟩ := closed X hx
  obtain ⟨e, he⟩ := Jump.complete_m hp
  refine ⟨fun i => J (pair_l e i), down J _ hj ?_, fun i => (he i).trans (eJ _)⟩
  exact (Prim.bit.comp (.pure (.pair (primitive_l.const_m e) primitive_l.id_m))).rec_m

namespace Family_d

theorem congr_m (h : Family_d F P) (e : ∀ i, P i ↔ Q i) : Family_d F Q := by
  obtain_dep ⟨X, hx, hX⟩ := h
  exact ⟨X, hx, fun i => (e i).symm.trans (hX i)⟩

private theorem test_m {X Y : Nat → Bool} (e : ∀ i, P i ↔ X i = true) (read : Prim Y (bit_l X)) :
    Test_d Y P := ⟨_, read, fun i => (e i).trans (by simp [bit_l])⟩

theorem not_m (hI : Ideal_d F) (h : Family_d F P) : Family_d F (fun n => ¬P n) := by
  obtain_dep ⟨X, hx, ex⟩ := h
  exact ((test_m ex Prim.bit).not_m).real_m hI hx

theorem pre_m (hI : Ideal_d F) (h : Family_d F P) {f : Nat → Nat} (hf : primitive_l f) :
    Family_d F (fun n => P (f n)) := by
  obtain_dep ⟨X, hx, ex⟩ := h
  exact ((test_m ex Prim.bit).pre_m (.pure hf)).real_m hI hx

theorem binary_m (hI : Ideal_d F) (h : Family_d F P) (k : Family_d F Q)
    (op : ∀ {X}, Test_d X P → Test_d X Q → Test_d X R) : Family_d F R := by
  obtain_dep ⟨X, hx, ex⟩ := h
  obtain_dep ⟨Y, hy, ey⟩ := k
  exact (op (test_m ex (Prim.join_left_m X Y)) (test_m ey (Prim.join_right_m X Y))).real_m hI (hI.join_m X Y hx hy)

theorem ex_m (closed : EnumClosed_d F) (h : Family_d F P) : Family_d F (fun n => ∃ k, P (pair_l n k)) := by
  obtain_dep ⟨X, hx, ex⟩ := h
  exact closed X hx _ (test_m ex Prim.bit).ce_m.ex_m

end Family_d
end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
