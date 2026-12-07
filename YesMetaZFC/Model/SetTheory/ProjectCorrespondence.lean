import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.SetTheory.Theory
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! # 实际关系对应下的原公式与理论传输

以相关对象对为共同结构，两投影均为保持并反映成员关系的满射。因此直接
复用完整公式的满射传输；不从对应关系选择宿主函数，也不重做公式归纳。
公式语义无需对应唯一；仅搬运宿主外延性时使用向右单值性。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (H : M.Domain → N.Domain → Prop)

/-- 实际相关对象对组成共同结构，成员关系由左投影读取。 -/
noncomputable def pc_span_l (left : ∀ x, ∃ y, H x y) : Structure.{max u v} where
  Domain := {p : M.Domain × N.Domain // H p.1 p.2}
  nonempty := by
    obtain ⟨x⟩ := M.nonempty
    obtain ⟨y, h⟩ := left x
    exact ⟨⟨(x, y), h⟩⟩
  mem x y := M.mem x.val.1 y.val.1

variable (left : ∀ x, ∃ y, H x y) (right : ∀ y, ∃ x, H x y)
  (mem : ∀ {x y a b}, H x a → H y b → (M.mem x y ↔ N.mem a b))
include left right mem

/-- 两边的实际有限参数逐项相关，即保持并反映任意自由闭合原公式。 -/
theorem pc_formula_l {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env M n) (η : Env N n) (related : ∀ i, H (ρ.bound i) (η.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let S := pc_span_l H left
  let l : S.Domain → M.Domain := fun p => p.val.1
  let r : S.Domain → N.Domain := fun p => p.val.2
  have ontoL : Function.Surjective l := by
    intro x
    obtain ⟨y, h⟩ := left x
    exact ⟨⟨(x, y), h⟩, rfl⟩
  have ontoR : Function.Surjective r := by
    intro y
    obtain ⟨x, h⟩ := right y
    exact ⟨⟨(x, y), h⟩, rfl⟩
  obtain ⟨p⟩ := S.nonempty
  let σ : Env S n := ⟨fun i => ⟨(ρ.bound i, η.bound i), related i⟩, fun _ => p⟩
  have hl := formula_image_l l ontoL (fun _ _ => Iff.rfl) φ σ
  have hr := formula_image_l r ontoR (fun a b => mem a.property b.property) φ σ
  exact (Formula.closed_env_l φ closed (ρ := ρ) (η := image_env_l l σ) rfl).trans
    (hl.symm.trans (hr.trans (Formula.closed_env_l φ closed rfl)))

/-- 封闭句子的双向传输不要求选择任何全域对象函数。 -/
theorem pc_sentence_l (φ : Sentence) : M.SatisfiesSentence φ ↔ N.SatisfiesSentence φ := by
  obtain ⟨x⟩ := M.nonempty
  obtain ⟨y⟩ := N.nonempty
  rw [Structure.satisfiesSentence_iff, Structure.satisfiesSentence_iff]
  constructor
  · intro h f
    exact (pc_formula_l H left right mem φ.formula φ.freeClosed
      ⟨Fin.elim0, fun _ => x⟩ ⟨Fin.elim0, f⟩ (fun i => Fin.elim0 i)).mp (h _)
  · intro h f
    exact (pc_formula_l H left right mem φ.formula φ.freeClosed
      ⟨Fin.elim0, f⟩ ⟨Fin.elim0, fun _ => y⟩ (fun i => Fin.elim0 i)).mpr (h _)

/-- 右向单值性足以将源结构的宿主外延性传到目标。 -/
theorem pc_extensional_l (unique : ∀ {x a b}, H x a → H x b → a = b)
    (ext : Extensional M) : Extensional N := by
  refine ⟨fun a b same => ?_⟩
  obtain ⟨x, hx⟩ := right a
  obtain ⟨y, hy⟩ := right b
  have eq : x = y := ext.eq_of_same_members x y (fun z => by
    obtain ⟨w, hz⟩ := left z
    exact (mem hz hx).trans ((same w).trans (mem hz hy).symm))
  exact unique hx (eq ▸ hy)

/-- 任意原理论的真实模型性沿实际关系对应传输，包括外延性。 -/
theorem pc_models_l (unique : ∀ {x a b}, H x a → H x b → a = b)
    {T : Theory} (model : M.Models T) : N.Models T :=
  ⟨pc_extensional_l H left right mem unique model.1,
    fun φ hφ => (pc_sentence_l H left right mem φ).mp (model.2 φ hφ)⟩

end YesMetaZFC.SetTheory
