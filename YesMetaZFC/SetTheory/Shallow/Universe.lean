import YesMetaZFC.SetTheory.Shallow.Theory
import YesMetaZFC.Model.FirstOrder.Morphism

/-! # 固定宿主宇宙参数的定理

将任意小模型同构地提升到源定理允许的层，再把固定闭句的真值带回。
整个过程只有结构同构，不需要模型内部存在更高秩的全域集合。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project FirstOrderSemantics
universe u

private def raised (M : Structure.{0}) : Structure.{u} where
  Domain := ULift.{u} M.Domain
  nonempty := M.nonempty.elim fun x => ⟨ULift.up x⟩
  mem x y := M.mem x.down y.down

theorem lower_l {T : SetTheory.Theory} {s : Sentence} (h : SemanticallyEntails.{u} T s) :
    SemanticallyEntails.{0} T s := by
  intro M m
  let N := raised.{u} M
  have e : Extensional N := by
    constructor
    intro x y eq
    exact congrArg ULift.up (m.1.eq_of_same_members x.down y.down fun z => eq (ULift.up z))
  let j : Logic.FirstOrder.Str_iso (model_l M) (model_l N) := {
    map := fun _ x => ULift.up x
    inverse := fun _ x => x.down
    left_inv := fun _ _ => rfl
    right_inv := fun _ _ => rfl
    function_eq := fun f => nomatch f
    map_injective := fun _ _ _ eq => congrArg ULift.down eq
    relation_iff := by
      intro r t
      cases r
      cases t with
      | cons _ t =>
        cases t with
        | cons _ t => cases t; exact Iff.rfl }
  have n : N.Models T := (models_iff (ℳ := model_l N) e T).mp
    ((j.toStr_emb.models_iff j.surjective _).mp (model_models_l m))
  have sat := (sentence_correct (ℳ := model_l N) e s).mpr (h N n)
  apply (sentence_correct (ℳ := model_l M) m.1 s).mp
  apply (j.toStr_emb.formula_iff j.surjective (fo_sentence s) Logic.FirstOrder.Env.empty).mpr
  rw [Logic.FirstOrder.Env.map_empty]
  exact sat

theorem Basis.derive_any_m (b : Basis) {s : Sentence} (valid : SemanticallyEntails.{u} b.theory_m s) :
    Definitional.Project.Derives b.theory_m s :=
  b.derives_m (lower_l valid)

end YesMetaZFC.SetTheory.Shallow
