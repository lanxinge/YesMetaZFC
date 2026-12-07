import YesMetaZFC.Model.SetTheory.Multiverse.Hamkins

/-! # 复复宇宙

在 Gitman–Hamkins 八条公理上增加整族观察。观察者内部使用同一组公理，
外层通过实际隶属同构识别观察者所见的全部世界。
-/

namespace YesMetaZFC.SetTheory.Multiverse
universe u

/-- F 是观察背景中读到的 N 内部可定义类；集合族也可用元素关系带参数定义。 -/
noncomputable def Mm_observes_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop) (N : B.world_m)
    (z : N.zfc_d B.omega) : Prop :=
  ∃ (w : N.native_l.Domain) (hw : N.native_l.IsOmega w) (F : B.model.Domain),
    let V := B.inside_l N z w hw
    let D := fun a : N.native_l.Domain => B.model.mem a.val F
    N.defines_d B.omega F ∧ Mv_axioms_d V D ∧
      (∀ K : V.world_m, D K.code → K.countable_d w ∧ K.ill_founded_d w) ∧
      ∀ M : B.world_m, B.member_d C M ↔ ∃ K : V.world_m, D K.code ∧ N.reads_d V.pair_l K M

/-- 家族中的每个复宇宙，都从某个成员复宇宙的一个世界中被完整观察。 -/
structure Mm_axioms_d (B : Mv_bg_m.{u}) (F : (B.model.Domain → Prop) → Prop) : Prop where
  inhabited : ∃ C, F C
  multiverses : ∀ C, F C → Mv_axioms_d B C
  observes : ∀ C, F C → ∃ D, F D ∧ ∃ (N : B.world_m) (z : N.zfc_d B.omega),
    D N.code ∧ Mm_observes_d B C N z

end YesMetaZFC.SetTheory.Multiverse
