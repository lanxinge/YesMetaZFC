import YesMetaZFC.Model.SetTheory.Multiverse.Hamkins

/-! # 复复宇宙

杨睿之《多宇宙观幻觉》定义 2.1。由另一复宇宙中的世界 N 观察整个原家族。
定义 1.1 的五条公理在 N 中重新求值，并逐个识别其世界码的外部读法。
-/

namespace YesMetaZFC.SetTheory.Multiverse
universe u

/-- 杨文定义 1.1(4) 字面量化所有可定义类偏序。Gitman–Hamkins 定义 1(3)
    明列保持 ZFC 的限制。两种读法在内外两层使用同一个范围。 -/
inductive Ym_forcing_m
  | all_definable
  | zfc_preserving

def Ym_forcing_m.allows_d {B : Mv_bg_m.{u}} {M : B.world_m} (s : Ym_forcing_m)
    (P : Mv_poset_m M B.omega) : Prop :=
  match s with
  | .all_definable => True
  | .zfc_preserving => P.preserves_d

/-- 杨文定义 1.1：伪良基公理针对整个隶属关系。 -/
structure Ym_axioms_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop)
    (s : Ym_forcing_m := .all_definable) : Prop extends Mv_core_d B C where
  forcing : ∀ (M : B.world_m), C M.code → ∀ P : Mv_poset_m M B.omega, s.allows_d (B := B) P →
    ∃ (G : B.model.Domain) (N : B.world_m), C N.code ∧ P.generic_d G ∧ P.extension_d G N
  mirage : ∀ (M : B.world_m), C M.code → ∃ (N : B.world_m) (z : N.zfc_d B.omega),
    C N.code ∧ B.observes_d N M z (fun V K => K.ill_founded_d V.omega)

/-- F 是观察背景中读到的 N 内部可定义类；集合族也可用元素关系带参数定义。 -/
def Mm_observes_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop) (N : B.world_m)
    (z : N.zfc_d B.omega) (s : Ym_forcing_m := .all_definable) : Prop :=
  ∃ (w : N.native_l.Domain) (hw : N.native_l.IsOmega w) (F : B.model.Domain),
    let V := B.inside_l N z w hw
    let D := fun a : N.native_l.Domain => B.model.mem a.val F
    N.defines_d B.omega F ∧ Ym_axioms_d V D s ∧
      (∀ K : V.world_m, D K.code → K.countable_d w ∧ K.ill_founded_d w) ∧
      ∀ M : B.world_m, B.member_d C M ↔ ∃ K : V.world_m, D K.code ∧ N.reads_d V.pair_l K M

/-- 家族中的每个复宇宙，都从某个成员复宇宙的一个世界中被完整观察。 -/
structure Mm_axioms_d (B : Mv_bg_m.{u}) (F : (B.model.Domain → Prop) → Prop)
    (s : Ym_forcing_m := .all_definable) : Prop where
  inhabited : ∃ C, F C
  multiverses : ∀ C, F C → Ym_axioms_d B C s
  observes : ∀ C, F C → ∃ D, F D ∧ ∃ (N : B.world_m) (z : N.zfc_d B.omega),
    D N.code ∧ Mm_observes_d B C N z s

end YesMetaZFC.SetTheory.Multiverse
