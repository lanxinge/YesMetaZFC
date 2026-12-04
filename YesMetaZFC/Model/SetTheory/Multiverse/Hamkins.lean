import YesMetaZFC.Model.SetTheory.Multiverse.Embedding
import YesMetaZFC.Model.SetTheory.Multiverse.Forcing
import YesMetaZFC.SetTheory.Axioms.Constructible

/-! # Gitman–Hamkins 的八条复宇宙公理

家族谓词选出观察背景中的世界码，可以表示集合或类。可实现性、可数性及
良基幻觉都用相应观察者的满足关系。集合力迫与保持 ZFC 的类力迫分别量化。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.Forcing.Internal
universe u

/-- 两种表述共有的公理。家族可取同构代表，背景内的同构识别世界。 -/
structure Mv_core_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop) : Prop where
  inhabited : ∃ c, C c
  worlds : ∀ c, C c → ∃ M : B.world_m, M.code = c ∧ M.zfc_d B.omega
  realizability : ∀ (M : B.world_m) (z : M.zfc_d B.omega), C M.code →
    ∀ N, B.realizes_d M N z → B.member_d C N
  countability : ∀ (M : B.world_m), C M.code → ∃ (N : B.world_m) (z : N.zfc_d B.omega),
    C N.code ∧ B.observes_d N M z (fun V K => K.countable_d V.omega)
  reverse_embedding : ∀ (M : B.world_m), C M.code → ∀ K φ a j,
    B.embedding_d M K φ a j → B.predecessor_d C M φ a

/-- Gitman–Hamkins 定义 1 的八条公理。 -/
structure Mv_axioms_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop) : Prop extends Mv_core_d B C where
  forcing : ∀ (M : B.world_m), C M.code → ∀ D R z, Cond_order_d M.native_l D R z →
    (∃ p, M.native_l.mem p D ∧ p ≠ z) →
    ∃ (G : B.model.Domain) (N : B.world_m), C N.code ∧ Mv_set_extension_d M N D R z G
  class_forcing : ∀ (M : B.world_m), C M.code → ∀ P : Mv_poset_m M B.omega, P.preserves_d →
    ∃ (G : B.model.Domain) (N : B.world_m), C N.code ∧ P.generic_d G ∧ P.extension_d G N
  mirage : ∀ (M : B.world_m), C M.code → ∃ (N : B.world_m) (z : N.zfc_d B.omega),
    C N.code ∧ B.observes_d N M z (fun V K => K.ill_omega_d V.omega)
  reverse_ultrapower : ∀ (M : B.world_m), C M.code → ∃ (P : B.world_m) (z : P.zfc_d B.omega)
    (w U : P.native_l.Domain) (q : B.model.Domain), C P.code ∧ P.native_l.IsOmega w ∧ B.ultrapower_d P M z w U q
  strong_reverse_ultrapower : ∀ (M : B.world_m), C M.code → ∀ D U,
    FilterZF.Maximal_d (ℳ := M.native_l) D U → ∃ (P : B.world_m) (z : P.zfc_d B.omega)
      (E V : P.native_l.Domain) (q : B.model.Domain), C P.code ∧ B.ultrapower_d P M z E V q ∧
        B.constant_image_d z E V q U

/-- Hamkins《The set-theoretic multiverse》第 9 节的反射原则：M 在 N 中的像
    恰是某个秩段，且这个像对整个 N 初等。 -/
def Mv_reflection_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop) : Prop :=
  ∀ M : B.world_m, C M.code → ∃ (N : B.world_m) (z : N.zfc_d B.omega)
    (θ X : N.native_l.Domain) (j : B.model.Domain), C N.code ∧ N.native_l.IsOrdinal θ ∧
    V_d (B.local_pair_l z) θ X ∧ Smap_d B.pair_l B.omega M.code N.code M.carrier N.carrier j ∧
    ∀ y : N.native_l.Domain, N.native_l.mem y X ↔
      ∃ x : M.native_l.Domain, B.model.PairMember B.pair_l x.val y.val j

/-- 同节的 L 吸收原则：观察者满足 V=L，并把原世界读成一个可数传递集合。 -/
def Mv_absorption_d (B : Mv_bg_m.{u}) (C : B.model.Domain → Prop) : Prop :=
  ∀ M : B.world_m, C M.code → ∃ (N : B.world_m) (z : N.zfc_d B.omega),
    C N.code ∧ N.native_l.SatisfiesSentence Axioms.vl_axiom ∧
    B.observes_d N M z (fun V K => K.countable_d V.omega ∧
      V.model.TransitiveSet K.carrier ∧ Smem_d V.pair_l K.code K.carrier K.rel)

end YesMetaZFC.SetTheory.Multiverse
