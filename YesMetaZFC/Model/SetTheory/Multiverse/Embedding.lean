import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower

/-! # 反向超幂和初等嵌入的迭代

超幂代表只取原世界自身的集合函数；相等和隶属按给定超滤子计算。
嵌入由原世界里的一个公式和参数定义，迭代用同一公式和参数的像。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal LargeCardinal
universe u
namespace Mv_bg_m
variable (B : Mv_bg_m.{u})

noncomputable abbrev local_pair_l {M : B.world_m} (z : M.zfc_d B.omega) :=
  kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (B.models_l z)))

noncomputable def ultrapower_d (M N : B.world_m) (z : M.zfc_d B.omega) (D U : M.native_l.Domain)
    (q : B.model.Domain) : Prop :=
  let J := B.local_pair_l z
  FilterZF.Maximal_d (ℳ := M.native_l) D U ∧
    Mv_quotient_d N q (fun f : Nu_rep_m J D => f.graph.val) (Nu_eq_d J U) (Nu_mem_d J U)

/-- 指定元素的超幂像由它的常值函数类读出。 -/
noncomputable def constant_image_d {M N : B.world_m} (z : M.zfc_d B.omega) (D a : M.native_l.Domain)
    (q : B.model.Domain) (b : N.native_l.Domain) : Prop :=
  let J := B.local_pair_l z
  ∃ f : Nu_rep_m J D, Nu_const_d J a f ∧ B.model.PairMember B.pair_l f.graph.val b.val q

/-- K 的载体、关系及嵌入的图在 M 中参数可定义。初等性逐个观察者内部公式检验。 -/
noncomputable def embedding_d (M K : B.world_m) (φ a j : B.model.Domain) : Prop :=
  M.defines_d B.omega K.carrier ∧ M.defines_rel_d B.omega K.rel ∧
    Mv_code_m.formula_d (I := B.pair_l) B.omega φ ∧ B.model.mem a M.carrier ∧
    Smap_d B.pair_l B.omega M.code K.code M.carrier K.carrier j ∧
    ∀ x y, B.model.mem x M.carrier → B.model.mem y M.carrier →
      (B.model.PairMember B.pair_l x y j ↔ M.holds_d B.omega φ a [x, y, a])

/-- 先前嵌入的目标经给定同构识别为 M，且其参数先经嵌入再经同构正好成为 a。 -/
noncomputable def predecessor_d (C : B.model.Domain → Prop) (M : B.world_m) (φ a : B.model.Domain) : Prop :=
  ∃ (P K : B.world_m) (b j i y : B.model.Domain), C P.code ∧ B.embedding_d P K φ b j ∧ K.iso_map_d M i ∧
    B.model.PairMember B.pair_l b y j ∧ B.model.PairMember B.pair_l y a i

end Mv_bg_m
end YesMetaZFC.SetTheory.Multiverse
