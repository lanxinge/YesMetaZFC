import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.Model.SetTheory.Embedding.OrdinalIndexImage

/-! # 小壳逆坍塌图的首个移动点

若壳含 μ 的全部元素、μ 和 μ⁺，反射一次单射的存在性后，每个落在 μ⁺
之下的像都有完整的成员原像。因此 μ⁺ 的原像就是临界点。
-/

namespace YesMetaZFC.SetTheory.Lr_map_d
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω μ κ δ B j : M.Domain} {Φ : List Lr_formula} (hw : M.IsOmega ω)
  (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
include hw h

theorem small_range_l {a b : M.Domain} (fix : Rd_entry_d μ μ j)
    (point : ∀ i, M.mem i μ → Rd_entry_d i i j) (om : M.IsOrdinal μ)
    (mem : (⟨2, Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (ab : Rd_entry_d a b j) (size : M.CardinalLessOrEqual I b μ) :
    ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ Rd_entry_d x y j := by
  let x : N.Domain := ⟨a, h.src_l ab⟩
  let m : N.Domain := ⟨μ, h.src_l fix⟩
  let ρ : Env N 2 := ⟨Fin.cases x (fun _ => m), fun _ => x⟩
  let η : Env M 2 := ⟨Fin.cases b (fun _ => μ), fun _ => b⟩
  have mv := h.sat_l Z hw mem ρ η (Fin.cases ab (fun _ => fix))
  have low : N.CardinalLessOrEqual (kp_pair_l l) x m :=
    (Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l l) l.1 ρ .newest (.bound 1)).mp
      (mv.mpr ((Formula.satisfies_cardinalLessOrEqual_iff I Z.1 η .newest (.bound 1)).mpr size))
  obtain_dep ⟨f, ff⟩ := low
  have inj := KP.kp_injection_image_l l k Subtype.val (fun _ _ h => Subtype.ext h)
    (rt_model_full_l h.trans h.ne_l) ff
  obtain_dep ⟨_, _, _, _, _, tv, src, dst, map, _⟩ := h.graph
  obtain_dep ⟨_, _, _, _, read⟩ := map.index_image_l Z hw h.trans tv src dst ab fix point f.property om inj
  exact read

theorem critical_l (om : M.IsOrdinal μ) (hk : M.IsHartogsNumber I δ μ)
    (lim : M.IsLimitOrdinal δ) (size : M.CardinalLessOrEqual I B μ)
    (fix : Rd_entry_d μ μ j) (point : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (mem : (⟨2, Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ) (move : Rd_entry_d κ δ j) :
    M.IsLimitOrdinal κ ∧ M.mem μ κ ∧ M.mem κ δ ∧ ∀ a, M.mem a κ → Rd_entry_d a a j := by
  have lk := (h.limit_l Z hw move).mpr lim
  have md := (hk.2 μ om).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨_, sub⟩ := ZF.exists_inclusionInjection Z I (h.trans κ (h.src_l move))
  obtain_dep ⟨_, inj⟩ := size
  have kd := (hk.2 κ lk.1).mpr (ZF.exists_compositionInjection Z I sub inj)
  refine ⟨lk, (h.mem_l Z hw fix move).mpr md, kd, ?_⟩
  intro a ak
  obtain_dep ⟨b, ab⟩ := h.value_l (h.trans κ (h.src_l move) a ak)
  have bd := (h.mem_l Z hw ab move).mp ak
  have ob := hk.1.mem bd
  have all := h.small_range_l Z hw fix point om mem ab ((hk.2 b ob).mp bd)
  obtain_dep ⟨_, fixed⟩ := h.fixed_l Z hw ob.transitive
    (fun y hy => ((all y).mp hy).imp fun _ g => g.2)
  have eq : a = b := Z.1.eq_of_same_members a b fun i => by
    constructor
    · intro ia
      obtain_dep ⟨u, iu⟩ := h.value_l (h.trans a (h.src_l ab) i ia)
      have ub := (h.mem_l Z hw iu ab).mp ia
      exact (h.inj_l iu (fixed u ub)).symm ▸ ub
    · intro ib
      exact (h.mem_l Z hw (fixed i ib) ab).mpr ib
  exact eq.symm ▸ ab

end YesMetaZFC.SetTheory.Lr_map_d
