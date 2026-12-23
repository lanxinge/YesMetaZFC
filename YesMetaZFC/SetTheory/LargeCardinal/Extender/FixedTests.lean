import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEvaluationImage

/-! # 固定字母表上的有限幂测试
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d x A n t D B : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 一个有界初等图固定 d 和它的全部成员，就逐点固定所有有限 d 幂上的测试。
像中的每一列本身已在源中，无需假设目标不添任意新的低子集。 -/
theoremₛ Ea_subset_d.of_fixed_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (cl : Rd_closed_d X) (map : Ra_delta_map_d k X Y j) (dd : Rd_entry_d d d j)
    (fix : ∀ x, M.mem x d → Rd_entry_d x x j) : Ea_subset_d ω d X Y := by
  intro n D A nw sp sub ax
  have ar : Eg_arity_d d n A := fun _ ta => (sp _).mp (sub _ ta)
  have nn := map.natural_l Z hw tx nw (cl.naturals_l Z hw ax _ nw)
  haveₛ⟨B,by',ab⟩ := map.inject.1.2.2 _ ax
  have br : Eg_arity_d d n B := by
    transferₛ from ar via map.delta using [dd,nn,ab,eg_arity_delta_l] reading eg_arity_sat_l
  have same t (ft : Fn0_d n d t) : M.mem t A ↔ M.mem t B := by
    have tt := map.fixed_tuple_l Z hw tx cl ax fix nw ft
    transferₛ via map.delta using [tt,ab] reading Formula.satisfies_mem_iff
  suffices A = B from this.symm ▸ by'
  exact Z.1.eq_of_same_members A B fun t =>
    ⟨fun ta => (same t (ar _ ta)).mp ta,fun tb => (same t (br _ tb)).mpr tb⟩

end YesMetaZFC.SetTheory.LargeCardinal
