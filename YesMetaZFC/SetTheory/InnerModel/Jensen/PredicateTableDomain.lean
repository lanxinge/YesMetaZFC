import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerMaster

/-! # 重建内部理论所需的外层封闭性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X P i x A V h u N θ n η : M.Domain}

/-- 外层只用传递性、有限基封闭和带参数的有界分离。
可以是更高的 Jensen 层、传递 KP 模型或仅带这些封闭性的反射壳。 -/
structure Rti_outer_d (V : M.Domain) : Prop where
  trans : M.TransitiveSet V
  rud : Rd_closed_d V
  sep : ∀ {n : Nat} (φ : Delta0UnarySchema n) (η : Env M n), (∀ i, M.mem (η.bound i) V) →
    ∀ {X}, M.mem X V → ∃ P, M.mem P V ∧ ∀ x, M.mem x P ↔ M.mem x X ∧ φ.toUnarySchema.denote η x

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Ra_level_d.table_domain_l (lv : Ra_level_d A V) : Rti_outer_d V := by
  haveₛ⟨_,oa,base⟩ := lv
  exact ⟨ja_value_trans_l K base,(ja_value_closed_l K oa base).1,
    fun {_} φ η env {_} h => ja_separation_l Z oa base h φ η env⟩

theoremₛ Ra_height_d.in_outer_l (outer : Rti_outer_d N) (xn : M.mem X N) (ht : Ra_height_d θ X) : M.mem θ N := by
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => X⟩
  haveₛ⟨u,un,read⟩ := outer.sep φ η (fun i => i.elim0) xn
  have eq := Z.1.eq_of_same_members u θ fun x => (read x).trans
    ((and_congr_right fun _ => (show φ.toUnarySchema.denote η x ↔ M.IsOrdinal x from
      readₛ KP.ord0_sat_l k _ _)).trans (ht x).symm)
  exact eq ▸ un

end YesMetaZFC.SetTheory.InnerModel
