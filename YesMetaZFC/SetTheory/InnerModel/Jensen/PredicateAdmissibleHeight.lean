import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel

/-! # 可容许 Jensen 层的索引等于序数高度
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A b Y : M.Domain}

/-- 若索引属于该层，可在层内对任一给定谓词重建同索引的层。
所得序数截面已经穷尽本层序数，与截面自身也属于本层矛盾。 -/
theoremₛ ja_admissible_height_l (Z : M.Models ZF) (ob : M.IsOrdinal b) (lev : Ja_value_d A b Y)
    (ne : Nonempty {x // M.mem x Y}) (model : (rt_model_l Y ne).Models KPi) : Ra_height_d b Y := by
  let N := rt_model_l Y ne
  let e : N.Domain → M.Domain := Subtype.val
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K lev
  have miss : ¬ M.mem b Y := by
    intro by'
    let a : N.Domain := ⟨b, by'⟩
    obtain_dep ⟨T, lt⟩ := ja_value_exists_l model a a
    have level := lt.image_l e (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne)
    obtainₛ ω, hw := ⟪ωₛ[M]⟫
    obtain_dep ⟨δ, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l k) ω ob
    obtain_dep ⟨v, vy, part⟩ := ja_ordinal_part_l Z ob lev T.property
    have ht := ja_height_l Z hw ob mul level
    have eq : v = δ := Z.1.eq_of_same_members v δ (fun x => (part x).trans (ht x).symm)
    have od := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l k) (hw.isOrdinal k) ob mul
    exact KP.mem_irrefl_d k δ ((ja_height_l Z hw ob mul lev δ).mpr ⟨eq ▸ vy, od⟩)
  intro x
  refine ⟨fun xb => ⟨ja_value_ordinals_l K ob lev x xb, ob.mem xb⟩, ?_⟩
  rintro ⟨xy, ox⟩
  rcases KP.ordinal_trichotomy_l k ox ob with eq | lt | gt
  · exact (miss (eq ▸ xy)).elim
  · exact lt
  · exact (miss (tr x xy b gt)).elim

end YesMetaZFC.SetTheory.InnerModel
