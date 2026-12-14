import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.SetTheory.InnerModel.OD.OrderElements
import YesMetaZFC.SetTheory.InnerModel.HOD.Models
import YesMetaZFC.SetTheory.InnerModel.OD.Choice

/-! # 由序数可定义的鼠模型码恢复其全部遗传参数

测度只含层中对象。载体上的相对 Jensen 良序由测度和一个序数唯一给出，
所以每个成员都由自己在良序中的位置定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U s : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M) in
private set_predicate Dj_od_order_d / dj_od_order_m (q a R) in M using J :=
  ⟪∃ U X, Od_eval_d(q,U) ∧ Ra_order_value_d(U,a,X,R)⟫

include Z in
theoremₛ Dj_stage_d.od_l (st : Dj_stage_d κ X U) (ox : Od_d X) (ou : Od_d U) :
    ∀ y, M.mem y X → Od_d y := by
  obtain_dep ⟨_,ob,lx⟩ := st.level
  obtain_dep ⟨a,R,oa,rep⟩ := ja_order_rep_l Z ob lx
  have wo := (ra_order_coherence_l K oa rep).2.1
  obtain_dep ⟨q,hq⟩ := (od_code_range_l I Z).mp ou
  let φ : UnarySchema 2 := ⟨closedₛ dj_od_order_m (𝒞 := kpair_convention_l)
    (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases q (fun _ => a),fun _ => q⟩
  have read B : φ.denote ρ B ↔ Dj_od_order_d I q a B := readₛ dj_od_order_sat_l I Z.1 ..
  have cr : Od_d R := by
    refine od_of_unique_l Z φ ρ (Fin.cases (od_eval_ordinal_l I Z hq) (fun _ => oa))
      (fun B => (read B).trans ⟨?_,fun h => h.symm ▸ ⟨U,X,hq,rep⟩⟩)
    rintro ⟨V,Y,hv,read'⟩
    obtain rfl := od_eval_unique_l I Z hv hq
    exact (ra_order_value_unique_l K read' rep).2
  exact fun _ yx => od_order_element_l Z ox cr wo yx

include Z in
theoremₛ Dj_stage_d.hod_l (st : Dj_stage_d κ X U)
    (sub : M.MemberSubset U X) (code : Rd_triple_d s κ X U) (os : Od_d s) : Hod_d s := by
  let φ : UnarySchema 1 := ⟨closedₛ .existsE (.existsE
    (rd_triple_m (.bound 3) (.bound 1) (.bound 2) .newest))⟩
  let ψ : UnarySchema 1 := ⟨closedₛ .existsE (.existsE
    (rd_triple_m (.bound 3) (.bound 1) .newest (.bound 2)))⟩
  have ox : Od_d X := by
    refine od_unique_parameter_l Z os φ (fun Y => ?_)
    simp only [φ,schema_read,Formula.satisfies_exists_iff,rd_triple_sat_l Z.1]
    change (∃ a b, Rd_triple_d s a Y b) ↔ Y = X
    exact ⟨fun ⟨_,_,t⟩ => (rd_triple_injective_l t code).2.1,fun e => e.symm ▸ ⟨κ,U,code⟩⟩
  have ou : Od_d U := by
    refine od_unique_parameter_l Z os ψ (fun V => ?_)
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,rd_triple_sat_l Z.1]
    change (∃ a b, Rd_triple_d s a b V) ↔ V = U
    exact ⟨fun ⟨_,_,t⟩ => (rd_triple_injective_l t code).2.2,fun e => e.symm ▸ ⟨κ,X,code⟩⟩
  have all := st.od_l Z ox ou
  obtain_dep ⟨_,_,lev⟩ := st.level
  have tr := ja_value_trans_l K lev
  have hx := hod_bounded_l k tr all ox (fun _ h => h)
  have hu := hod_bounded_l k tr all ou sub
  obtain_dep ⟨p,pu,sp⟩ := code
  exact (hb_ordinal_parameter_l Z st.ordinal).mp (ha_kpair_l Z (ha_ordinal_l Z false κ st.ordinal)
    (ha_kpair_l Z (hb_of_hod_l Z κ hx) (hb_of_hod_l Z κ hu) pu) sp)

end YesMetaZFC.SetTheory.InnerModel
