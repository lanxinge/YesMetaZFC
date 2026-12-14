import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighCollapse
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis

/-! # 高共尾度层中的小集合编号

先用层中规范良序作实际坍塌。由坍塌图的闭性得到层中的序数单射。
因此在给定的见证池里可用有界公式检验大小。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ F b B X θ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Ra_indexed_d / ra_indexed_m (θ E X) in M using l :=
  ⟪∃ a ∈ θ, ∃ g ∈ E, sc_index_sat_l(a,X,g)⟫

theoremₛ ra_indexed_delta_l {n} (θ E X : Term n) : (ra_indexed_m θ E X).IsDelta0 :=
  .existsMem _ (.existsMem _ (sc_index_delta_l ..))

theoremₛ Ra_indexed_d.bound_l (Z : M.Models ZF) {E}
    (next : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) θ κ) (small : Ra_indexed_d θ E X) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X κ := by
  obtain_dep ⟨a, at', g, _, index⟩ := small
  obtain_dep ⟨_, f⟩ := index.bound_l (ZF.modelsKP Z)
  obtain_dep ⟨_, h⟩ := (next.2 a index.ordinal).mp at'
  balance [ZF.exists_compositionInjection]

section
variable (W : M.Models ZF)
local_alias "L" => kp_pair_l (ZF.modelsKP W)
include W

theoremₛ Ra_collect_d.order_l {R}
    (ob : M.IsOrdinal b) (lev : Ja_value_d F b B) (h : Ra_collect_d B X) (xb : M.mem X B)
    (rb : M.mem R B) (wo : M.IsSetCodedWellOrder L R X) :
    ∃ a g, M.mem a B ∧ M.mem g B ∧ M.IsOrdinal a ∧ M.IsSetBijectionFromTo L g X a ∧
      ∀ x y i j, Rd_entry_d x i g → Rd_entry_d y j g → (Rd_entry_d x y R ↔ M.mem i j) := by
  obtain_dep ⟨a, ⟨g, col, ran⟩, _⟩ := ZF.wellOrderType_existsUnique W L wo
  have oa := Structure.IsWellOrderType.isOrdinal W L wo ⟨g, col, ran⟩
  have fn : M.IsSetFunctionFromTo L g X a :=
    ⟨col.1, col.2.1, fun x hx => ((col.2.1 x).mp hx).imp fun i xi => ⟨(ran i).mpr ⟨x, xi⟩, xi⟩⟩
  have graph : Wc_graph_d X R g := by
    refine ⟨col.1.1, fun x i xi => ?_⟩
    have xx := fn.input_mem_of_pairMember xi
    exact ⟨xx, fun y hy _ => (col.2.1 y).mp hy, col.2.2.2 x xx i xi⟩
  have fn' := fn0_of_function_l (ZF.modelsKP W) fn
  obtain ⟨ab, gb⟩ := h.collapse_l W ob lev xb rb (wf_of_collapse_l W fn' graph)
    fn' graph (fun i hi => (ran i).mp hi)
  exact ⟨a, g, ab, gb, oa, ⟨⟨fn, col.isSetInjective W L wo⟩,
    fun i hi => ((ran i).mp hi).imp fun x xi => ⟨fn.input_mem_of_pairMember xi, xi⟩⟩,
    fun _ _ _ _ => col.relation_iff_mem W L wo⟩

end

namespace Ra_high_d
variable (ok : M.IsOrdinal κ) (h : Ra_high_d k κ F b B) (xb : M.mem X B)
  (sm : M.CardinalLessOrEqual I X κ)
include ok h xb sm

theoremₛ index_l (next : M.IsHartogsNumber I θ κ) : Ra_indexed_d θ B X := by
  obtain_dep ⟨R, rb, wo⟩ := ja_bounded_order_l Z h.limit.1 h.level xb
  obtain_dep ⟨a, g, _, gb, oa, bij, _⟩ := Ra_collect_d.order_l Z h.limit.1 h.level
    (h.collect_domain_l C ok sm) xb rb wo
  obtainₛ _, rev := ⟪invₛ(g)⟫ via bij
  obtain_dep ⟨_, f⟩ := sm
  have at' := (next.2 a oa).mpr (ZF.exists_compositionInjection Z I rev.1 f)
  exact ⟨a, at', g, gb, Sc_index_d.of_injection_l k oa bij.1⟩

end Ra_high_d

end YesMetaZFC.SetTheory.InnerModel
