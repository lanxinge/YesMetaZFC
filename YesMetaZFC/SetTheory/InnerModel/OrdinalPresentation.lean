import YesMetaZFC.SetTheory.Collapse.RelationMap
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 传递集的关系表示与成员满嵌入下的解码 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theoremₛ wc_pullback_l (Z : M.Models ZF) {a T f} (tr : M.TransitiveSet T)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a T) :
    ∃ R, M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R a ∧ Wc_map_d a R T f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let η : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  obtain_dep ⟨R, rel, graph⟩ := ZF.exists_setRelationOn_of_denote Z I
    (BinarySchema.transportedOrdinalMembership kpair_convention_l) η a
  have read i j : Rd_entry_d i j R ↔ M.mem i a ∧ M.mem j a ∧
      ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d j y f ∧ M.mem x y :=
    (graph i j).trans (and_congr_right fun _ => and_congr_right fun _ =>
      Formula.denote_transportedOrdinalMembership_iff I η i j)
  have fn := bij.1.1
  refine ⟨R, rel, tr, fn0_of_function_l k fn, bij.2, fun i ia x _ ix y yt => ⟨?_, ?_⟩⟩
  · intro yx
    obtain_dep ⟨j, ja, jy⟩ := bij.2 y yt
    exact ⟨j, ja, (read j i).mpr ⟨ja, ia, y, x, jy, ix, yx⟩, jy⟩
  · rintro ⟨j, _, ji, jy⟩
    obtain_dep ⟨_, _, u, v, ju, iv, uv⟩ := (read j i).mp ji
    exact fn.1.2 j u y ju jy ▸ fn.1.2 i v x iv ix ▸ uv

theoremₛ wc_image_l (Z : Extensional M) (W : Extensional N) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {a R T f} (h : Wc_map_d a R T f) : Wc_map_d (e a) (e R) (e T) (e f) := by
  let η : Env M 4 := ⟨Fin.cases a (Fin.cases R (Fin.cases T (fun _ => f))), fun _ => f⟩
  let φ := wc_map_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have out := delta0_image_l e ei full (φ := φ) (wc_map_delta_l ..) η
  balance [Iff.mp, wc_map_sat_l,
    (out.mp ((wc_map_sat_l Z η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h))]

theoremₛ wc_recover_l (W : N.Models ZF) (Z : M.Models ZF) (e : N.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {a R : N.Domain} {T f} (h : Wc_map_d (e a) (e R) T f) : ∃ x, e x = T := by
  have wf := image_wf_reflect_l e full (h.well_founded_l (ZF.modelsKP Z))
  obtain_dep ⟨B,g,iso⟩ := wc_map_exists_l W (A := a) (R := R) wf
  exact ⟨B,Wc_map_d.unique_l Z (wc_image_l W.1 Z.1 e ei full iso) h⟩

end YesMetaZFC.SetTheory.InnerModel
