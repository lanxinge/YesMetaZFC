import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.SetTheory.Collapse.NumericReference

/-! # K 小传递集的成员矩阵与坍塌图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain} (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw in
theoremₛ Dj_small_d.numeric_l {d : D.Domain} {T Q : M.Domain}
    (sq : M.IsCartesianProduct I Q d.val d.val) (tr : M.TransitiveSet T) (sm : Dj_small_d k ω d.val T) :
    ∃ A R g, Dj_core_d k ω A ∧ Dj_core_d k ω R ∧ Dj_core_d k ω g ∧
      M.MemberSubset A d.val ∧ M.MemberSubset R Q ∧ Wc_iso_d A R T g := by
  let e : D.Domain → M.Domain := Subtype.val
  have im := dj_core_inner_l Z ω
  let t : D.Domain := ⟨T, sm.1⟩
  have tt : D.TransitiveSet t := fun x hx y hy => tr x.val hx y.val hy
  obtain_dep ⟨A, R, g, sub, rel, iso⟩ := wc_numeric_exists_l l tt
    (dj_small_core_l Z hw (a := t) (d := d) sm)
  have ad : M.MemberSubset A.val d.val := fun x hx => sub ⟨x, A.property.transitive_l Z hx⟩ hx
  have rq : M.MemberSubset R.val Q := by
    intro p hp
    let u : D.Domain := ⟨p, R.property.transitive_l Z hp⟩
    obtain_dep ⟨i, j, pair⟩ := rel.1 u hp
    have ij := rel.2 i j ⟨u, pair, hp⟩
    exact (sq p).mpr ⟨i.val, sub i ij.1, j.val, sub j ij.2, Model.Forcing.Internal.image_kpair_l e im.full pair⟩
  let ρ : Env D 4 := ⟨fun i => [A,R,t,g].get i, fun _ => t⟩
  have out : Wc_iso_d A.val R.val T g.val :=
    (wc_iso_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e im.inj im.full (wc_iso_delta_l ..) ρ).mp
        ((wc_iso_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))
  exact ⟨A.val, R.val, g.val, A.property, R.property, g.property, ad, rq, out⟩

end YesMetaZFC.SetTheory.InnerModel
