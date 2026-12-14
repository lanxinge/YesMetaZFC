import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverObstruction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreNumeric
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedCount

/-! # 从前驱层里的生成壳取回 K 小集

把层内编号的值域和成员关系分别分离出来。这两者是临界点上的旧关系，
在 K 内取真正的良基坍塌即可恢复被编号的传递集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ Q U a X V T f : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw in
theoremₛ dj_core_iso_l {S R g} (ok : M.IsOrdinal κ) (sk : M.MemberSubset S κ)
    (cs : Dj_core_d k ω S) (cr : Dj_core_d k ω R) (iso : Wc_iso_d S R T g) :
    Dj_small_d k ω κ T := by
  let s : D.Domain := ⟨S, cs⟩
  let r : D.Domain := ⟨R, cr⟩
  let d : D.Domain := ⟨κ, dj_core_ordinal_l Z κ ok⟩
  let e : D.Domain → M.Domain := Subtype.val
  have im := dj_core_inner_l Z ω
  have wf : Wf_rel_d s r := by
    intro A sub ne
    have sub' := KP.kp_sub_image_l e im.full sub
    obtain_dep ⟨x, xa, min⟩ := iso.well_founded_l k A.val sub' (ne.elim fun y h => ⟨y.val, h⟩)
    exact ⟨⟨x, A.property.transitive_l Z xa⟩, xa, fun y hy yx =>
      min y.val hy (KP.kp_edge_image_l l k e im.inj im.full yx)⟩
  let ρ : Env D 2 := ⟨Fin.cases s (fun _ => r), fun _ => s⟩
  have ext : Wc_ext_d s r :=
    (wc_ext_sat_l W.1 ρ .newest (.bound 1)).mp
      ((delta0_image_l e im.inj im.full (wc_ext_delta_l ..) ρ).mpr
        ((wc_ext_sat_l Z.1 _ _ _).mpr (iso.extensional_l Z.1)))
  obtain_dep ⟨B, F, code⟩ := wc_iso_exists_l l (ZF.separates_l W) wf ext
  let η : Env D 4 := ⟨fun i => [s,r,B,F].get i, fun _ => s⟩
  have outer : Wc_iso_d S R B.val F.val :=
    (wc_iso_sat_l Z.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e im.inj im.full (wc_iso_delta_l ..) η).mp
        ((wc_iso_sat_l W.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr code))
  obtainₛ _, rev := ⟪invₛ(F)⟫ via W, (code.bijection_l l)
  obtainₛ _, inc := ⟪s ↪ d⟫ using J via W, (fun x xs => sk x.val xs)
  have small := dj_core_small_l Z hw (a := B) (d := d) (ZF.exists_compositionInjection W J rev.1 inc)
  exact outer.unique_l Z iso ▸ small

private set_predicate Dj_internal_pair_d / dj_internal_pair_m (T S f p) in M :=
  ⟪∃ i ∈ S, ∃ j ∈ S, ∃ x ∈ T, ∃ y ∈ T, kpair0_sat_l(p,i,j) ∧
    rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(y,j,f) ∧ x ∈ y⟫

namespace Dj_break_d
variable (br : Dj_break_d k ω κ Q U a X V) (sq : M.IsCartesianProduct I Q κ κ)
include hw br sq

theoremₛ numbered_l (tt : M.TransitiveSet T) (tx : M.mem T X) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f T κ) : Dj_small_d k ω κ T := by
  have cl := (ja_value_closed_l K br.ordinal br.level).1
  have kx := br.stage.index
  obtain_dep ⟨S, sx, ran⟩ := cl.exists_l k .range fx fx fx
  have sk : M.MemberSubset S κ := fun i is' => ((ran i).mp is').elim fun _ xi => inj.1.output_mem_of_pairMember xi
  have cs := br.old S sx (.inl sk)
  have fs := (fn0_of_function_l k inj.1).retarget_l (C := S) (fun x i xi => (ran i).mpr ⟨x, xi⟩)
  obtain_dep ⟨g, fg, inv⟩ := fn0_inverse_l k fs inj.2 (fun i is' => (ran i).mp is')
  have qx := cl .prod κ κ κ kx kx kx Q (fun p => (sq p).trans
    ⟨fun ⟨i, ik, j, jk, tag⟩ => ⟨i, j, ik, jk, tag⟩, fun ⟨i, j, ik, jk, tag⟩ => ⟨i, ik, j, jk, tag⟩⟩)
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_internal_pair_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  let ρ : Env M 3 := ⟨fun i => [T,S,f].get i, fun _ => T⟩
  obtain_dep ⟨R, rx, sep⟩ := ja_separation_l Z br.ordinal br.level qx φ ρ
    (Fin.cases tx (Fin.cases sx (Fin.cases fx (fun i => i.elim0))))
  have read p : M.mem p R ↔ M.mem p Q ∧ Dj_internal_pair_d T S f p :=
    (sep p).trans (and_congr_right fun _ => readₛ dj_internal_pair_sat_l Z.1 ..)
  have cr := br.old R rx (.inr (fun p pr => ((read p).mp pr).1))
  refine dj_core_iso_l Z hw (g := g) br.stage.ordinal sk cs cr ⟨tt, fg, ?_, ?_, ?_⟩
  · intro x xt
    obtain_dep ⟨i, is', xi⟩ := fs.2.1 x xt
    exact ⟨i, is', (inv i x).mpr xi⟩
  · exact fun i _ j _ x _ ix jx => inj.1.1.2 x i j ((inv i x).mp ix) ((inv j x).mp jx)
  · intro i is' j js x xt y yt ix jy
    constructor
    · rintro ⟨p, pair, pr⟩
      obtain_dep ⟨_, _, _, _, _, u, _, v, _, tag, ui, vj, uv⟩ := (read p).mp pr
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
      exact inj.2 u x _ ui ((inv _ x).mp ix) ▸ inj.2 v y _ vj ((inv _ y).mp jy) ▸ uv
    · intro xy
      obtain_dep ⟨p, tag⟩ := I.total i j
      exact ⟨p, tag, (read p).mpr ⟨(sq p).mpr ⟨i, sk i is', j, sk j js, tag⟩,
        i, is', j, js, x, xt, y, yt, tag, (inv i x).mp ix, (inv j y).mp jy, xy⟩⟩

theoremₛ generated_l {b r p} (ob : M.IsOrdinal b) (lt : Ja_value_d U b T)
    (tx) (kt : M.mem κ T) (low : ∀ i, M.mem i r → M.mem i κ ∨ i = κ)
    (gen : Ra_generated_d k ω U T r p) : Dj_small_d k ω κ T := by
  obtain_dep ⟨_, fx, inj⟩ := gen.number_l Z hw br.stage.limit_l kt ob lt br.ordinal br.level tx low
  exact br.numbered_l Z hw sq (ja_value_trans_l K lt) tx fx inj

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
