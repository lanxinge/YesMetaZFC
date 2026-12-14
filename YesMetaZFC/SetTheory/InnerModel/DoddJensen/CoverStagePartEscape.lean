import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePartCode

/-! # 任意 K 小的表都漏掉同一壳的一个低码像

不要求该表事先放进反例壳的值域。对表中两项所编码的传递集，
在 K 中统一取码；坍塌的唯一性给出实际单射。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (ext : Extensional M) in
private set_predicate Dj_pair_read_d / dj_pair_read_m (Y x p) in M using ext :=
  ⟪∃ D ∈ Y, ∃ R ∈ Y, kpair0_sat_l(p,D,R) ∧ ∃ f, wc_iso_sat_l(D,R,x,f)⟫

theoremₛ dj_code_bound_l {Y Q t} (sq : M.IsCartesianProduct I Q Y Y) :
    ∃ L, M.CardinalLessOrEqual I L Q ∧ ∀ x, M.mem x t →
      ∀ D, M.mem D Y → ∀ R, M.mem R Y → ∀ f, Wc_iso_d D R x f → M.mem x L := by
  obtainₛ L,cut := ⟪x ∈ t | ∃ p ∈ Q, Dj_pair_read_d(Y,x,p)⟫
  let ρ : Env M 1 := ⟨fun _ => Y,fun _ => Y⟩
  let φ : BinarySchema 1 := ⟨closedₛ dj_pair_read_m (.bound 2) (.bound 1) .newest⟩
  have read x p : φ.denote ρ x p ↔ Dj_pair_read_d Y x p := readₛ dj_pair_read_sat_l Z.1 ..
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := L) (Y := Q)
    (fun x xl => ((cut x).mp xl).2.imp fun p h => ⟨h.1,(read x p).mpr h.2⟩)
  refine ⟨L,⟨f,fn,?_⟩,?_⟩
  · intro x y p xp yp
    obtain_dep ⟨D,_,R,_,tag,_,iso⟩ := (read x p).mp (pick _ _ xp)
    obtain_dep ⟨D',_,R',_,tag',_,iso'⟩ := (read y p).mp (pick _ _ yp)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact iso.unique_l Z iso'
  · intro x xt D dy R ry u iso
    obtain_dep ⟨p,tag⟩ := I.total D R
    exact (cut x).mpr ⟨xt,p,(sq p).mpr ⟨D,dy,R,ry,tag⟩,D,dy,R,ry,tag,u,iso⟩

local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include hw inf hd bad g

namespace Dj_reduction_d

theoremₛ part_escape_l
    (next : D.IsHartogsNumber J t d)
    (cover : ∀ y, M.mem y T → ∃ x, Rd_entry_d x y j)
    {Y : D.Domain} (small : D.CardinalLessOrEqual J Y d) :
    ∃ x y, M.mem x E ∧ Ra_bounded_d κ x ∧ Rd_entry_d x y j ∧ ¬ M.mem y Y.val := by
  apply Classical.byContradiction
  intro no
  have hit x (xe : M.mem x E) (lo : Ra_bounded_d κ x) y (xy : Rd_entry_d x y j) :
      M.mem y Y.val := Classical.byContradiction fun h => no ⟨x,y,xe,lo,xy,h⟩
  have im := dj_core_inner_l Z ω
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  obtainₛ o,ho := ⟪ωₛ[D]⟫ via W
  have we := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have wd : D.mem o d := Eq.mpr (congrArg (fun x => M.mem x δ) we) ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  have id : D.IsInfiniteCardinal J o d := ⟨cd,ZF.exists_inclusionInjection W J (cd.1.transitive o wd)⟩
  obtainₛ Q₀,sq := ⟪Y ×ₖ Y⟫ via l
  obtain_dep ⟨_,qd⟩ := ZF.infinite_product_l J W ho id small small sq
  obtain_dep ⟨L,⟨_,lq⟩,decode⟩ := dj_code_bound_l (dj_core_zfc_l C hw) (t := t) sq
  obtain_dep ⟨f,inj⟩ := ZF.exists_compositionInjection W J lq qd
  obtain_dep ⟨_,_,_,_,_,dt,_⟩ := g.slice
  apply bad.no_short_l Z hw inf.1.1 L.property _ dt f.property
    (KP.kp_injection_image_l l k Subtype.val im.inj im.full inj)
  intro y yt
  have yτ := bad.sub y yt
  obtain_dep ⟨x,xy⟩ := cover y yt
  have xe := (g.toLr_map_d.mem_l Z hw xy g.image).mpr yτ
  obtain_dep ⟨S₀,R,s,r,p,se,sk,re,rq,ss,rr,cp,iso⟩ := g.part_decode_l C hw inf hd bad next
    (((g.part_height_l C hw inf hd bad x).mp xe).1) (g.height.mem xe).transitive xy
  have sy := hit _ se (.inl sk) _ ss
  have ry := hit _ re ((ra_bounded_iff_l g.square).mpr (.inr rq)) _ rr
  let s' : D.Domain := ⟨s,Y.property.transitive_l Z sy⟩
  let r' : D.Domain := ⟨r,Y.property.transitive_l Z ry⟩
  let p' : D.Domain := ⟨p,cp⟩
  let y' : D.Domain := ⟨y,dj_core_ordinal_l Z y (bad.ordinal.mem yτ)⟩
  let ρ : Env D 4 := ⟨fun i => [s',r',y',p'].get i,fun _ => s'⟩
  let e : D.Domain → M.Domain := Subtype.val
  apply decode y' yτ s' sy r' ry p'
  exact (wc_iso_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l e im.inj im.full (wc_iso_delta_l ..) ρ).mpr
      ((wc_iso_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
