import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageIdentity
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderSource

/-! # 同一还原的全部遗传片段作指标架

不假设 η 是 K 的基数，也不把 E 当成 K 的 Hη。先从 F 反射有限
基本运算，再按 E 自身的传递容器作分离。有相对首缺口且 E 在前驱内
时，统一选择和配对取自此前驱；两者实际使用的图只在 κ 方块上。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include hw inf hd bad g

namespace Dj_reduction_d

theoremₛ part_closed_l : Rd_closed_d E := by
  have im := dj_core_inner_l Z ω
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W ct
  have same : F = H.val := Z.1.eq_of_same_members _ _ fun x =>
    (g.targetPart x).trans (dj_region_l Z hw hh x).symm
  have wt := bad.ordinal.transitive δ dt ω ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  have cf : Rd_closed_d F := same.symm ▸ im_rd_closed_l k l im
    (h_rd_closed_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) lt wt hh)
  let φ := rd_closed_m (.newest : Term 1)
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have sat x : Formula.satisfies (ρ x) φ ↔ Rd_closed_d x := rd_closed_sat_l k (ρ x) .newest
  have tr := g.toLr_map_d.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (rd_step_delta_l ..) (ρ E) (ρ F) (fun _ => g.part)
  exact (sat E).mp (tr.mpr ((sat F).mpr cf))

theoremₛ part_separation_l {D₀} (de : M.mem D₀ E) {n} (φ : Delta0UnarySchema n)
    (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) E) :
    ∃ V, M.mem V E ∧ ∀ x, M.mem x V ↔ M.mem x D₀ ∧ φ.denote ρ x := by
  have cl := g.part_closed_l C hw inf hd bad
  obtain_dep ⟨L,_,_,le,_,_,tl,dl,_⟩ := g.part_inside_l C hw inf hd bad de
  obtain_dep ⟨V,ve,tv,lv,args⟩ := rd_finite_enclosed_l k cl le tl
    (List.ofFn ρ.bound) (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain_dep ⟨U',_,_,ue,_,_,tu,xu,_⟩ := g.part_inside_l C hw inf hd bad (par i)
      exact ⟨U',ue,tu,xu⟩)
  exact rd_separation_l k cl g.sourceTrans ve tv φ ρ
    (fun i => args _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (lv D₀ dl)

theoremₛ floor_frame_l {R a H Y}
    (gap : Ra_first_gap_d R η E a H Y) (sub : M.MemberSubset E H) :
    ∃ r, M.IsRestrictionOf I r j E ∧ Dj_frame_d k κ E δ F r ∧ Dj_directed_d κ δ r := by
  obtain_dep ⟨_,_,_,_,r,src,dst,res,map⟩ := g.elementary
  have kh := sub κ g.critical
  have keep f (fh : M.mem f H) (fn : Fn0_d κ κ f) : M.mem f E :=
    gap.old g.above fh ((ra_bounded_iff_l g.square).mpr
      (.inr (fun z hz => (g.square z).mpr (fn.1 z hz))))
  have base : Dj_frame_d k κ E δ F r := by
    refine ⟨(res.2 κ δ).mpr ⟨g.critical,g.move⟩,map.1,g.part_closed_l C hw inf hd bad,
      ?_,fun _ h => g.part_separation_l C hw inf hd bad h,?_⟩
    · intro n φ dp cp
      exact smap_delta_l I Z hw g.sourceTrans g.targetTrans src dst map φ cp dp
    · intro n φ ρ par total
      obtain_dep ⟨f,fh,fn,sel⟩ := ja_uniform_l Z gap.ordinal gap.level kh kh φ ρ
        (fun i => sub _ (par i)) total
      exact ⟨f,keep f fh fn,fn,sel⟩
  obtain_dep ⟨p,q,ph,qh,fp,fq,hit⟩ := ja_coordinates_l Z hw gap.ordinal gap.level g.limit kh
  exact ⟨r,res,base,fun _ _ => base.combine_l Z (keep p ph fp) (keep q qh fq) fp fq hit⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
