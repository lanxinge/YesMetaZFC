import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderFamily
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHereditary

/-! # K 的遗传片段给出的扩张坐标

有界公式的分离与统一化在 K 内完成。所得指标图是 κ 方块的子集，
因此仍在原来的遗传片段内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- 只需原片段在 K 内对子集封闭；目标无须是 Jensen 层。 -/
structure Dj_region_map_d (p : M.Models KP) (ω κ X θ Y j : M.Domain) : Prop extends
    Dj_frame_d p κ X θ Y j where
  limit : M.IsLimitOrdinal κ
  core : Dj_core_d p ω X
  subsets : ∀ ⦃T R⦄, M.mem T X → Dj_core_d p ω R → M.MemberSubset R T → M.mem R X

theoremₛ Dj_elementary_d.region_l {t H}
    (lim : D.IsLimitOrdinal t) (wt : M.mem ω t.val) (hh : H_d J t H)
    (elem : Dj_elementary_d k ω H.val Y j) (ty : M.TransitiveSet Y)
    (kx : M.mem κ H.val) (lk : M.IsLimitOrdinal κ) (mv : Rd_entry_d κ θ j) :
    ∃ r, M.IsRestrictionOf I r j H.val ∧ Dj_region_map_d k ω κ H.val θ Y r := by
  obtain_dep ⟨c,T,d,S,r,src,dst,res,map⟩ := elem
  have im := dj_core_inner_l Z ω
  have tr := image_transitive_l e im.full (ZF.h_transitive_l J W hh)
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have ot : D.mem o t := Eq.mpr (congrArg (fun x => M.mem x t.val) eq) wt
  have cl := im_rd_closed_l k l im (h_rd_closed_l (dj_core_zfc_l C hw) ho lim ot hh)
  have keep {T R} (tx : M.mem T H.val) (cr : Dj_core_d k ω R)
      (rt : M.MemberSubset R T) : M.mem R H.val :=
    ZF.h_subsets_l J W lim hh (B := ⟨T,H.property.transitive_l Z tx⟩) tx ⟨R,cr⟩ (fun x => rt x.val)
  refine ⟨r,res,⟨⟨(res.2 κ θ).mpr ⟨kx,mv⟩,map.1,cl,?_,?_,?_⟩,lk,H.property,fun _ _ => keep⟩⟩
  · intro n φ dp cp
    exact smap_delta_l I Z hw tr ty src dst map φ cp dp
  · intro B bx n φ ρ par
    obtain_dep ⟨R,cr,read⟩ := (H.property.transitive_l Z bx).sep_l Z hw φ ρ
      (fun i => H.property.transitive_l Z (par i))
    exact ⟨R,keep bx cr (fun i ir => ((read i).mp ir).1),read⟩
  · intro n φ ρ par total
    have ck := H.property.transitive_l Z kx
    obtain_dep ⟨Q,qx,sq⟩ := ja_prod_l k cl kx kx
    obtain_dep ⟨f,cf,fn,hit⟩ := ck.uniform_l C hw ck φ ρ
      (fun i => H.property.transitive_l Z (par i)) total
    exact ⟨f,keep qx cf (fun z hz => (sq z).mpr (fn.1 z hz)),fn,hit⟩

namespace Dj_region_map_d
variable (r : Dj_region_map_d k ω κ X θ Y j)
include r

omit hw in
theoremₛ agree_l {Q} (sq : M.IsCartesianProduct I Q κ κ) : Dj_agree_d k ω κ Q X := by
  have kx := r.inject.1.input_mem_of_pairMember r.move
  obtain_dep ⟨P,px,prod⟩ := ja_prod_l k r.closed kx kx
  have eq := Z.1.eq_of_same_members P Q fun i => (prod i).trans (sq i).symm
  exact fun _ cr kind => kind.elim (r.subsets kx cr) (r.subsets (eq ▸ px) cr)

theoremₛ directed_l : Dj_directed_d κ θ j := by
  obtain_dep ⟨a,L,oa,lev,kl⟩ := ja_member_ordinal_l Z κ r.limit.1
  have ck := r.core.transitive_l Z (r.inject.1.input_mem_of_pairMember r.move)
  have cl := ck.jensen_l Z hw oa lev
  obtain_dep ⟨p,q,pl,ql,fp,fq,all⟩ := ja_coordinates_l Z hw oa lev r.limit kl
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have known g (gl : M.mem g L) (fn : Fn0_d κ κ g) :=
    r.agree_l C sq g (cl.transitive_l Z gl) (.inr (fun z hz => (sq z).mpr (fn.1 z hz)))
  intro x y hx hy
  obtain_dep ⟨t,row⟩ := r.combine_l Z (known p pl fp) (known q ql fq) fp fq all hx hy
  exact ⟨t,p,q,row⟩

end Dj_region_map_d

end YesMetaZFC.SetTheory.InnerModel
