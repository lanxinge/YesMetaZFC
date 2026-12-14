import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPointLimit
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLongBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegionSize

/-! # 完整原像的编号初段不可能是早期初段的闭点
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F X f m r p : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)
local_alias "v" => (⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η,dj_core_ordinal_l Z η g.height⟩ : K.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : K.Domain)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : K.Domain)
namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A)
  (num : M.IsSetInjectionFromTo I m F δ) (fm : Rd_entry_d f m j)
include hw wm hd bad g agree num fm

theoremₛ numbered_l (res : M.IsRestrictionOf I r j E) :
    Dj_numbered_map_d k ω δ F m κ E r := by
  obtain_dep ⟨next,_,hh,_⟩ := g.full_l C hw hd.1 bad.ordinal agree
  have card := (g.toDj_lift_d.regular_l Z hw g.square agree).isCardinal
  have basic := (dj_successor_region_l Z hw (κ := κ) (η := η) (E := E)).mpr
    ⟨v,a,⟨E,g.smallPart⟩,rfl,rfl,rfl,card,next,hh⟩
  obtain_dep ⟨u,T,b,R,q,src,dst,qj,map⟩ := g.elementary
  have eq := Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (𝕀 := I) qj.1 res.1
    (fun x y => (qj.2 x y).trans (res.2 x y).symm)
  subst q
  exact ⟨g.limit.1.transitive μ g.lower ω wm,g.limit,⟨η,basic⟩,⟨g.sourceTrans,g.targetTrans,u,T,b,R,src,dst,map⟩,
    (res.2 κ δ).mpr ⟨g.critical,g.move⟩,fun i ik => (res.2 i i).mpr
      ⟨g.sourceTrans κ g.critical i ik,g.fixed i ik⟩,g.toDj_lift_d.numbered_l Z hw num fm g.part res⟩

include inf in
theoremₛ point_l {i} (ik : M.mem i κ) :
    ∃ b, M.mem b δ ∧ Dj_point_above_d k ω δ F P m i b := by
  obtainₛ r,res := ⟪j ↾ E⟫ using I
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  obtain_dep ⟨c,cd,low⟩ := dj_support_bound_l C hw ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) reg
    (fun t ht => ((g.basis t).mp ht).mouse_l) κ r
  have above : ∃ b, M.mem b δ ∧ M.mem κ b ∧ M.mem c b := by
    rcases hd.1.compare_eq_l Z.1 g.upper cd with eq | kc | ck
    · obtain_dep ⟨b,bd,cb⟩ := reg.isLimitOrdinal.2.2 c cd
      exact ⟨b,bd,eq.symm ▸ cb,cb⟩
    · obtain_dep ⟨b,bd,cb⟩ := reg.isLimitOrdinal.2.2 c cd
      exact ⟨b,bd,(hd.1.mem bd).transitive c cb κ kc,cb⟩
    · obtain_dep ⟨b,bd,kb⟩ := reg.isLimitOrdinal.2.2 κ g.upper
      exact ⟨b,bd,kb,(hd.1.mem bd).transitive κ kb c ck⟩
  obtain_dep ⟨b,bd,kb,cb⟩ := above
  exact ⟨b,bd,κ,kb,c,cb,E,r,ik,g.numbered_l C hw wm hd bad agree num fm res,low⟩

include inf in
theoremₛ not_closed_l (no : ¬ Im_measurable_d Z) :
    ¬ ∀ i, M.mem i κ → ∃ b, M.mem b κ ∧ Dj_point_above_d k ω δ F P m i b := by
  intro closed
  obtain_dep ⟨_,next,_,hf⟩ := g.full_l C hw hd.1 bad.ordinal agree
  have cd := KP.kp_cardinal_reflect_l l k e (dj_core_inner_l Z ω).inj
    (dj_core_inner_l Z ω).full (a := d) (hd.isCardinal Z I)
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have id : K.IsInfiniteCardinal J ⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ d :=
    ⟨cd,ZF.exists_inclusionInjection W J (cd.1.transitive _ wd)⟩
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) id next
  obtain_dep ⟨D,V,u,T,w⟩ := dj_window_model_l C hw wd cd next hf
  have eq : D.val = P := Z.1.eq_of_same_members _ _ (fun x =>
    (w.basis.absolute_l Z hw x).trans (g.basis x).symm)
  obtain_dep ⟨r,α,res,_,oa,_,desc,first⟩ := g.long_l C hw inf wm hd bad agree no
  have αδ := (g.long_bound_l C hw inf wm hd bad no (R := μ)
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) res oa desc first []).1
  have num' := g.numbered_l C hw wm hd bad agree num fm res
  have td := bad.successor_below_l C hw inf hd
  have low : M.mem α τ := bad.ordinal.transitive δ td α αδ
  exact num'.no_descent_l C hw w inf hd num.1 g.wide g.upper (bad.ordinal.transitive δ td κ g.upper)
    (eq.symm ▸ closed) reg hf (bad.ordinal.transitive α low) desc

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
