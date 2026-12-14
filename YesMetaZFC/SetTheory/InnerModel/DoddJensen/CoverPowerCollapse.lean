import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerSource
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerWindow
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # 正则遗传片段的传递超幂及常值嵌入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X R c V G p B S q P : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open FilterZF
include hw

/-- 记录实际商、坍塌、复合后的常值箭头。 -/
structure Dj_up_d (p : M.Models KP) (ω κ X V Y j : M.Domain) : Prop where
  trans : M.TransitiveSet Y
  elementary : ∃ c R d S, Smem_d (kp_pair_l p) c X R ∧ Smem_d (kp_pair_l p) d Y S ∧
    Smap_d (kp_pair_l p) ω c d X Y j
  data : ∃ c R q G u B T F, Smem_d (kp_pair_l p) c X R ∧ Dj_core_power_d p ω κ X V R q G u B T ∧
    Wc_iso_d B T Y F ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Dj_real_const_d κ u F x y

theoremₛ dj_power_collapse_l {t H v}
    (reg : D.IsRegularCardinal J t) (wt : M.mem ω t.val) (hh : H_d J t H) (vh : D.mem v H)
    (pow : Dj_power_d k ω v.val P) (ultra : Rel_ultra_d v.val P V)
    (wf : ∀ ⦃a R c G q B T⦄, Smem_d I a H.val R →
      Dj_core_power_d k ω v.val H.val V R c G q B T → Wf_rel_d B T) : ∃ Y j, Dj_up_d k ω v.val H.val V Y j := by
  have ne : ∃ x, M.mem x H.val := ⟨v.val, vh⟩
  obtain_dep ⟨a, R, src⟩ := smdl_membership_l I Z ne
  obtain_dep ⟨q, G, u, B, T, ul⟩ := dj_core_power_exists_l Z hw v.property H.property ne ultra.base R
  obtain_dep ⟨i, elem, ext, read⟩ := dj_power_embedding_l C hw reg wt hh vh pow ultra src ul
  obtain_dep ⟨Y, F, iso⟩ := wc_iso_exists_l k (ZF.separates_l Z) (wf src ul) ext
  obtain_dep ⟨b, bb⟩ := ul.2.code.2.1
  obtain_dep ⟨y, yy, _⟩ := iso.function.2.1 b bb
  obtain_dep ⟨d, S, dst⟩ := smdl_membership_l I Z ⟨y, yy⟩
  have collapse : Smap_d I ω q d B Y F := by
    apply smap_of_iso_l I Z hw ul.2.code dst.1 (iso.bijection_l k)
    intro r s x y rx sy
    obtain ⟨rb, xy⟩ := iso.function.bound_l rx
    obtain ⟨sb, yy⟩ := iso.function.bound_l sy
    exact (iso.member r rb s sb x xy y yy rx sy).trans
      ⟨fun h => (dst.2 x y).mpr ⟨xy, yy, h⟩, fun h => ((dst.2 x y).mp h).2.2⟩
  obtain_dep ⟨j, map, comp⟩ := smap_comp_l I Z elem collapse
  refine ⟨Y, j, iso.transitive, ⟨a, R, d, S, src, dst, map⟩, a, R, q, G, u, B, T, F, src, ul, iso, ?_⟩
  intro x z
  refine (comp x z).trans (and_congr_right fun xh => ?_)
  constructor
  · rintro ⟨w, xw, wz⟩
    obtain_dep ⟨_, f, _, val, fw⟩ := (read x w).mp xw
    exact ⟨w, ⟨f, fw, val⟩, wz⟩
  · rintro ⟨w, ⟨f, fw, val⟩, wz⟩
    exact ⟨w, (read x w).mpr ⟨xh, f, ul.2.map.projection.input_mem_of_pairMember fw, val, fw⟩, wz⟩

end YesMetaZFC.SetTheory.InnerModel
