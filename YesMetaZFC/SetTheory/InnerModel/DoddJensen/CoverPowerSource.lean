import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCoreRank
import YesMetaZFC.Model.SetTheory.Reflection.SourceTransfer
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize

/-! # K 的正则遗传片段对内外两套赋值的闭性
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

variable {t H v : D.Domain} (reg : D.IsRegularCardinal J t) (wt : M.mem ω t.val)
  (hh : H_d J t H) (vh : D.mem v H)
include reg wt hh vh

/-- K 中的 H(t) 自己就含有所有从 v 到该片段的 K 函数。 -/
theoremₛ dj_power_source_l (pow : Dj_power_d k ω v.val P)
    (space : ∀ f, M.mem f G ↔ Dj_core_d k ω f ∧ Fn0_d v.val H.val f) :
    Source_d H.val v.val P ∧ ∀ f, M.mem f G ↔ M.mem f H.val ∧ Fn0_d v.val H.val f := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have ot : D.mem o t := Eq.mpr (congrArg (fun z => M.mem z t.val) eq) wt
  constructor
  · intro x
    refine (pow x).trans ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, H.property.transitive_l Z h.1⟩⟩
    exact ZF.h_subsets_l J W reg.isLimitOrdinal hh vh ⟨x, h.2⟩ (fun y hy => h.1 y.val hy)
  · intro f
    refine (space f).trans (and_congr_left fun fn => ⟨fun cf => ?_, fun fh => H.property.transitive_l Z fh⟩)
    exact ZFC.h_function_l (dj_core_zfc_l C hw) wo reg ot hh vh
      (dj_function_read_l Z hw (a := v) (b := H) (h := ⟨f, cf⟩) fn)

/-- 统一化沿成员满的包含图上移，故可检验背景中的全部内部公式。 -/
theoremₛ dj_power_uniform_l (src : Smem_d I c H.val R) :
    M.TransitiveSet H.val ∧ Sc_theory_d I ω H.val R ∧ Sc_uniform_d I ω H.val R v.val := by
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have mo : M.IsOmega o.val := eq.symm ▸ hw
  have ot : D.mem o t := Eq.mpr (congrArg (fun z => M.mem z t.val) eq) wt
  obtain_dep ⟨b, S, raw⟩ := smdl_membership_l J W ⟨v, vh⟩
  have m : Smem_d J b H S := raw
  have tr := ZF.h_transitive_l J W hh
  have theory := sc_h_theory_l cm wo reg ot hh S m
  have uniform : Sc_uniform_d J o H S v := by
    apply (sc_uniform_mem_l J W.1 tr m vh).mpr
    exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ah _ total => h_uniform_l cm wo reg ot hh ah total
  have left := image_sc_theory_l e im.inj im.full W Z wo mo m.1 theory
  have right := image_sc_uniform_l e im.inj im.full W Z wo mo m tr vh uniform
  have same := (smem_unique_l I Z.1 (image_smem_l e im.inj im.full l k m) src).2
  rw [show e o = ω from eq, same] at left right
  exact ⟨image_transitive_l e im.full tr, left, right⟩

theoremₛ dj_power_embedding_l (pow) (ultra : Rel_ultra_d v.val P V)
    (src) (ul : Dj_core_power_d k ω v.val H.val V R q G p B S) :
    ∃ j, Smap_d I ω c q H.val B j ∧ Wc_ext_d B S ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x H.val ∧ ∃ f, M.mem f G ∧ Rs_const_d v.val x f ∧ Rd_entry_d f y p := by
  obtain ⟨tr, theory, uniform⟩ := dj_power_uniform_l C hw reg wt hh vh src
  obtain ⟨source, space⟩ := dj_power_source_l C hw reg wt hh vh pow ul.1
  obtain_dep ⟨j, elem, const⟩ := rs_constant_embedding_l Z hw tr src theory uniform vh source ultra space ul.2
  have ext : Wc_ext_d H.val R := by
    intro a ah b bh same
    apply Z.1.eq_of_same_members
    intro z
    exact ⟨fun za => ((src.2 z b).mp ((same z (tr a ah z za)).mp
      ((src.2 z a).mpr ⟨tr a ah z za, ah, za⟩))).2.2,
      fun zb => ((src.2 z a).mp ((same z (tr b bh z zb)).mpr
        ((src.2 z b).mpr ⟨tr b bh z zb, bh, zb⟩))).2.2⟩
  exact ⟨j, elem, elem.extensional_l Z hw src.1 ul.2.code ext, const⟩

end YesMetaZFC.SetTheory.InnerModel
