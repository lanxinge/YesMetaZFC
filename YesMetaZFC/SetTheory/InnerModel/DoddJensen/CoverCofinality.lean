import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffHereditary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAdmissibleHeight

/-! # 极限层的高度就是 K 中临界点的后继基数

借助层内的收集直接辨认宏索引。后继基数的共尾度条件从而可原样用于这个索引。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_cutoff_d.height_l {d t} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (next : D.IsHartogsNumber J t d) (cut : Dj_cutoff_d k ω d.val U V b Y) : b = t.val := by
  let ne : Nonempty {x // M.mem x Y} := ⟨⟨d.val, (cut.iterable.stage_l Z).index⟩⟩
  have height := ja_admissible_height_l Z cut.limit.1 cut.layer ne (cut.model_l C hw wk ne)
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  have eq := cut.hereditary_l C hw wk card next hh
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have ew := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun x => M.mem x d.val) ew) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  have lim := (ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next).isLimitOrdinal
  apply Z.1.eq_of_same_members
  intro x
  rw [height, eq]
  constructor
  · rintro ⟨xh, ox⟩
    let a : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
    have oa := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := a)).mpr ox
    obtain_dep ⟨μ, mt, _, f⟩ := ZF.hmem_size_l J W ((hh a).mp xh)
    obtain_dep ⟨_, g⟩ := (next.2 μ (next.1.mem mt)).mp mt
    exact (next.2 a oa).mpr (ZF.exists_compositionInjection W J f g)
  · intro xt
    let a : D.Domain := ⟨x, t.property.transitive_l Z xt⟩
    exact ⟨ZF.h_ordinal_l J W lim hh (α := a) xt,
      (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := a)).mp (next.1.mem xt)⟩

end YesMetaZFC.SetTheory.InnerModel
