import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegion

/-! # 反例壳中的正确区间和实际的缺失编码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)

/-- 在 v 以下完全正确的遗传片段。这里同时保留原像成员和固定点方程。 -/
def Dj_fixed_d (k : M.Models KP) (ω v j A : M.Domain) : Prop :=
  ∀ x, Dj_hered_d k ω v x → M.mem x A ∧ Rd_entry_d x x j

namespace Dj_lift_d
variable (hd : M.IsHartogsNumber I δ μ)
include hd h

theoremₛ below_l : M.mem η δ := by
  obtainₛ _, inc := ⟪η ↪ B⟫ using I via (h.trans η (h.subLevel _ h.index))
  obtain_dep ⟨_, inj⟩ := h.size
  exact (hd.2 η h.height).mpr (ZF.exists_compositionInjection Z I inc inj)

variable {u : D.Domain} (ut : u.val = τ) (card : D.IsCardinal J u)
include ut card hw

theoremₛ fixed_low_l {v} (vk : M.MemberSubset v.val κ) (prior : Dj_prior_d k ω v.val A)
    (cv : D.IsCardinal J v) : Dj_fixed_d k ω v.val j A := by
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W cv
  intro x hx
  have xh := (dj_region_l Z hw hh x).mpr hx
  exact h.hereditary_l Z hw ut card hd vk prior ((hh ⟨x, H.property.transitive_l Z xh⟩).mp xh)

theoremₛ miss_order_l {v} (vk : M.mem v.val κ)
    (next : D.IsHartogsNumber J ⟨δ, dj_core_ordinal_l Z δ hd.1⟩ v) :
    Dj_miss_order_d k ω v.val η A := by
  let y : D.Domain := ⟨η, dj_core_ordinal_l Z η h.height⟩
  have im := dj_core_inner_l Z ω
  have oy := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := y)).mpr h.height
  have ed : M.mem η δ := h.below_l Z hd
  have small := (next.2 y oy).mp ed
  have ve := h.height.transitive κ h.above v.val vk
  exact h.missing_code_l Z hw ut card (a := v) ve ve h.height (ut.symm ▸ h.image) card
    (dj_core_small_l Z hw (a := y) (d := v) small)

end Dj_lift_d

include hw h in
/-- 像中已含整个反例，故 j 在 η 上的值域共尾于 τ。
η 有可数共尾列时，将它逐点送过去便得到 τ 的可数共尾列。 -/
theoremₛ Dj_lift_d.wide_l {X} (cof : M.IsCofinalSubset X τ)
    (cover : ∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) (wide : Lr_wide_d ω τ) : Lr_wide_d ω η := by
  have m := h.toLr_map_d
  obtain_dep ⟨_, _, _, _, _, _, _, _, g, _⟩ := m.graph
  intro f fn
  have ef := fn.mono_target_l (m.trans η (m.src_l h.image))
  obtainₛ F, ff, comp := ⟪j ∘ f⟫ via (fn0_function_l k ef), g.1.1
  have out := (fn0_of_function_l k ff).retarget_l (C := τ) (by
    intro i y iy
    obtain_dep ⟨_, x, ix, xy⟩ := (comp i y).mp iy
    exact (m.mem_l Z hw xy h.image).mp (fn.bound_l ix).2)
  obtain_dep ⟨β, bt, bound⟩ := wide F out
  obtain_dep ⟨y, yx, by'⟩ := (cof.2.2 β).mp bt
  obtain_dep ⟨a, ay⟩ := cover y yx
  refine ⟨a, (m.mem_l Z hw ay h.image).mpr (cof.2.1 y yx), ?_⟩
  intro i x ix
  obtain ⟨iw, xe⟩ := fn.bound_l ix
  obtain_dep ⟨z, xz⟩ := m.value_l (m.trans η (m.src_l h.image) x xe)
  have zb := bound i z ((comp i z).mpr ⟨iw, x, ix, xz⟩)
  exact (m.mem_l Z hw xz ay).mpr ((cof.1.1.mem (cof.2.1 y yx)).transitive β by' z zb)

end YesMetaZFC.SetTheory.InnerModel
