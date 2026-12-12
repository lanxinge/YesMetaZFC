import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCountable

/-! # 临界点处后继基数的正确性

把 K 中的幂集和后继基数一并拉回。小于后继的每个序数仍有 K 单射到临界点，
反向则用幂集的完整性与 Cantor 定理排除整个后继也有这样的单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ τ η B j A Q σ S : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

section
variable {d c P : D.Domain} (h : Dj_lift_d k ω μ d.val κ τ η B j A Φ)
local_alias "r" => (⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩ : D.Domain)
include h

private theorem Dj_lift_d.full_power_l (agree : Dj_agree_d k ω κ Q A)
    (pow : Dj_power_d k ω d.val P.val) (sp : Rd_entry_d S P.val j) :
    ∃ s : D.Domain, s.val = S ∧ D.IsPowerSetOf s r := by
  have m := h.toLr_map_d
  obtain_dep ⟨hs, low⟩ := h.toDj_hull_map_d.power_l C hw P.property pow sp
  refine ⟨⟨S, hs⟩, rfl, fun x => ⟨fun xs i ix => (low x.val xs).1 i.val ix, ?_⟩⟩
  intro sub
  have small := KP.kp_sub_image_l e (dj_core_full_l Z) sub
  have xa := agree x.val x.property (.inl small)
  obtain_dep ⟨y, xy⟩ := m.value_l (h.subLevel x.val xa)
  obtain_dep ⟨_, _, _, _, _, tr, src, dst, g, _⟩ := m.graph
  have yd := (g.subset_l Z hw m.trans tr src dst xy h.move).mp small
  exact (m.mem_l Z hw xy sp).mpr ((pow y).mpr ⟨yd, h.target x.val y xa xy⟩)

theorem Dj_lift_d.successor_l (agree : Dj_agree_d k ω κ Q A) (no : ¬ Im_measurable_d Z)
    {w : D.Domain} (wo : D.IsOmega w) (inf : D.IsInfiniteCardinal J w d)
    (next : D.IsHartogsNumber J c d) (pow : Dj_power_d k ω d.val P.val)
    (sc : Rd_entry_d σ c.val j) (sp : Rd_entry_d S P.val j) :
    ∃ t : D.Domain, t.val = σ ∧ D.IsHartogsNumber J t r := by
  have m := h.toLr_map_d
  have im := dj_core_inner_l Z ω
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next
  have lim := (m.limit_l Z hw sc).mpr ((KP.kp_limit_image_l l k e im.inj im.full).mp reg.isLimitOrdinal)
  let t : D.Domain := ⟨σ, dj_core_ordinal_l Z σ lim.1⟩
  have ot : D.IsOrdinal t := (KP.kp_ord_image_l l k e im.inj im.full).mpr lim.1
  refine ⟨t, rfl, ZF.hartogs_bound_l J W ot ?_ ?_⟩
  · intro a at'
    obtain_dep ⟨b, ab⟩ := m.value_l (m.trans σ (m.src_l sc) a.val at')
    have bc := (m.mem_l Z hw ab sc).mp at'
    let y : D.Domain := ⟨b, c.property.transitive_l Z bc⟩
    have small := dj_core_small_l Z hw ((next.2 y (next.1.mem bc)).mp bc)
    exact dj_small_core_l Z hw (a := a) (d := r) (h.pullSize κ d.val a.val b h.move ab small)
  · intro low
    have pd : D.IsPowerSetOf P d := fun x =>
      ⟨fun xp i ix => ((pow x.val).mp xp).1 i.val ix,
        fun sub => (pow x.val).mpr ⟨fun i ix => sub ⟨i, x.property.transitive_l Z ix⟩ ix, x.property⟩⟩
    obtain_dep ⟨f, bij⟩ := dj_core_gch_l C hw no w d P c wo inf pd next
    have pc := dj_core_small_l Z hw (a := P) (d := c) ⟨f, bij.1⟩
    obtain_dep ⟨s, eq, full⟩ := h.full_power_l C hw (P := P) agree pow sp
    have st := h.pullSize σ c.val s.val P.val sc (eq.symm ▸ sp) pc
    obtain_dep ⟨_, si⟩ := dj_small_core_l Z hw (a := s) (d := t) st
    obtain_dep ⟨_, ti⟩ := low
    have lt := ZF.cardinalLess_powerSet W J full
    exact lt.2 (ZF.equinumerous_of_cardinalLessOrEqual W J lt.1 (ZF.exists_compositionInjection W J si ti))

end

end YesMetaZFC.SetTheory.InnerModel
