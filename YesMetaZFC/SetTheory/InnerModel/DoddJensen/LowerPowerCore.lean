import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerMouse

/-! # 低部幂集在 K 中的绝对性

可迭代见证只需保留一个序数界及其子集，故可以换成生成鼠模型。
其编码属于核心模型，绝对性定理可以逐个转移这类见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_lower_power_d / dj_lower_power_m (κ P) in M using k :=
  ⟪∀ x, x ∈ P ↔ x ⊆ κ ∧ Dj_lower_d(x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω

theorem dj_lower_power_l (κ : M.Domain) : ∃ P, Dj_lower_power_d k κ P := by
  let φ : UnarySchema 0 := ⟨closedₛ dj_lower_m .newest⟩
  obtain_dep ⟨T, power⟩ := ZF.exists_powerSet Z κ
  obtain_dep ⟨P, sep⟩ := ZF.separation_exists_d Z φ ⟨Fin.elim0, fun _ => κ⟩ T
  exact ⟨P, fun x => (sep x).trans (and_congr (power x) (by exact readₛ dj_lower_sat_l k ..))⟩

variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theorem dj_lower_power_core_l {d P : D.Domain} (od : D.IsOrdinal d)
    (power : Dj_lower_power_d l d P) : Dj_lower_power_d k d.val P.val := by
  have im := dj_core_inner_l Z ω
  have ok := (KP.kp_ord_image_l l k e im.inj im.full).mp od
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have wo' : M.IsOmega w.val := eq.symm ▸ hw
  intro x
  constructor
  · intro xp
    let y : D.Domain := ⟨x, P.property.transitive_l Z xp⟩
    obtain ⟨yd, low⟩ := (power y).mp xp
    have sub : M.MemberSubset x d.val := KP.kp_sub_image_l e im.full yd
    refine ⟨sub, (dj_lower_ordinal_subset_iff_l Z wo' ok sub).mpr ?_⟩
    rcases (dj_lower_ordinal_subset_iff_l W wo od yd).mp low with ⟨a, Y, ha, xy⟩ | ⟨m, H, U, mouse, dm, xh⟩
    · have lev := ha.2.image_l e im.inj im.full
      have oa := (KP.kp_ord_image_l l k e im.inj im.full).mp ha.1
      exact .inl ⟨_, _, ⟨oa, lev⟩, xy⟩
    · have base := (im.dj_mouse1_l W Z wo wo').mp mouse
      exact .inr ⟨_, _, _, base, dm, xh⟩
  · rintro ⟨sub, low⟩
    have cx := dj_core_of_single_l Z (dj_lower_ordinal_subset_construct_l Z hw ok sub low)
    let y : D.Domain := ⟨x, cx⟩
    have yd : D.MemberSubset y d := fun i hi => sub i.val hi
    refine (power y).mpr ⟨yd, (dj_lower_ordinal_subset_iff_l W wo od yd).mpr ?_⟩
    rcases (dj_lower_ordinal_subset_iff_l Z hw ok sub).mp low with ⟨a, Y, ha, xy⟩ | ⟨m, H, U, mouse, dm, xh⟩
    · let v : D.Domain := ⟨a, dj_core_ordinal_l Z a ha.1⟩
      obtain_dep ⟨A, lev⟩ := jh_value_exists_l (ZF.models_kpi_l W) v
      have image := lev.image_l e im.inj im.full
      have ay : A.val = Y := jh_value_unique_l (ZF.models_kpi_l Z) image ha.2
      exact .inl ⟨v, A, ⟨(KP.kp_ord_image_l l k e im.inj im.full).mpr ha.1, lev⟩,
        show M.mem x A.val from ay.symm ▸ xy⟩
    · obtain_dep ⟨s, code⟩ := pc_triple_exists_l k m H U
      have cs : Dj_mouse_code_d k ω s := ⟨m, H, U, code, mouse⟩
      obtain ⟨cm, ch, cu⟩ := Dj_mouse_construct_d.coordinates_l Z code
      let m' : D.Domain := ⟨m, dj_core_of_single_l Z (.inr ⟨s, cs, cm⟩)⟩
      let H' : D.Domain := ⟨H, dj_core_of_single_l Z (.inr ⟨s, cs, ch⟩)⟩
      let U' : D.Domain := ⟨U, dj_core_of_single_l Z (.inr ⟨s, cs, cu⟩)⟩
      have h : Dj_mouse1_d k w.val m H U := eq.symm ▸ mouse
      have base := (im.dj_mouse1_l W Z (d := m') (x := H') (u := U') wo wo').mpr h
      exact .inr ⟨m', H', U', base, dm, xh⟩

end YesMetaZFC.SetTheory.InnerModel
