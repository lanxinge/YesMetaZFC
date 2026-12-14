import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRegion

/-! # 在背景中读出核心模型内部的凝聚见证

取 K 内部的传递闭包和壳，生成界与层号取 K 中的后继作为上界。
得到的初段相对于背景的全部短鼠模型也是初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω x : M.Domain} (C : M.Models ZFC)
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

omit hw in
theoremₛ dj_mouse_core_l {Z : M.Models ZF} {ω s : M.Domain}
    (m : Dj_mouse_code_d (ZF.modelsKP Z) ω s) : Dj_core_d (ZF.modelsKP Z) ω s :=
  dj_core_of_single_l Z (.inr ⟨s, m, dj_mouse_construct_self_l Z s⟩)

theoremₛ dj_core_front_l {o r A} (ho : D.IsOmega o) (f : Dj_front_d l o r A) :
    Dj_front_d k ω r.val A.val := by
  have im := dj_core_inner_l Z ω
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have read (s : D.Domain) := im.dj_short_l W Z (s := s) (θ := r) ho wo
  suffices Dj_front_d k o.val r.val A.val from Eq.mp (congrArg (fun z => Dj_front_d k z r.val A.val) eq) this
  intro t ta
  let v : D.Domain := ⟨t, A.property.transitive_l Z ta⟩
  obtain ⟨hv, prior⟩ := f v ta
  refine ⟨(read v).mp hv, ?_⟩
  intro s hs lt
  let u : D.Domain := ⟨s, dj_mouse_core_l (Z := Z) (eq ▸ hs.mouse_l)⟩
  have hu := (read u).mpr hs
  exact prior u hu ((im.dj_lt_l W Z C ho wo hu.mouse_l hv.mouse_l).mpr lt)

theoremₛ Dj_hered_d.condense_l {v d} (wv : M.mem ω v.val) (cv : D.IsCardinal J v)
    (next : D.IsHartogsNumber J d v) (hx : Dj_hered_d k ω d.val x) :
    ∃ r A T a Y, M.mem r d.val ∧ M.IsLimitOrdinal r ∧ M.mem ω r ∧ Dj_front_d k ω r A ∧
      Tc_d A T ∧ M.mem a d.val ∧ Relative.Ja_value_d T a Y ∧ M.mem x Y ∧
      Dj_small_d k ω v.val Y ∧ ∀ s, M.mem s A → Dj_hered_d k ω d.val s := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have wv' : D.mem o v := Eq.mpr (congrArg (fun z => M.mem z v.val) eq) wv
  have inf : D.IsInfiniteCardinal J o v := ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive o wv')⟩
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  have read := dj_region_l Z hw hh
  have xh := (read x).mpr hx
  let y : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
  obtain_dep ⟨r, A, T, a, Y, rd, lim, wr, front, tc, ad, ly, xy, size, low⟩ :=
    (dj_core_internal_l Z hw ho y).condense_l (dj_core_zfc_l C hw) ho inf next ((hh y).mp xh)
  have layer := Relative.ja_value_image_l e im.inj im.full ly
  have raw := tc.image_l (ZF.models_kpi_l W) K e im.inj im.full
  have res := dj_core_front_l C hw ho front
  have small := dj_core_small_l Z hw (a := Y) (d := v) size
  exact ⟨r.val, A.val, T.val, a.val, Y.val, rd, (KP.kp_limit_image_l l k e im.inj im.full).mp lim,
    Eq.mp (congrArg (fun z => M.mem z r.val) eq) wr, res, raw, ad, layer, xy, small, fun s sa =>
      (read s).mp ((hh ⟨s, A.property.transitive_l Z sa⟩).mpr (low _ sa))⟩

/-- 生成界在 v 以下的鼠模型甚至属于 K 自己计算的 H(v)。 -/
theoremₛ Dj_short_d.hered_l .. (wv cv)
    (m : Dj_short_d k ω v.val x) : Dj_hered_d k ω v.val x := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have ov : D.mem o v := Eq.mpr (congrArg (fun z => M.mem z v.val) eq) wv
  have lim := ZF.infiniteCardinal_isLimitOrdinal W J ho (ZF.omega_cardinal_l J W ho)
    ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive o ov)⟩
  let y : D.Domain := ⟨x, dj_mouse_core_l (Z := Z) m.mouse_l⟩
  have g : Dj_short_d k o.val v.val x := eq.symm ▸ m
  have small := (im.dj_short_l W Z (s := y) (θ := v) ho wo).mpr g
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W cv
  exact (dj_region_l Z hw hh x).mp (small.small_l (dj_core_zfc_l C hw) ho lim ov hh)

theoremₛ dj_bounded_hered_l {v d} {Q}
    (wd : M.mem ω d.val) (cd : D.IsCardinal J d) (vd : D.mem v d)
    (sq : M.IsCartesianProduct I Q v.val v.val)
    (cx : Dj_core_d k ω x) (loc : M.MemberSubset x v.val ∨ M.MemberSubset x Q) :
    Dj_hered_d k ω d.val x := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have od : D.mem o d := Eq.mpr (congrArg (fun z => M.mem z d.val) eq) wd
  have lim := ZF.infiniteCardinal_isLimitOrdinal W J ho (ZF.omega_cardinal_l J W ho)
    (show D.IsInfiniteCardinal J o d from ⟨cd, ZF.exists_inclusionInjection W J (cd.1.transitive _ od)⟩)
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W cd
  have vh := ZF.h_ordinal_l J W lim hh vd
  let y : D.Domain := ⟨x, cx⟩
  apply (dj_region_l Z hw hh x).mp
  rcases loc with xv | xq
  · exact ZF.h_subsets_l J W lim hh vh y fun i hi => xv i.val hi
  obtainₛ P, prod := ⟪v ×ₖ v⟫ via l
  have raw := image_product_l (hEM := l.1) (hPM := KP.exists_pair l) (hEN := Z.1) (hPN := KP.exists_pair k)
    e im.inj im.full prod
  have same := Z.1.eq_of_same_members Q P.val fun i => (sq i).trans (raw i).symm
  have ph := ZF.h_product_limit_l W ho lim od hh vh vh prod
  exact ZF.h_subsets_l J W lim hh ph y fun i hi => Eq.mp (congrArg (M.mem i.val) same) (xq i.val hi)

end YesMetaZFC.SetTheory.InnerModel
