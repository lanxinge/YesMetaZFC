import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerFront
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverClub

/-! # 最早完整测度迹已经容纳 K 的全部 κ 子集

先在 K 中凝聚每个子集。比较层的小传递部分含有凝聚参数和层号，
在其中重作相对构造后转回背景，就得到极限层在 κ 上的精确幂集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ ζ θ F P b B U V Y x : M.Domain}
open Ideal

theoremₛ rt_relative_layer_l (K : M.Models KPi) {H A T a X}
    (tr : M.TransitiveSet H) (ne : Nonempty {x // M.mem x H})
    (L : (rt_model_l H ne).Models KPi) (ah : M.mem A H) (ih : M.mem a H)
    (tc : Tc_d A T) (lev : Relative.Ja_value_d T a X) : M.mem X H := by
  let N := rt_model_l H ne
  let e : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := rt_model_full_l tr ne
  obtain_dep ⟨S, sc⟩ := KPi.tc_exists_l L ⟨A, ah⟩
  have eq : e S = T := tc_unique_l K.1 (sc.image_l L K e inj full) tc
  let i : N.Domain := ⟨a, ih⟩
  obtain_dep ⟨W, lw⟩ := Relative.ja_value_exists_l S L i
  have raw := Relative.ja_value_image_l e inj full lw
  have out := Eq.mp (congrArg (fun s => Relative.Ja_value_d s a W.val) eq) raw
  exact Relative.ja_value_unique_l T K out lev ▸ W.property

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_high_level_d.hereditary_l (inf : M.IsInfiniteCardinal I ω κ) (next : M.IsHartogsNumber I ζ κ)
    (zt : M.MemberSubset ζ θ) (regular : M.IsRegularCardinal I θ)
    (level : Dj_high_level_d k κ θ F b B U) (strict : Dj_strict_d k ω θ F b)
    (club : Oc_club_filter_d θ F) (mem : Hmem_d I ζ x) (cx : Dj_core_d k ω x) : M.mem x B := by
  obtain_dep ⟨r, A, T, a, X, rt, _, _, front, tc, at', layer, xx, ⟨_, inj⟩, _⟩ := cx.condense_l C hw inf next mem
  have ax : M.MemberSubset A X := fun s sa =>
    Relative.ja_seed_l T K layer s (tc.1 A tc.2.1 s sa)
  obtainₛ _, i := ⟪A ↪ X⟫ using I via ax
  have small := ZF.exists_compositionInjection Z I i inj
  obtain_dep ⟨H, part⟩ := ra_part_l Z κ B
  have ah := level.front_l C hw inf next zt regular strict part club rt front small
  let ne : Nonempty {x // M.mem x H} := ⟨⟨A, ah⟩⟩
  have st := level.iterable.stage_l Z
  have tb := KP.ordinal_mem_transitive_of_subset_l k next.1 st.ordinal zt
    (ja_value_trans_l K level.level) st.index
  have high := level.toRa_high_d
  have tr := part.trans_l C (ja_value_trans_l K level.level)
  have model := part.model_l C high next tb hw inf ne
  have xh := rt_relative_layer_l K tr ne model ah (part.ordinal_l C high next tb a at') tc layer
  exact ((part x).mp (tr X xh x xx)).1

theoremₛ Dj_low_level_d.core_l (inf) (next : M.IsHartogsNumber I θ κ)
    (level : Dj_low_level_d k κ θ F P b B U) (big : ¬ M.CardinalLessOrEqual I P κ)
    (club) (sub : M.MemberSubset x κ) (cx) : M.mem x P := by
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have mem := ZF.hmem_of_subset_l I Z (ZFC.hartogs_regular_l I C hw inf next).isLimitOrdinal
    inf.1.1.transitive sub ((next.2 κ inf.1.1).mpr self) self
  exact (level.subsets x).mpr ⟨sub, (level.high_l C).hereditary_l C hw inf next
    (fun _ h => h) (ZFC.hartogs_regular_l I C hw inf next) (level.bound_l C hw inf next big) club mem cx⟩

local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

theoremₛ Dj_cutoff_d.power_l {d} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (cut : Dj_cutoff_d k ω d.val U V b Y) (sub : M.MemberSubset x d.val) :
    M.mem x Y ↔ Dj_core_d k ω x := by
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J d
  obtain_dep ⟨P, F, a, B, A, club, level, big, read⟩ := cut.club_l C hw wk card next
  have im := dj_core_inner_l Z ω
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun z => M.mem z d.val) eq) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  constructor
  · exact fun xy => P.property.transitive_l Z ((read x).mpr ⟨sub, xy⟩)
  · intro cx
    let y : D.Domain := ⟨x, cx⟩
    have yd : D.MemberSubset y d := fun i hi => sub i.val hi
    have yp := level.core_l (dj_core_zfc_l C hw) wo inf next big club yd (dj_core_internal_l Z hw wo y)
    exact ((read x).mp yp).2

end YesMetaZFC.SetTheory.InnerModel
