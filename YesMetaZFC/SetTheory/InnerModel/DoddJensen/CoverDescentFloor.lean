import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentRank

/-! # 反例壳排除整个后继基数以内的下降集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F N p L D V G H f : M.Domain}
  {Φ Ψ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
  (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ od⟩ : K.Domain)
local_alias "t" => (⟨τ, dj_core_ordinal_l Z τ ot⟩ : K.Domain)
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η, dj_core_ordinal_l Z η g.height⟩ : K.Domain)

namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A)
include hw od ot g agree

/-- 关系完整时，壳内出现的片段就是整个 H(η)，两端都是 K 的后继。 -/
theoremₛ full_l :
    K.IsHartogsNumber J a v ∧ K.IsHartogsNumber J t d ∧
      H_d J a ⟨E, g.smallPart⟩ ∧ H_d J t ⟨F, g.largePart⟩ := by
  rcases g.cases with ⟨b, bk, _, _, _, _, _, _, _, x, cx, xb, out⟩ | ⟨_, _, _, _, other⟩
  · exact (out (agree x cx (.inl (fun i ix => g.limit.1.transitive b.val bk i (xb i ix))))).elim
  rcases other with ⟨⟨x, cx, loc, out⟩, _⟩ | ⟨_, _, u, r, uk, _, nr, ⟨re, next, H, G, hh, hg, map, _⟩, _⟩
  · exact (out (agree x cx loc)).elim
  have gf : G.val = F := Z.1.eq_of_same_members _ _ fun x =>
    (dj_region_l Z hw hg x).trans (g.targetPart x).symm
  have he : H.val = E := g.toLr_map_d.inj_l (gf ▸ map) g.part
  have uv : u = v := Subtype.ext uk
  have ra : r = a := Subtype.ext re
  have eh : H = ⟨E, g.smallPart⟩ := Subtype.ext he
  have fg : G = ⟨F, g.largePart⟩ := Subtype.ext gf
  subst u r H G
  exact ⟨nr, next, hh, hg⟩

theoremₛ no_low_descent_l {α} (ae : M.mem α η) : ¬ Dj_descent_d k ω κ U α := by
  rintro ⟨Y, down, core⟩
  obtain ⟨_, _, he, _⟩ := g.full_l C hw od ot agree
  obtain_dep ⟨_, _, _, _, lim, _, _⟩ := g.slice
  have im := dj_core_inner_l Z ω
  have le := (g.toLr_map_d.limit_l Z hw g.image).mpr lim
  have la := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := a)).mpr le
  have m := g.toLr_map_d
  obtain_dep ⟨β, ab⟩ := m.value_l (g.trans η (m.src_l g.image) α ae)
  let b : K.Domain := ⟨α, dj_core_ordinal_l Z α (g.height.mem ae)⟩
  obtainₛ o, wo := ⟪ωₛ[K]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have we : M.mem ω η := ordinal_down_l k (hw.isOrdinal k) g.height (hw.subset_limitOrdinal k g.limit) g.above
  have oe : K.mem o a := Eq.mpr (congrArg (fun z => M.mem z η) eq) we
  obtainₛ R, prod := ⟪(v : K.Domain) ×ₖ b⟫ via l
  have bh := ZF.h_ordinal_l J W la he (α := b) ae
  have rh := ZF.h_product_limit_l W wo la oe he (A := v) g.critical bh prod
  refine down.impossible_l Z hw m g.move g.upper g.filter ab ?_
  intro f fy
  let z : K.Domain := ⟨f, core f fy⟩
  have fn := dj_function_read_l Z hw (a := v) (b := b) (h := z) (down.2 f fy).1
  exact g.subLevel f (g.subPart f (ZF.h_subsets_l J W la he rh z
    (fun p hp => (prod p).mpr ((fn0_of_function_l l fn).1 p hp))))

theoremₛ descent_floor_l {r} (wk : M.mem ω κ) (orr : M.IsOrdinal r.val)
    (desc : Dj_descent_d k ω κ U r.val) (first : ∀ b, M.mem b r.val → ¬ Dj_descent_d k ω κ U b) :
    M.mem η r.val ∧ K.IsCofinality J v r := by
  have cf := desc.cofinality_l Z hw g.toDj_lift_d g.filter g.square agree (a := r) orr first
  refine ⟨?_, cf⟩
  rcases KP.ordinal_trichotomy_l k g.height orr with eq | lt | gt
  · obtainₛ o, wo := ⟪ωₛ[K]⟫ via W
    have im := dj_core_inner_l Z ω
    have eo := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
    have ov : K.mem o v := Eq.mpr (congrArg (fun z => M.mem z κ) eo) wk
    have cv := cf.isCardinal
    have inf : K.IsInfiniteCardinal J o v := ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive o ov)⟩
    have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf (g.full_l C hw od ot agree).1
    have er : a = r := Subtype.ext eq
    have va := cf.eq (er ▸ reg)
    have ve : v = a := va.trans er.symm
    exact (KP.mem_irrefl_d l v (Eq.mpr (congrArg (K.mem v) ve) g.above)).elim
  · exact lt
  · exact (g.no_low_descent_l C hw od ot agree gt desc).elim

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
