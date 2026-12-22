import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyEmbedding

/-! # 代表函数的回拉与移位的后继步

若目标代表函数在旧移位的像内，其原像仍是定义在源临界点上的函数。
超幂复制恰把这个原像的等价类送到指定目标。交换方块保证新移位仍共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

include Z in
private theoremₛ Dj_succ_d.representative_l {b Y V b' Y' V' g y}
    (n : Dj_succ_d b Y V b' Y' V' g) (hy : M.mem y Y') :
    ∃ H, M.mem H Y ∧ Fn0_d b Y H ∧ ∀ p F, Dj_succ_rep_d b Y V Y' p F → Dj_real_rep_d p F H y := by
  obtain_dep ⟨_, _, _, _, _, _, _, raw, iso, _⟩ := n
  obtain_dep ⟨H, hG, rep⟩ := dj_real_rep_exists_l Z ((rp_model0_iff_l k).mp raw.2.2.2).map iso hy
  obtain ⟨hY, fn⟩ := (raw.2.2.1 H).mp hG
  refine ⟨H, hY, fn, ?_⟩
  rintro p F ⟨_, _, _, _, _, raw', iso'⟩
  obtain ⟨_, _, _, rfl, rfl, rfl⟩ := raw.unique_l k raw'
  obtain rfl := iso.graph_unique_l Z iso'
  exact rep

namespace Dj_shift_d
variable {γ a X U b Y V f a' X' U' b' Y' V' g h : M.Domain}

/-- 有界初等性足以反射代表函数的定义域。 -/
theoremₛ function_l {F H} (p : Dj_shift_d Z γ a X U b Y V f)
    (x : Dj_stage_d a X U) (y : Dj_stage_d b Y V)
    (ux : M.MemberSubset U X) (vy : M.MemberSubset V Y)
    (fh : Rd_entry_d F H f) (fn : Fn0_d b Y H) : Fn0_d a X F := by
  have j := (ra_fin_map_iff_l k).mp p.1
  obtain_dep ⟨_, _, lx⟩ := x.level
  obtain_dep ⟨_, _, ly⟩ := y.level
  have tx := ja_value_trans_l K₀ lx
  have ty := ja_value_trans_l K₀ ly
  obtain_dep ⟨c, R, sx⟩ := spred_exists_l I Z ⟨a, x.index⟩ ux
  obtain_dep ⟨d, S, sy⟩ := spred_exists_l I Z ⟨b, y.index⟩ vy
  have m := j.s0_l Z x.level (x.level.closed_l (ZF.models_kpi_l Z)) ty sx sy
  obtain_dep ⟨T, xt, tt, ft⟩ := ja_transitive_enclosure_l Z lx (j.inject.1.input_mem_of_pairMember fh)
  obtain_dep ⟨D, _, td⟩ := j.inject.1.2.2 T xt
  have short := fn.retarget_l (C := D) fun _ _ uv =>
    (rd_entry_transitive_l (j.transitive td tt) ((j.member fh td).mp ft) uv).2
  let η (a T F : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases T (fun _ => F)), fun _ => F⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read a T F : Formula.satisfies (η a T F) φ ↔ Fn0_d a T F := fn0_sat_l Z.1 ..
  have test := m.base_l I k sx sy tx ty (p := φ) (fn0_delta_l ..)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (η a T F) (η b D H) (Fin.cases p.2.2.1 (Fin.cases td (fun _ => fh)))
  exact ((read a T F).mp (test.mpr ((read b D H).mpr short))).mono_target_l (tx T xt)

/-- 为目标后继中的指定点给出一个旧层参数。任意覆盖该参数的移位都能提升。 -/
theoremₛ lift_l .. (sy : Dj_stage_d b Y V) (vy)
    (ny : Dj_succ_d b Y V b' Y' V' h) (qh : Dj_shift_d Z γ b Y V b' Y' V' h) (hy) :
    ∃ H, M.mem H Y ∧ ∀ a X U f a' X' U' g, Dj_stage_d a X U → M.MemberSubset U X →
      Dj_shift_d Z γ a X U b Y V f → (∃ F, Rd_entry_d F H f) → Dj_succ_d a X U a' X' U' g →
      ∃ q, Dj_shift_d Z γ a' X' U' b' Y' V' q ∧ ∃ x, Rd_entry_d x y q := by
  obtain_dep ⟨H, hy₀, hn, rep⟩ := ny.representative_l Z hy
  refine ⟨H, hy₀, ?_⟩
  rintro a X U f a' X' U' g sx ux p ⟨F, fh⟩ nx
  have fn := p.function_l Z sx sy ux vy fh hn
  have j := (ra_fin_map_iff_l k).mp p.1
  obtain_dep ⟨_, _, ly⟩ := sy.level
  obtain_dep ⟨c, R, mx⟩ := spred_exists_l I Z ⟨a, sx.index⟩ ux
  obtain_dep ⟨d, S, my⟩ := spred_exists_l I Z ⟨b, sy.index⟩ vy
  have cx : Dj_stage_model_d I X U c U R := ⟨⟨fun x hx => ⟨ux x hx, hx⟩, fun _ _ hx => hx⟩, mx⟩
  have cy : Dj_stage_model_d I Y V d V S := ⟨⟨fun x hx => ⟨vy x hx, hx⟩, fun _ _ hx => hx⟩, my⟩
  have m := j.s0_l Z sx.level (sx.level.closed_l (ZF.models_kpi_l Z)) (ja_value_trans_l K₀ ly) mx my
  obtain_dep ⟨sx', aa, fix, _, _, _, _, c', R', _, mx', _⟩ := dj_succ_stage_l Z sx nx
  obtain_dep ⟨sy', _, _, _, _, _, _, d', S', _, my', _⟩ := dj_succ_stage_l Z sy ny
  obtain_dep ⟨q, q₀, ab, square, code⟩ := Dj_succ_d.copy_l Z sx sy nx ny cx cy mx' my' m p.2.2.1
  obtain_dep ⟨_, _, lx'⟩ := sx'.level
  obtain_dep ⟨_, _, ly'⟩ := sy'.level
  have sub : M.MemberSubset γ a' := fun i hi => sx'.ordinal.transitive a aa i (p.2.2.2.1 i hi)
  refine ⟨q, ⟨(ra_fin_map_iff_l k).mpr (q₀.fin_map_l k mx' my' (ja_value_trans_l K₀ lx')
    (ja_value_trans_l K₀ ly')), ?_, ab, sub, qh.2.2.2.2.1, fun i hi =>
      square i i i i (p.2.2.2.2.2 i hi) (fix i (p.2.2.2.1 i hi)) (qh.2.2.2.2.2 i hi)⟩, ?_⟩
  · obtain_dep ⟨l, pl, leg⟩ := p.comp_l Z sx.level qh
    intro r hr
    obtain_dep ⟨u, w, uw, rw⟩ := pl.2.1 r hr
    have uX := pl.1.1.1.input_mem_of_pairMember uw
    obtain_dep ⟨v, vY, uv⟩ := j.inject.1.2.2 u uX
    obtain_dep ⟨w', _, vw⟩ := qh.1.1.1.2.2 v vY
    obtain rfl := pl.1.1.1.1.2 u w w' uw (leg u v w' uv vw)
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, ng, _⟩ := nx
    obtain_dep ⟨u', _, uu⟩ := ng.2.1 u uX
    exact ⟨u', w, square u v u' w uv uu vw, rw⟩
  · obtain_dep ⟨p₀, F₀, p₁, F₁, src, dst, _, eq⟩ := code
    obtain_dep ⟨_, _, G, _, _, raw, iso⟩ := src
    have fg := (raw.2.2.1 F).mpr ⟨j.inject.1.input_mem_of_pairMember fh, fn⟩
    have proj := ((rp_model0_iff_l k).mp raw.2.2.2).map.projection
    obtain_dep ⟨t, ht, ft⟩ := proj.2.2 F fg
    obtain_dep ⟨x, _, tx⟩ := iso.function.2.1 t ht
    exact ⟨x, (eq x y).mpr ⟨F, H, ⟨t, ft, tx⟩, fh, rep p₁ F₁ dst⟩⟩

end Dj_shift_d
end YesMetaZFC.SetTheory.InnerModel
