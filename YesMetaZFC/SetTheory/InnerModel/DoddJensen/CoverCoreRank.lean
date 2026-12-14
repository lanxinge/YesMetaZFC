import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCorePower

/-! # 任意 K 集合的超幂良基性归结到序数超幂
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U R c G p B S V : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw
open FilterZF

theoremₛ Dj_core_d.rank_map_l (cx : Dj_core_d k ω X) :
    ∃ α r, M.IsOrdinal α ∧ Dj_core_d k ω r ∧ Fn0_d X α r ∧
      ∀ x y i j, Rd_entry_d x i r → Rd_entry_d y j r → M.mem x y → M.mem i j := by
  let a : D.Domain := ⟨X, cx⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l J W a
  obtain_dep ⟨b, f, ob, fn, _, rank⟩ := ZF.rk_image_l J W tc.1
  obtainₛ r, res := ⟪f ↾ a⟫ using J via W
  have fr := res.isSetFunctionFromTo fn (tc.1 a tc.2.1)
  have raw := KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full fr
  refine ⟨b.val, r.val, (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ob, r.property,
    fn0_of_function_l k raw, fun x y i j xi yj xy => ?_⟩
  have lift {x i} (xi : Rd_entry_d x i r.val) :
      ∃ u v : D.Domain, u.val = x ∧ v.val = i ∧ Rk_d J u v := by
    let u : D.Domain := ⟨x, cx.transitive_l Z (raw.input_mem_of_pairMember xi)⟩
    obtain_dep ⟨v, _, uv⟩ := fr.2.2 u (raw.input_mem_of_pairMember xi)
    have vi := raw.1.2 x v.val i (KP.kp_edge_image_l l k Subtype.val im.inj im.full uv) xi
    exact ⟨u, v, rfl, vi, ((rank u v).mp ((res.2 u v).mp uv).2).2⟩
  obtain_dep ⟨u, s, rfl, rfl, rs⟩ := lift xi
  obtain_dep ⟨v, t, rfl, rfl, rt⟩ := lift yj
  exact ZF.rk_member_l J W rs rt xy

private set_predicate Dj_rank_row_d / dj_rank_row_m (κ X α r p Y h) in M :=
  ⟪∃ x ∈ Y, ∃ f, rd_entry0_sat_l(f,x,p) ∧ Cp0_d(κ,X,α,f,r,h)⟫

/-- 商关系若有非空无极小元子集，取其中全部代表与秩图的复合。 -/
theoremₛ Dj_core_power_d.descent_l {u} (ok : M.IsOrdinal κ) (cx)
    (src : Smem_d I u X R) (ul : Dj_core_power_d k ω κ X V R c G p B S)
    (vu : M.MemberSubset V U) (bad : ¬ Wf_rel_d B S) :
    ∃ α, M.IsOrdinal α ∧ Dj_descent_d k ω κ U α := by
  have fail : ∃ Y, M.MemberSubset Y B ∧ (∃ x, M.mem x Y) ∧
      ∀ x, M.mem x Y → ∃ y, M.mem y Y ∧ Rd_entry_d y x S := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro Y sub ne
    exact Classical.byContradiction fun none => no ⟨Y, sub, ne, fun x xy => Classical.byContradiction
      fun miss => none ⟨x, xy, fun y yy yx => miss ⟨y, yy, yx⟩⟩⟩
  obtain_dep ⟨Y, sub, ⟨x, xy⟩, down⟩ := fail
  obtain_dep ⟨α, r, oa, cr, fr, mono⟩ := cx.rank_map_l Z hw
  have ck := dj_core_ordinal_l Z (ω := ω) κ ok
  have ca := dj_core_ordinal_l Z (ω := ω) α oa
  obtain_dep ⟨P, _, space⟩ := dj_function_space_l Z hw ck ca
  obtainₛ A, sep := ⟪h ∈ P | Dj_rank_row_d(κ, X, α, r, p, Y, h)⟫
  have read h := (sep h).trans (and_congr (space h) Iff.rfl)
  have fn {f x} (fx : Rd_entry_d f x p) := (ul.1 f).mp (ul.2.map.projection.input_mem_of_pairMember fx)
  have row y (yy : M.mem y Y) : ∃ f h, Rd_entry_d f y p ∧ M.mem h A ∧ Cp0_d κ X α f r h := by
    obtain_dep ⟨f, fy⟩ := (ul.2.map.range y).mp (sub y yy)
    obtain_dep ⟨h, ch, comp⟩ := ck.comp_l Z hw cx ca (fn fy).1 cr (fn fy).2 fr
    exact ⟨f, h, fy, (read h).mpr ⟨⟨ch, comp.1⟩, y, yy, f, fy, comp⟩, comp⟩
  obtain_dep ⟨_, h, _, ha, _⟩ := row x xy
  refine ⟨α, oa, A, ⟨⟨h, ha, trivial⟩, fun t ta => ?_⟩, fun z za => ((read z).mp za).1.1⟩
  obtain_dep ⟨_, y, yy, g, gy, tg⟩ := (read t).mp ta
  obtain_dep ⟨z, zy, edge⟩ := down y yy
  obtain_dep ⟨f, w, fz, wa, wf⟩ := row z zy
  obtain_dep ⟨Q, qv, point⟩ := (ul.2.relation f g z y fz gy).mp edge
  refine ⟨tg.1, w, wa, Q, vu Q qv, fun i iq => ?_⟩
  obtain_dep ⟨x, xx, y, yx, ix, iy, xy⟩ := point i iq
  obtain_dep ⟨a, aa, xa⟩ := fr.2.1 x xx
  obtain_dep ⟨b, ba, yb⟩ := fr.2.1 y yx
  exact ⟨a, aa, b, ba, (wf.entry_l (fn fz).2 fr).mpr ⟨x, ix, xa⟩,
    (tg.entry_l (fn gy).2 fr).mpr ⟨y, iy, yb⟩, mono x y a b xa yb ((src.2 x y).mp xy).2.2⟩

end YesMetaZFC.SetTheory.InnerModel
