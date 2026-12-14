import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSelfEmbedding

/-! # 临界点的像与后继遗传片段的像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y j T W' q V x y z b : M.Domain} (C : M.Models ZFC)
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


variable (p : M.Models KP) in
private set_predicate Dj_segment_d / dj_segment_m (κ η E) in M using (kp_pair_l p), p.1 :=
  ⟪Formula.satisfies_isRegularCardinal_iff(κ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(κ) ∧
    Hartogs_d(η,κ) ∧ H_d(η,E)⟫

namespace Dj_seed_ultra_d
variable (s : Dj_seed_ultra_d k ω κ V b)
local_alias "v" => (⟨κ, s.index⟩ : D.Domain)
include s

theoremₛ segment_l {a E Y}
    (reg : D.IsRegularCardinal J v) (strong : D.IsStrongLimitCardinal J v)
    (next : D.IsHartogsNumber J a v) (hh : H_d J a E)
    (image : Dj_jump_d (Dj_piece_d k ω κ V) E.val Y.val) :
    ∃ d t : D.Domain, d.val = b ∧ D.IsRegularCardinal J d ∧ D.IsStrongLimitCardinal J d ∧
      Dj_jump_d (Dj_piece_d k ω κ V) a.val t.val ∧ D.IsHartogsNumber J t d ∧ H_d J t Y ∧ D.mem a d := by
  have map := (s.toDj_core_ultra_d.diagram_l C hw).self_l C hw
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  obtain_dep ⟨d, kd⟩ := map.total v
  obtain_dep ⟨t, at'⟩ := map.total a
  have eq := (s.toDj_core_ultra_d.diagram_l C hw).unique_l C hw kd s.move
  let φ : Formula 1 3 := dj_segment_m .newest (.bound 1) (.bound 2)
  let ρ (x y z : D.Domain) : Env D 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)), fun _ => x⟩
  have read x y z : Formula.satisfies (ρ x y z) φ ↔ Dj_segment_d l x y z := dj_segment_sat_l l ..
  have law := map.elementary_l W wo φ (by simp -implicitDefEqProofs [φ]) (ρ v a E) (ρ d t Y)
    (Fin.cases kd (Fin.cases at' (fun _ => image)))
  obtain ⟨rd, sd, nd, hy⟩ := (read d t Y).mp (law.mp ((read v a E).mpr ⟨reg, strong, next, hh⟩))
  refine ⟨d, t, eq, rd, sd, at', nd, hy, ?_⟩
  have vd : D.mem v d := Eq.mpr (congrArg (M.mem κ) eq) s.above
  obtainₛ P, pow := ⟪𝒫(v)⟫ via W
  obtain_dep ⟨r, rd, _, pr⟩ := ZF.ordinal_small_bound_l J W sd.1.1 (sd.2 v vd P pow)
  rcases KP.ordinal_trichotomy_l l next.1 (sd.1.1.mem rd) with eq | lt | gt
  · exact eq.symm ▸ rd
  · exact sd.1.1.transitive r rd a lt
  · obtain_dep ⟨_, rv⟩ := (next.2 r (sd.1.1.mem rd)).mp gt
    have cant := ZF.cardinalLess_powerSet W J pow
    exact (cant.2 (ZF.equinumerous_of_cardinalLessOrEqual W J cant.1
      (ZF.exists_compositionInjection W J pr rv))).elim

end Dj_seed_ultra_d

/-- 任一较大的 K 正则基数的常值像由原基数的逐点像共尾。 -/
theoremₛ Dj_core_ultra_d.continuous_l (u : Dj_core_ultra_d k ω κ V)
    {a} (reg : D.IsRegularCardinal J a) (ka : M.mem κ a.val)
    (jump : Dj_jump_d (Dj_piece_d k ω κ V) a.val b) {z} (zb : M.mem z b) :
    ∃ x y, M.mem x a.val ∧ Dj_jump_d (Dj_piece_d k ω κ V) x y ∧ M.mem z y := by
  obtain_dep ⟨X, Y, j, part, ab⟩ := jump
  obtain_dep ⟨_, _, ultra⟩ := u.measure
  obtain_dep ⟨_, _, r⟩ := part.2.2.rows_l Z ultra.base
  obtain_dep ⟨f, cf, fn, fz⟩ := r.below_l Z hw u.index part.1 part.2.1 part.2.2.trans ultra.proper ab zb
  let v : D.Domain := ⟨κ, u.index⟩
  have sub : D.MemberSubset v v := fun _ h => h
  have index := dj_function_read_l Z hw (a := v) (b := a) (h := ⟨f, cf⟩) fn
  obtain_dep ⟨x, xa, small⟩ := ZF.ord_range_bound_l J W reg (μ := v) ka
    (ZF.exists_inclusionInjection W J sub) index
  have im := dj_core_inner_l Z ω
  have small' := KP.kp_function_from_to_image_l l k e im.inj im.full small
  have xx := part.2.1 a.val ((r.constant _ _).mp ab).1 x.val xa
  obtain_dep ⟨_, _, _, _, _, _, map⟩ := part.2.2.elementary
  obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x.val xx
  obtain_dep ⟨_, g, val, gy⟩ := (r.constant _ _).mp xy
  refine ⟨x.val, y, xa, ⟨X, Y, j, part, xy⟩, (r.member fz gy).mpr ⟨κ, ultra.base.top, ?_⟩⟩
  intro i ik
  obtain_dep ⟨t, tx, it⟩ := small'.2.2 i ik
  exact ⟨t, part.2.1 x.val xx t tx, x.val, xx, it, val i ik, tx⟩

end YesMetaZFC.SetTheory.InnerModel
