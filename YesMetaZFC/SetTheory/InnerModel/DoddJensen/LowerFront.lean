import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerFrontRow

/-! # 在低部比较层内恢复整个有界生成初段

以最小遗漏点的规范数据为参数。所有正向见证收集到一层，再在该层
借助谓词迹作有界分离。所得初段本身也进入小传递部分。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ζ θ r F b B U A s z H : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ) (next : M.IsHartogsNumber I ζ κ)
  (zt : M.MemberSubset ζ θ) (regular : M.IsRegularCardinal I θ)
  (level : Dj_high_level_d k κ θ F b B U) (strict : Dj_strict_d k ω θ F b)
  (part : Ra_part_d k κ B H) (club : Oc_club_filter_d θ F) (rt : M.mem r ζ)
include hw inf next zt regular level strict part club rt

theoremₛ Dj_high_level_d.short_l (short : Dj_short_d k ω r s) :
    M.mem s H ∧ ∃ v, M.mem v B ∧ Dj_mouse_key_d k ω θ F s v := by
  obtain_dep ⟨T, hh⟩ := ZF.h_exists_l I Z (next.isCardinal Z I)
  have lim := (ZFC.hartogs_regular_l I C hw inf next).isLimitOrdinal
  have wt := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have high := short.mono_l (next.1.transitive r rt)
  exact level.mouse_l C hw inf next zt strict part regular club ((hh s).mp (high.small_l C hw lim wt hh)) high.mouse_l

private theoremₛ dj_front_key_l (front : Dj_front_d k ω r A) :
    ∃ z, M.mem z B ∧ ((∀ i, ¬ M.mem i z) ∨ Dj_key_tuple_d k ω z) ∧
      ∀ s, Dj_short_d k ω r s → ∀ v, Dj_mouse_key_d k ω θ F s v →
        (M.mem s A ↔ (∀ i, ¬ M.mem i z) ∨ Dj_tuple_lt_d v z) := by
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have wt := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have stage : Dj_compare_stage_d k ω θ F := ⟨zt ω wt, regular, club⟩
  obtain_dep ⟨T, hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtain_dep ⟨S, basis⟩ := dj_basis_l C hw reg.isLimitOrdinal wt hh
  have all s (h : Dj_short_d k ω r s) : M.mem s S :=
    (basis s).mpr (h.mono_l (next.1.transitive r rt))
  obtain_dep ⟨t, hit, cut⟩ := front.index_l C hw (fun s hs => all s (front s hs).1)
    (fun s hs => ((basis s).mp hs).mouse_l)
  rcases hit with ts | rfl
  · have t' := (basis t).mp ts
    obtain_dep ⟨_, z, zb, tz⟩ := level.mouse_l C hw inf next zt strict part regular club
      ((hh t).mp (t'.small_l C hw reg.isLimitOrdinal wt hh)) t'.mouse_l
    have notEmpty : ¬ ∀ i, ¬ M.mem i z := by
      obtain_dep ⟨_, _, _, ⟨u, _, x, _, _, _, tag⟩, _⟩ := tz.tuple_l
      exact fun empty => empty x ((tag x).mpr (.inl rfl))
    refine ⟨z, zb, .inr tz.tuple_l, ?_⟩
    intro s short v sv
    have cmp := dj_mouse_lt_iff_l Z stage tz sv
    constructor
    · intro sa
      have no := ((cut s).mp sa).2.2.resolve_left (fun eq => KP.mem_irrefl_d k S (eq ▸ ts))
      rcases dj_tuple_compare_l Z hw sv.tuple_l tz.tuple_l with eq | lt | gt
      · exact (no (.inl (tz.injective_l Z hw (eq ▸ sv)))).elim
      · exact .inr lt
      · exact (no (.inr (cmp.mpr gt))).elim
    · intro low
      have vz := low.resolve_left notEmpty
      refine (cut s).mpr ⟨all s short, short, .inr ?_⟩
      rintro (rfl | lt)
      · exact Dj_tuple_lt_d.irrefl_l k (sv.unique_l Z tz ▸ vz)
      · exact (vz.trans_l Z tz.tuple_l sv.tuple_l (cmp.mp lt)).irrefl_l k
  · obtain_dep ⟨o, zero, ow⟩ := hw.1.1
    have tb := (level.iterable.stage_l Z).index
    have tr := ja_value_trans_l K level.level
    refine ⟨o, tr ω (tr θ tb ω (zt ω wt)) o ow, .inl zero, ?_⟩
    exact fun s short _ _ => iff_of_true ((cut s).mpr ⟨all s short, short, .inl rfl⟩) (.inl zero)

theoremₛ Dj_high_level_d.front_l (front) (small : M.CardinalLessOrEqual I A κ) :
    M.mem A H := by
  have wt := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have stage : Dj_compare_stage_d k ω θ F := ⟨zt ω wt, regular, club⟩
  have tb := (level.iterable.stage_l Z).index
  have tr := ja_value_trans_l K level.level
  have high := level.toRa_high_d
  have key s := level.short_l C hw inf next zt regular strict part club (s := s) rt
  obtain_dep ⟨z, zb, bound, read⟩ := dj_front_key_l C hw inf next zt regular level strict part club rt front
  let η : Env M 5 := ⟨fun i => [ω, θ, r, F, z].get i, fun _ => B⟩
  let φ : BinarySchema 5 := ⟨closedₛ (dj_front_row_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest)⟩
  have sat s E : φ.denote η s E ↔ Dj_front_row_d k ω θ r F z s E := readₛ dj_front_row_sat_l k ..
  obtain_dep ⟨T, tB, tt, cover⟩ := high.collect_l C inf.1.1 small φ η (by
    intro s sa
    have short := (front s sa).1
    obtain_dep ⟨sh, v, _, sv⟩ := key s short
    obtain_dep ⟨E, eb, row⟩ := sv.row_l C hw inf next zt level strict rt zb
      ((part s).mp sh).1 short ((read s short v sv).mp sa)
    exact ⟨E, eb, (sat s E).mpr row⟩)
  obtain_dep ⟨G, cut⟩ := ra_cut_exists_l k F T
  have gb := (ja_value_closed_l K level.limit.1 level.level).2 T tB G cut
  let ξ : Env M 6 := ⟨Fin.cases ω (Fin.cases θ (Fin.cases r (Fin.cases G (Fin.cases z (fun _ => T))))),
    fun _ => B⟩
  let ψ : Delta0UnarySchema 6 := {
    code := closedₛ Formula.existsMem (.bound 6) (dj_front_row_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (dj_front_row_delta_l ..) }
  obtain_dep ⟨L, lb, sep⟩ := ja_separation_l Z level.limit.1 level.level tB ψ ξ
    (Fin.cases (tr θ tb ω (zt ω wt)) (Fin.cases tb (Fin.cases (tr θ tb r (zt r rt)) (Fin.cases gb (Fin.cases zb (fun _ => tB))))))
  have same E (et : M.mem E T) x (xe : M.mem x E) : M.mem x F ↔ M.mem x G :=
    ⟨cut.2 x (tt E et x xe), fun hx => (cut.1 x hx).2⟩
  have test s : M.mem s L ↔ M.mem s T ∧ ∃ E, M.mem E T ∧ Dj_front_row_d k ω θ r G z s E := by
    simp only [sep, ψ, schema_read, Formula.satisfies_existsMem_iff, dj_front_row_sat_l k]
    rfl
  have eq : L = A := by
    apply Z.1.eq_of_same_members
    intro s
    refine (test s).trans ⟨?_, ?_⟩
    · rintro ⟨_, E, et, row⟩
      have row' := row.congr_l C (fun i hi => (same E et i hi).symm)
      obtain ⟨short, low⟩ := row'.read_l C hw level stage (next.1.mem rt) (zt r rt)
        (tr E (tr T tB E et)) bound
      obtain_dep ⟨_, v, _, sv⟩ := key s short
      exact (read s short v sv).mpr (low v sv)
    · intro sa
      obtain_dep ⟨E, et, h⟩ := cover s sa
      have row := (sat s E).mp h
      exact ⟨tt E et s row.2.1, E, et, row.congr_l C (same E et)⟩
  have zb' := KP.ordinal_mem_transitive_of_subset_l k next.1 regular.isCardinal.1 zt tr tb
  exact part.family_l C hw inf high next zb' (eq ▸ lb) small (fun s hs => (key s (front s hs).1).1)

end YesMetaZFC.SetTheory.InnerModel
