import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerSuccessor

/-! # 良基分支在 δ 以下多出一个完整的 K 后继
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F R V : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
  (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η, dj_core_ordinal_l Z η g.height⟩ : K.Domain)
open FilterZF

namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A) (wk : M.mem ω κ)
  (pow : Dj_power_d k ω κ R) (ultra : Rel_ultra_d κ R V) (cut : Ra_cut_d U R V)
include hw od ot g agree wk pow ultra cut

/-- η、κ 的像和 η 的像严格递增，全部仍在 δ 以下。H(η) 的超幂正好给出最后一段。 -/
theoremₛ higher_l (hd : M.IsHartogsNumber I δ μ) (wf : Dj_power_wf_d k ω κ V) :
    ∃ (d t Y : K.Domain) (i : M.Domain), Dj_seed_ultra_d k ω κ V d.val ∧
      M.mem η d.val ∧ M.mem d.val t.val ∧ M.mem t.val δ ∧
      K.IsRegularCardinal J d ∧ K.IsStrongLimitCardinal J d ∧ K.IsHartogsNumber J t d ∧ H_d J t Y ∧
      Dj_piece_d k ω κ V E Y.val i ∧ Ed_trace_d I i κ R V ∧
      Dj_jump_d (Dj_piece_d k ω κ V) η t.val ∧ Dj_jump_d (Dj_piece_d k ω κ V) E Y.val ∧
      ∀ z, M.mem z t.val → ∃ x y, M.mem x η ∧ Rd_entry_d x y i ∧ M.mem z y := by
  obtain_dep ⟨b, T, i, s, _, part, ct, sm, et, trace⟩ :=
    g.self_embedding_l C hw od ot agree wk pow ultra cut hd wf
  let Y : K.Domain := ⟨T, ct⟩
  have strong : K.IsStrongLimitCardinal J v := by
    rcases g.cases with ⟨q, qk, _, _, _, _, _, _, _, x, cx, xq, miss⟩ | ⟨_, ⟨r, eq, sr⟩, _⟩
    · exact (miss (agree x cx (.inl (fun y yx => g.limit.1.transitive q.val qk y (xq y yx))))).elim
    · exact (show r = v from Subtype.ext eq) ▸ sr
  have reg := g.toDj_lift_d.regular_l Z hw g.square agree
  obtain ⟨next, _, hh, _⟩ := g.full_l C hw od ot agree
  obtain_dep ⟨d, t, db, rd, sd, jump, nd, hy, ad⟩ :=
    s.segment_l C hw (Y := Y) reg strong next hh et
  subst b
  have dt := (nd.2 d sd.1.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have im := dj_core_inner_l Z ω
  obtainₛ o, wo := ⟪ωₛ[K]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have ov : K.mem o v := Eq.mpr (congrArg (fun z => M.mem z κ) eq) wk
  have vi : K.IsInfiniteCardinal J o v := ⟨reg.isCardinal, ZF.exists_inclusionInjection W J
    (reg.isCardinal.1.transitive o ov)⟩
  have od' := sd.1.1.transitive v s.above o ov
  have di : K.IsInfiniteCardinal J o d := ⟨rd.isCardinal, ZF.exists_inclusionInjection W J
    (rd.isCardinal.1.transitive o od')⟩
  have ra := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo vi next
  have rt := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo di nd
  have inc : M.MemberSubset t.val T := fun x xt =>
    ZF.h_ordinal_l J W rt.isLimitOrdinal hy (α := ⟨x, t.property.transitive_l Z xt⟩) xt
  obtainₛ _, ty := ⟪t.val ↪ T⟫ using I via inc
  obtain_dep ⟨_, ym⟩ := sm
  have td := (hd.2 t.val ((KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp nd.1)).mpr
    (ZF.exists_compositionInjection Z I ty ym)
  refine ⟨d, t, Y, i, s, ad, dt, td, rd, sd, nd, hy, part, trace, jump, et, ?_⟩
  intro z zt
  obtain_dep ⟨x, y, xa, xy, zy⟩ := s.toDj_core_ultra_d.continuous_l C hw ra g.above jump zt
  have xe : M.mem x E := ZF.h_ordinal_l J W ra.isLimitOrdinal hh (α := ⟨x, dj_core_ordinal_l Z x (g.height.mem xa)⟩) xa
  obtain_dep ⟨_, _, _, _, _, _, map⟩ := part.2.2.elementary
  obtain_dep ⟨w, _, xw⟩ := map.1.1.2.2 x xe
  have same := (s.toDj_core_ultra_d.diagram_l C hw).unique_l C hw (y := w) ⟨E, T, i, part, xw⟩ xy
  exact ⟨x, y, xa, same ▸ xw, zy⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
