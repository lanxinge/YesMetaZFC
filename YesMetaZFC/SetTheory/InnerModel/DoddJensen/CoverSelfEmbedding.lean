import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerDefinition
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerEquality
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerCritical
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerAlternative

/-! # 良基分支给出 K 的非平凡共尾初等自嵌入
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

/-- 良基相对超幂的常值箭头以 κ 为临界点，在种子 κ 上导出 V。 -/
structure Dj_seed_ultra_d (p : M.Models KP) (ω κ V b : M.Domain) : Prop
    extends Dj_core_ultra_d p ω κ V where
  ordinal : M.IsOrdinal κ
  fixed : ∀ x, M.mem x κ → Dj_jump_d (Dj_piece_d p ω κ V) x x
  move : Dj_jump_d (Dj_piece_d p ω κ V) κ b
  above : M.mem κ b
  derived : ∀ {x y}, M.MemberSubset x κ → Dj_jump_d (Dj_piece_d p ω κ V) x y → (M.mem x V ↔ M.mem κ y)

namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A) (wk : M.mem ω κ)
  (pow : Dj_power_d k ω κ R) (ultra : Rel_ultra_d κ R V) (cut : Ra_cut_d U R V)
include hw od ot g agree wk pow ultra cut

theoremₛ self_embedding_l (hd : M.IsHartogsNumber I δ μ) (wf : Dj_power_wf_d k ω κ V) :
    ∃ b Y i, Dj_seed_ultra_d k ω κ V b ∧ M.mem b δ ∧
      Dj_piece_d k ω κ V E Y i ∧ Dj_core_d k ω Y ∧ M.CardinalLessOrEqual I Y μ ∧
      Dj_jump_d (Dj_piece_d k ω κ V) E Y ∧ Ed_trace_d I i κ R V := by
  have u : Dj_core_ultra_d k ω κ V := ⟨v.property, ⟨R, pow, ultra⟩, wf⟩
  obtain_dep ⟨Y, i, b, up, size, _, kb, bd, moved, fix, trace⟩ :=
    g.local_critical_l C hw od ot agree wk pow ultra cut hd
  have part : Dj_piece_d k ω κ V E Y i := ⟨g.smallPart, g.sourceTrans, up⟩
  obtain_dep ⟨T, L, q, high, _, et⟩ := u.cover_l C hw g.smallPart
  have image : Dj_jump_d (Dj_piece_d k ω κ V) E Y := ⟨T, L, q, high, u.value_l C hw part high et⟩
  refine ⟨b, Y, i, ⟨u, g.limit.1, fun x xk => ⟨E, Y, i, part, fix x xk⟩, ⟨E, Y, i, part, moved⟩, kb, ?_⟩,
    bd, part, (u.diagram_l C hw).target_l C hw part, size, image, trace⟩
  intro x y xk xy
  have cx := ((u.diagram_l C hw).endpoints_l C xy).1
  have xr := (pow x).mpr ⟨xk, cx⟩
  refine (trace x).trans ⟨?_, ?_⟩
  · rintro ⟨_, z, xz, kz⟩
    exact (u.diagram_l C hw).unique_l C hw (x := x) (y := z) ⟨E, Y, i, part, xz⟩ xy ▸ kz
  · intro ky
    have hh := (g.full_l C hw od ot agree).2.2.1
    have lim := (KP.kp_limit_image_l l k Subtype.val (dj_core_inner_l Z ω).inj
      (dj_core_inner_l Z ω).full (a := a)).mpr ((g.toLr_map_d.limit_l Z hw g.image).mpr
        (by obtain_dep ⟨_, _, _, _, lim, _⟩ := g.slice; exact lim))
    have xe : M.mem x E := ZF.h_subsets_l J W lim hh (B := v) g.critical ⟨x, cx⟩ (fun y hy => xk y.val hy)
    obtain_dep ⟨_, _, _, _, _, _, m⟩ := up.elementary
    obtain_dep ⟨z, _, xz⟩ := m.1.1.2.2 x xe
    have eq := (u.diagram_l C hw).unique_l C hw (x := x) (y := z) ⟨E, Y, i, part, xz⟩ xy
    exact ⟨xr, z, xz, eq.symm ▸ ky⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
