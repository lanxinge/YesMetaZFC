import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedDrop

/-! # 遗漏 K 关系时的两种具体生成见证

底集固定时，η 必在 K 的后继基数之前，否则缺失关系已经在原像中。
另一种情形在共同可迭代层中直接取以 v+1 为生成界的鼠模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S P Q U Y T i : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw

def Dj_fixed_seed_d (p : M.Models KP) (ω δ κ j i T : M.Domain) : Prop :=
  M.mem i κ ∧ Dj_local_seed_d p ω i δ T ∧ Rd_entry_d T T j ∧ ∀ x, M.mem x T → Rd_entry_d x x j

def Dj_local_gap_d (p : M.Models KP) (ω v δ κ τ η j S d : M.Domain) : Prop :=
  (∃ i T, Dj_fixed_seed_d p ω δ κ j i T ∧ M.mem η d ∧
    (∃ L N, Relative.Ja_value_d T η L ∧ Relative.Ja_value_d T τ N ∧ Rd_entry_d L N j) ∧
    Dj_seed_drop_d p T η d) ∨
  ((∃ Y U, Dj_local_stage_d p ω δ Y U) ∧ Dj_tight_d p ω v κ η d j S)

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (read : (⟨3, Relative.ja_value_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
include h read

theoremₛ Dj_lift_d.seed_agree_l {v d} (wd : M.mem ω d.val) (cd : D.IsCardinal J d)
    (vd : D.mem v d) (kd : M.mem κ d.val) (de : M.MemberSubset d.val η) (et : M.mem η δ)
    (fixed : Dj_fixed_seed_d k ω δ κ j i T) (sq : M.IsCartesianProduct I Q v.val v.val) :
    Dj_agree_d k ω v.val Q A := by
  have g := h.toLr_map_d
  have od := (dj_core_inner_l Z ω)
  have ord := (KP.kp_ord_image_l l k Subtype.val od.inj od.full).mp cd.1
  obtain_dep ⟨_, _, _, _, lim, dt, _⟩ := h.slice
  have sub : M.MemberSubset d.val δ := fun a ad => (lim.1.mem dt).transitive η et a (de a ad)
  obtain_dep ⟨H, region, lh⟩ := fixed.2.1.level_l C hw wd cd (ord.transitive κ kd i fixed.1) sub
  obtain_dep ⟨L, ll⟩ := Relative.ja_value_exists_l T K η
  obtain_dep ⟨N, ln, _, cn⟩ := h.seed_map_l Z hw read fixed.2.2.1 fixed.2.1.2.1.1 ll
  intro x cx loc
  have xh := (region x).mpr (dj_bounded_hered_l C hw wd cd vd sq cx loc)
  have xl := Relative.ja_mono_l T K de lh ll x xh
  obtain_dep ⟨y, xy⟩ := g.value_l (g.trans _ (g.src_l ln) x xl)
  exact h.low_code_l Z hw (de v.val vd) sq loc xy (cn.transitive_l Z ((g.mem_l Z hw xy ln).mp xl))

theoremₛ Dj_lift_d.local_gap_l {v d u}
    (hd : M.IsHartogsNumber I δ μ) (ut : u.val = τ) (ct : D.IsCardinal J u)
    (wv : M.mem ω v.val) (cv : D.IsCardinal J v) (nd : D.IsHartogsNumber J d v)
    (ve : M.mem v.val η) (kd) (fix : Dj_fixed_d k ω v.val j A)
    (cases' : (∃ i T, Dj_fixed_seed_d k ω δ κ j i T) ∨ ∃ Y U, Dj_local_stage_d k ω δ Y U)
    (basis : Dj_basis_d k ω τ P) (sp : Rd_entry_d S P j) (span : Dj_span_d k ω η S j)
    (mem : (⟨2, dj_compress_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (sq) (miss : Dj_missing_d k ω v.val Q A) :
    Dj_local_gap_d k ω v.val δ κ τ η j S d.val := by
  rcases cases' with ⟨i, T, fixed⟩ | ⟨Y, U, stage⟩
  · have im := dj_core_inner_l Z ω
    have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp nd.1
    have vd := (nd.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
    have et := h.below_l Z hd
    have ed : M.mem η d.val := by
      have bad (de : M.MemberSubset d.val η) : False := by
        have agree := h.seed_agree_l C hw read (od.transitive _ vd ω wv) (nd.isCardinal W J) vd kd de et fixed sq
        obtain_dep ⟨x, cx, loc, out⟩ := miss
        exact out (agree x cx loc)
      rcases KP.ordinal_trichotomy_l k od h.height with eq | lt | gt
      · exact (bad (eq ▸ fun _ p => p)).elim
      · exact (bad (h.height.transitive _ lt)).elim
      · exact gt
    let t : D.Domain := ⟨δ, dj_core_ordinal_l Z δ hd.1⟩
    have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := t) (hd.isCardinal Z I)
    have sub : M.MemberSubset d.val δ := by
      rcases KP.ordinal_trichotomy_l k od hd.1 with eq | lt | gt
      · exact eq ▸ fun _ p => p
      · exact hd.1.transitive _ lt
      · exact (ZF.cardinal_not_le_member_l J W (μ := v) card (hd.1.transitive η et _ ve)
          ((nd.2 t card.1).mp gt)).elim
    exact .inl ⟨i, T, fixed, ed, h.seed_drop_l C hw ut ct wv nd ve ed
      (od.transitive κ kd i fixed.1) sub fixed.2.1 fixed.2.2.1 fixed.2.1.2.1.1 read⟩
  · exact .inr ⟨⟨Y, U, stage⟩, h.tight_l C hw hd ut ct wv cv nd ve fix stage basis sp span mem sq miss⟩

end YesMetaZFC.SetTheory.InnerModel
