import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreNumeric

/-! # 临界点以下的关系正确性决定相应的 K 遗传片段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw h

/-- 编号域或成员图被遗漏，二者合在一起的真实坍塌是 η。 -/
def Dj_miss_order_d (k : M.Models KP) (ω v η A : M.Domain) : Prop :=
  ∃ Q S R f, M.IsCartesianProduct (kp_pair_l k) Q v v ∧ Dj_core_d k ω S ∧ Dj_core_d k ω R ∧
    Dj_core_d k ω f ∧ M.MemberSubset S v ∧ M.MemberSubset R Q ∧ Wc_iso_d S R η f ∧
    ¬ (M.mem S A ∧ M.mem R A)

namespace Dj_lift_d
variable {u : D.Domain} (ut : u.val = τ) (card : D.IsCardinal J u)
include ut card

/-- 这里的编号界可以达到临界点，甚至可以在临界点以上。 -/
theoremₛ transitive_l {a : D.Domain} {T Q : M.Domain}
    (ae : M.mem a.val η) (sq : M.IsCartesianProduct I Q a.val a.val)
    (agree : Dj_agree_d k ω a.val Q A) (tr : M.TransitiveSet T) (sm : Dj_small_d k ω a.val T) :
    M.mem T A ∧ ∃ β H, Rd_entry_d a.val β j ∧ Rd_entry_d T H j ∧ M.TransitiveSet H ∧ Dj_small_d k ω β H := by
  obtain_dep ⟨S, R, f, cs, cr, _, sa, rq, iso⟩ := sm.numeric_l Z hw sq tr
  have inA := agree S cs (.inl sa)
  exact (h.collapse_l Z hw ut card ae sa inA (agree R cr (.inr rq)) iso).imp_right And.right

/-- 编号和成员矩阵逐点固定时，整个传递集都在原像内，并被嵌入逐点固定。 -/
theoremₛ fixed_transitive_l ..
    (hd : M.IsHartogsNumber I δ μ) (ak : M.mem a.val κ) (sq agree tr sm) :
    M.mem T A ∧ Rd_entry_d T T j ∧ ∀ x, M.mem x T → Rd_entry_d x x j := by
  obtain_dep ⟨S, R, f, cs, cr, _, sa, rq, iso⟩ := sm.numeric_l Z hw sq tr
  have m := h.toLr_map_d
  obtain_dep ⟨_, _, _, _, _, tv, src, dst, g, _⟩ := m.graph
  have aa := h.fixed _ ak
  have ss := g.fixed_subset_l Z hw m.trans tv src dst aa
    (fun i ia => h.fixed i (h.limit.1.transitive _ ak _ ia)) (h.subLevel _ (agree _ cs (.inl sa))) sa
  obtain ⟨qq, pt⟩ := h.fixed_square_l Z hw ak sq
  have rr := g.fixed_subset_l Z hw m.trans tv src dst qq pt (h.subLevel _ (agree _ cr (.inr rq))) rq
  have ad := hd.1.transitive κ h.upper _ ak
  obtain_dep ⟨_, am⟩ := (hd.2 a.val (hd.1.mem ad)).mp ad
  have ae := h.height.transitive κ h.above _ ak
  obtain ⟨ta, fa, _⟩ := h.collapse_l Z hw ut card ae sa (agree _ cs (.inl sa)) (agree _ cr (.inr rq)) iso
  obtain_dep ⟨_, _, _, inj⟩ := sm
  exact ⟨ta, h.fixed_collapse_l Z hw ss rr ta fa (ZF.exists_compositionInjection Z I inj am) iso⟩

/-- 首个遗漏位置 v 以前，不但有序数的幂集，K 中 H(v) 的每个元素都在壳内。 -/
theoremₛ hereditary_l {v x}
    (hd) (vk : M.MemberSubset v.val κ) (prior : Dj_prior_d k ω v.val A)
    (small : Hmem_d J v x) : M.mem x.val A ∧ Rd_entry_d x.val x.val j := by
  obtain_dep ⟨T, a, tc, av, inj⟩ := small
  have im := dj_core_inner_l Z ω
  have tr := (tc.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) Subtype.val im.inj im.full).1
  obtainₛ Q, sq := ⟪a.val ×ₖ a.val⟫
  obtain_dep ⟨ta, _, fix⟩ := h.fixed_transitive_l Z hw ut card hd (a := a) (vk a.val av) sq (prior a.val av Q sq)
    tr (dj_core_small_l Z hw (a := T) (d := a) inj)
  exact ⟨h.transLevel T.val ta x.val tc.2.1, fix x.val tc.2.1⟩

/-- 能被原像内更小序数编号的序数，若其像是 K 基数，编号域或成员矩阵必有遗漏。 -/
theoremₛ missing_code_l .. {b} {c} (ae)
    (ab : M.mem a.val b) (ob : M.IsOrdinal b) (bc : Rd_entry_d b c.val j)
    (cc : D.IsCardinal J c) (size : Dj_small_d k ω a.val b) :
    Dj_miss_order_d k ω a.val b A := by
  obtainₛ Q, sq := ⟪a.val ×ₖ a.val⟫
  obtain_dep ⟨S, R, f, cs, cr, cf, sub, rs, iso⟩ := size.numeric_l Z hw sq ob.transitive
  refine ⟨Q, S, R, f, sq, cs, cr, cf, sub, rs, iso, ?_⟩
  rintro ⟨sa, ra⟩
  obtain_dep ⟨_, _, β, T, mv, et, _, small⟩ := h.collapse_l Z hw ut card ae sub sa ra iso
  have eq := h.toLr_map_d.unique_l et bc
  have bt := (h.toLr_map_d.mem_l Z hw mv bc).mp ab
  let d : D.Domain := ⟨β, c.property.transitive_l Z bt⟩
  exact ZF.cardinal_not_le_member_l J W cc (μ := d) bt
    (dj_small_core_l Z hw (a := c) (d := d) (eq ▸ small))

theoremₛ index_cardinal_l {v} (ve : v.val = η) (prior : Dj_prior_d k ω η A) :
    D.IsCardinal J v := by
  have im := dj_core_inner_l Z ω
  have ov := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := v)).mpr
    (show M.IsOrdinal v.val from ve.symm ▸ h.height)
  refine ⟨ov, ?_⟩
  rintro a av eq
  have ae : M.mem a.val η := ve ▸ (show M.mem a.val v.val from av)
  obtain_dep ⟨_, f⟩ := eq.symm W J
  have size : Dj_small_d k ω a.val η := ve ▸ dj_core_small_l Z hw (a := v) (d := a) ⟨_, f.1⟩
  obtain_dep ⟨Q, S, R, _, sq, cs, cr, _, sub, rel, _, miss⟩ :=
    h.missing_code_l Z hw ut card (a := a) ae ae h.height (ut.symm ▸ h.image) card size
  have agree := prior a.val ae Q sq
  exact miss ⟨agree S cs (.inl sub), agree R cr (.inr rel)⟩

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
