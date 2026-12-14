import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHereditary

/-! # 目标遗传片段的原像和准确的大小上界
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

namespace Dj_lift_d
variable {u : D.Domain} (ut : u.val = τ) (card : D.IsCardinal J u)
include ut card

/-- 原像不越过 K 中按 η 截断的遗传大小。用目标片段内的传递容器
反射包含关系，再单独把该容器的严格大小界拉回。 -/
theoremₛ pull_region_l {H} (hh : H_d J u H) :
    ∃ S, Rd_entry_d S H.val j ∧ Dj_core_d k ω S ∧ M.MemberSubset S A ∧
      ∀ x, M.mem x S → Dj_hered_d k ω η x := by
  obtain_dep ⟨S, G, sg, _, good⟩ := h.region
  have read := dj_region_l Z hw hh
  have reg : Dj_region_d k ω τ H.val := ut ▸ read
  have eg : G = H.val := Z.1.eq_of_same_members G H.val fun x => (good x).trans (reg x).symm
  subst G
  obtain_dep ⟨R, V, ar, rank, lim, _, slice⟩ := h.slice
  have im := dj_core_inner_l Z ω
  have lu := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := u)).mpr
    (show M.IsLimitOrdinal u.val from ut.symm ▸ lim)
  obtain_dep ⟨L, lv⟩ := ZF.v_exists_l J W card.1
  have rank' : V_d I u.val V := ut.symm ▸ rank
  have m := h.toLr_map_d
  have sub : M.MemberSubset S A := by
    intro x xs
    obtain_dep ⟨y, xy⟩ := m.value_l (m.trans _ (m.src_l sg) x xs)
    have yh := (m.mem_l Z hw xy sg).mp xs
    let a : D.Domain := ⟨y, H.property.transitive_l Z yh⟩
    obtain_dep ⟨T, b, tc, bu, small⟩ := (hh a).mp yh
    have yl := ZF.rk_transitive_bound_l J W tc.1 card bu small lv a tc.2.1
    have yv := (rk_image_mem_l W Z Subtype.val im.inj im.full lv rank' a).mp yl
    exact (m.mem_l Z hw xy ar).mpr ((slice y yv).mpr a.property)
  refine ⟨S, sg, h.pull _ _ sg H.property, sub, ?_⟩
  intro x xs
  obtain_dep ⟨y, xy⟩ := m.value_l (h.subLevel _ (sub x xs))
  let a : D.Domain := ⟨y, h.target _ _ (sub x xs) xy⟩
  obtain_dep ⟨T, b, tc, bu, small⟩ := (hh a).mp ((m.mem_l Z hw xy sg).mp xs)
  have th : M.mem T.val H.val := (hh T).mpr
    (ZF.hmem_of_subset_l J W lu tc.1 (fun _ h => h) bu small)
  let φ : Formula 1 2 := Formula.existsMem .newest
    (.conj (Formula.isTransitive .newest) (.mem (.bound 2) .newest))
  let ρ (p q : M.Domain) : Env M 2 := ⟨Fin.cases p (fun _ => q), fun _ => p⟩
  have sat p q : Formula.satisfies (ρ p q) φ ↔ ∃ z, M.mem z p ∧ M.TransitiveSet z ∧ M.mem q z := by
    simp only [φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, Formula.satisfies_isTransitive_iff,
      Formula.satisfies_mem_iff]; rfl
  have eq := m.delta_l Z hw φ ((Formula.existsMem_freeClosed ..).mpr ⟨rfl, (Formula.isTransitive_freeClosed _ rfl), rfl, rfl⟩)
    (.existsMem _ (.conj (Formula.isTransitive_delta0 _) (.mem ..))) (ρ S x) (ρ H.val y) (Fin.cases sg (fun _ => xy))
  have tr := (tc.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) Subtype.val im.inj im.full).1
  obtain_dep ⟨P, ps, tp, xp⟩ := (sat S x).mp (eq.mpr ((sat H.val y).mpr ⟨T.val, th, tr, tc.2.1⟩))
  obtain_dep ⟨Q, pq⟩ := m.value_l (h.subLevel _ (sub P ps))
  let q : D.Domain := ⟨Q, h.target _ _ (sub P ps) pq⟩
  obtain_dep ⟨i, it, sm⟩ := ZF.hmem_size_l J W ((hh q).mp ((m.mem_l Z hw pq sg).mp ps))
  have bound : M.mem i.val τ := ut ▸ (show M.mem i.val u.val from it)
  obtain_dep ⟨z, ze, sz⟩ := h.below h.image pq ⟨i.val, bound, dj_core_small_l Z hw (a := q) (d := i) sm⟩
  exact ⟨P, z, ze, tp, xp, sz⟩

theoremₛ enter_l {H S : M.Domain} {a : D.Domain} {T Q x}
    (sh : Rd_entry_d S H j) (reg : Dj_region_d k ω τ H) (ae : M.mem a.val η)
    (sq : M.IsCartesianProduct I Q a.val a.val) (agree : Dj_agree_d k ω a.val Q A)
    (tr : M.TransitiveSet T) (sm : Dj_small_d k ω a.val T) (xt : M.mem x T) : M.mem x S := by
  obtain_dep ⟨ta, β, P, ab, tp, trans, small⟩ := h.transitive_l Z hw ut card ae sq agree tr sm
  have m := h.toLr_map_d
  obtain_dep ⟨y, xy⟩ := m.value_l (h.subLevel x (h.transLevel T ta x xt))
  exact (m.mem_l Z hw xy sh).mpr ((reg y).mpr
    ⟨P, β, (m.mem_l Z hw ab h.image).mp ae, trans, (m.mem_l Z hw xy tp).mp xt, small⟩)

/-- η 以前每个序数能注入某个关系完全正确的编号域时，拉回的遗传片段
恰为 K 中的 H(η)。 -/
theoremₛ region_l {H T v} (hh) (ve : v.val = η) (ht : H_d J v T)
    (bases : ∀ a, D.mem a v → ∃ (b : D.Domain) (Q : M.Domain), D.mem b v ∧ D.CardinalLessOrEqual J a b ∧
      M.IsCartesianProduct I Q b.val b.val ∧ Dj_agree_d k ω b.val Q A) :
    Rd_entry_d T.val H.val j ∧ M.MemberSubset T.val A := by
  obtain_dep ⟨S, sh, _, sub, small⟩ := h.pull_region_l Z hw ut card hh
  have lhs : Dj_region_d k ω η T.val := ve ▸ dj_region_l Z hw ht
  have rhs : Dj_region_d k ω τ H.val := ut ▸ dj_region_l Z hw hh
  have eq : S = T.val := by
    apply Z.1.eq_of_same_members
    intro x
    refine ⟨fun xs => (lhs x).mpr (small x xs), fun xt => ?_⟩
    let y : D.Domain := ⟨x, T.property.transitive_l Z xt⟩
    obtain_dep ⟨R, a, tc, av, _, f⟩ := (ht y).mp xt
    obtain_dep ⟨b, Q, bv, ⟨_, g⟩, sq, agree⟩ := bases a av
    have size := dj_core_small_l Z hw (a := R) (d := b) (ZF.exists_compositionInjection W J f g)
    have im := dj_core_inner_l Z ω
    have tr := (tc.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) Subtype.val im.inj im.full).1
    have be : M.mem b.val η := ve ▸ (show M.mem b.val v.val from bv)
    exact h.enter_l Z hw ut card sh rhs be sq agree tr size tc.2.1
  exact ⟨eq ▸ sh, eq ▸ sub⟩

theoremₛ successor_region_l {v d} (ve) (dk : d.val = κ)
    (next : D.IsHartogsNumber J v d) {Q}
    (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
    {H T} (hh ht) :
    Rd_entry_d T.val H.val j ∧ M.MemberSubset T.val A := by
  subst κ η
  exact h.region_l Z hw ut card hh rfl ht fun a av =>
    ⟨d, Q, h.above, (next.2 a (next.1.mem av)).mp av, sq, agree⟩

theoremₛ full_region_l .. (hh ve ht)
    (prior : Dj_prior_d k ω η A) : Rd_entry_d T.val H.val j ∧ M.MemberSubset T.val A := by
  subst η
  refine h.region_l Z hw ut card hh rfl ht ?_
  intro a av
  obtainₛ Q, sq := ⟪a.val ×ₖ a.val⟫
  exact ⟨a, Q, av, ZF.exists_inclusionInjection W J (fun _ p => p), sq, prior a.val av Q sq⟩

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
