import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemElementary
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 第一投影及标准参数生成的核

对最小规范 Skolem 壳作实际传递坍塌。逆图固定投影以下的每个序数，
坍塌后谓词逐元素从原壳的迹得到。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

structure Ra_c1_d (k : M.Models KP) (ω A α C ρ p H B D j b : M.Domain) : Prop where
  hull : ∃ T β L, (∀ x, M.mem x T ↔ M.mem x ρ ∨ x = p) ∧ M.IsOrdinal β ∧
    Ra_order_value_d A β C L ∧ Ra_sw_hull_d k ω A C L T H
  level : M.IsOrdinal b ∧ Ja_value_d D b B ∧ M.MemberSubset b α
  collapse : ∃ F, Mc_iso_d H B F ∧ (∀ x y, M.PairMember (kp_pair_l k) y x j ↔ Rd_entry_d x y F) ∧
    ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F
  embedding : Spred_s1_emb_d (kp_pair_l k) B D C A j
  range : M.IsSetBijectionFromTo (kp_pair_l k) j B H
  fixed : ∀ x, M.mem x ρ → M.PairMember (kp_pair_l k) x x j

theorem ra_c1_exists_l (Z : M.Models ZF) {ω A α c C R ρ p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (tr : M.TransitiveSet ρ)
    (sub : M.MemberSubset ρ C) (pC : M.mem p C) :
    ∃ H B D j b, Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨T, β, L, H, seed, ob, order, hull⟩ := ra_sw_projectum_hull_l Z oa hw hC sub pC
  obtain_dep ⟨B, D, F, j, b, o, level, height, iso, emb, bij, inv, pred⟩ :=
    hull.collapse_l Z hw oa hC ob order hs ((seed p).mpr (.inr rfl))
  have sh : M.MemberSubset ρ H := fun x hx => hull.1 x ((seed x).mpr (.inl hx))
  refine ⟨H, B, D, j, b, ⟨T, β, L, seed, ob, order, hull⟩, ⟨o, level, height⟩, ⟨F, iso, inv, pred⟩, emb, bij, ?_⟩
  intro x hx
  obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x (sh x hx)
  have canonical := iso.toMc_map_d.canonical_l K (ja_value_trans_l K level) xy
  have e := mc_fixed_transitive_l K tr sh hx canonical
  exact (inv x x).mpr (e.symm ▸ xy)

theorem Ra_p1_d.core_l (Z : M.Models ZF) {ω A α c C R ρ p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (sub : M.MemberSubset ρ C)
    (h : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) :
    ∃ H B D j b, Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b :=
  ra_c1_exists_l Z hw oa hC hs h.1.1.transitive sub (h.2.1.2.2.elim fun _ d => d.2.1)

end YesMetaZFC.SetTheory.InnerModel
