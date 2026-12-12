import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessor

/-! # 带谓词 Jensen 层的小初等坍塌

种子进入实际 Skolem 壳。坍塌同时保存基数界、谓词迹、rudimentary 闭性及
逆映射的全内部初等性。Jensen 层的初等壳坍塌后仍是拉回谓词的 Jensen 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem ra_hull_collapse_l (Z : M.Models ZFC) {ω κ U A T : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω κ)
    (hu : M.TransitiveSet U) (hn : ∃ x, M.mem x U) (hc : Ra_closed_d A U)
    (ha : M.MemberSubset A U) (ht : M.MemberSubset T U)
    (hs : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) T κ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
    ∃ X B D F j, M.MemberSubset T X ∧ M.MemberSubset X U ∧ M.CardinalLessOrEqual I B κ ∧
      M.TransitiveSet B ∧ Ra_closed_d D B ∧ Mc_iso_d X B F ∧ Spred_emb_d I ω B D U A j ∧
      (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
  let z := ZFC.models_zf_l Z
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨c, R, hm⟩ := spred_exists_l I z hn ha
  obtain_dep ⟨X, d, S, sub, seed, size, elem⟩ := selem_hull_bound_l I Z hw hκ hm.1 ht hs
  obtain_dep ⟨B, D, F, j, hb, hf, he, hj, inv, pred⟩ := spred_selem_collapse_l z hw hu hm sub elem
  obtain ⟨g, hg⟩ := size
  exact ⟨X, B, D, F, j, seed, sub.subset, ZF.exists_compositionInjection z I hj.1 hg,
    hb, spred_rud_closed_l I z hw he hb hu hc, hf, he, inv, pred⟩

theorem jp_hull_collapse_l (Z : M.Models ZFC) {ω κ a U T : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω κ)
    {n} {φ : UnarySchema n} {ρ : Env M n} (oa : M.IsOrdinal a) (hv : Jp_value_d φ ρ a U)
    (hn : ∃ x, M.mem x U) (ht : M.MemberSubset T U)
    (hs : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) T κ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
    ∃ A X B D F j, (∀ x, M.mem x A ↔ M.mem x U ∧ φ.denote ρ x) ∧
      M.MemberSubset T X ∧ M.MemberSubset X U ∧ M.CardinalLessOrEqual I B κ ∧
      M.TransitiveSet B ∧ Ra_closed_d D B ∧ Ra_level_d D B ∧ Mc_iso_d X B F ∧ Spred_emb_d I ω B D U A j ∧
      (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, φ.denote ρ x ∧ Rd_entry_d x y F := by
  let z := ZFC.models_zf_l Z
  let h := ZF.modelsKP z
  let K := ZF.models_kpi_l z
  obtain_dep ⟨P, hv, hp⟩ := hv
  obtain ⟨A, ha⟩ := ra_cut_exists_l h P U
  have trace x : M.mem x A ↔ M.mem x U ∧ φ.denote ρ x :=
    ((ra_cut_iff_l.mp ha) x).trans (and_congr_right (hp x))
  have hA := ja_value_trace_l K oa hv ha
  obtain_dep ⟨X, B, D, F, j, seed, sub, size, hb, closed, hf, he, inv, pred⟩ :=
    ra_hull_collapse_l Z hw hκ (ja_value_trans_l K hA) hn (ja_value_closed_l K oa hA) (fun x hx => (ha.1 x hx).1) ht hs
  have level := spred_condensation_l (kp_pair_l h) z hw hb oa hA he
  refine ⟨A, X, B, D, F, j, trace, seed, sub, size, hb, closed, level, hf, he, inv, fun y => ?_⟩
  exact (pred y).trans (exists_congr fun x =>
    ⟨fun ⟨hx, hxy⟩ => ⟨((trace x).mp hx).2, hxy⟩,
      fun ⟨hx, hxy⟩ => ⟨(trace x).mpr ⟨sub x (hf.function.bound_l hxy).1, hx⟩, hxy⟩⟩)

end YesMetaZFC.SetTheory.InnerModel
