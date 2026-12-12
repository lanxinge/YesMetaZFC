import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureTails

/-! # 良基单测度超幂的后继阶段

由实际函数商的良基性取得传递后继、测度谓词和常值图。原临界点以下逐点固定，
原临界点的像是带有正规超滤的更大序数。原测度由嵌入和恒等类恢复。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

theorem dj_measure_successor_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (oD : M.IsOrdinal D) (hD : M.mem D X)
    (hU : Sf_ultra_d X D U) (hn : Dj_press_down_d X D U)
    (tails : ∀ x, M.mem x D → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (wf : Wf_rel_d C T) :
    ∃ Y F V d j, Wc_iso_d C T Y F ∧ Dj_collapse_pred_d U p F Y V ∧ Ra_closed_d V Y ∧
      M.IsOrdinal d ∧ M.mem D d ∧ Sf_ultra_d Y d V ∧ Dj_press_down_d Y d V ∧
      (∀ x, M.mem x d → ∃ A, M.mem A V ∧ ∀ i, M.mem i A → M.mem x i) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y ∧ Rd_entry_d D d j ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Dj_real_const_d D p F x y) ∧
      (∀ x, M.mem x D → Rd_entry_d x x j) ∧
      (∀ b, M.MemberSubset b D → (M.mem b X ↔ M.mem b Y)) ∧
      (∀ b y, Rd_entry_d b y j → M.MemberSubset b D → (M.mem b U ↔ M.mem D y)) := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K hX
  have cl := (ja_value_closed_l K oa hX).1
  obtain_dep ⟨Y, F, hF⟩ := dj_collapse_l Z oa hX hD hU hG h hr wf
  obtain_dep ⟨V, pred⟩ := dj_collapse_pred_exists_l Z U p F Y
  obtain_dep ⟨f, B, J, d, idVal, hf, hBD, jd, jdf, inc⟩ := dj_seed_l Z oa hX oD hD hU hn tails hr hG h hF
  have hd : Dj_real_const_d D p F D d := ⟨J, jd, jdf⟩
  obtain_dep ⟨j, hj, read⟩ := dj_real_const_graph_l Z cl hD hU hG h.map hF
  refine ⟨Y, F, V, d, j, hF, pred, dj_real_ra_closed_l Z oa hX hD hU hG h hr hF pred,
    (dj_real_ordinal_l Z oa hX hD hU hG h hr hF hD hd).mp oD, inc,
    dj_real_ultra_l Z oa hX hD hU hG h hr hF pred hd,
    dj_real_normal_l Z oa hX hD hU hG h hr hF pred hd hn,
    dj_real_tails_l Z oa hX hD hU hG h hr hF pred hd tails,
    hj, (read D d).mpr ⟨hD, hd⟩, read, ?_,
    fun b hb => dj_preserve_subsets_l Z oa hX oD hD hU hn tails hr hG h hF hb, ?_⟩
  · intro x hx
    have hxX := tx D hD x hx
    obtain_dep ⟨y, _, q, hq, hqy⟩ := dj_real_const_exists_l Z cl hD hG h.map hF hxX
    have eq := dj_fixed_below_l Z oD tx cl hD hU hn tails hr hG h hF x hx q y hq hqy
    exact (read x x).mpr ⟨hxX, q, hq, eq.symm ▸ hqy⟩
  · intro b y hby sub
    have rep : Dj_real_rep_d p F f D := ⟨B, hf, hBD⟩
    have seed := dj_real_mem_const_l Z oa hX hD hU hG h hr hF rep ((read b y).mp hby).2
    refine ⟨fun hb => seed.mpr ⟨b, hb, fun i hi => ⟨i, hi, (idVal i i).mpr ⟨sub i hi, rfl⟩⟩⟩, ?_⟩
    intro hDy
    obtain_dep ⟨A, hA, val⟩ := seed.mp hDy
    exact hU.upward A b hA ((read b y).mp hby).1 sub fun i hi => by
      obtain_dep ⟨v, hv, iv⟩ := val i hi
      exact ((idVal i v).mp iv).2 ▸ hv

end YesMetaZFC.SetTheory.InnerModel
