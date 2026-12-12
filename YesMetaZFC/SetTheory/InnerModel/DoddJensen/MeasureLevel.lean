import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSigma
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 良基测度超幂是实际的相对 Jensen 层

覆盖目标元素的常值界继承原层的一份共同有限生成证书。目标中的证书
仍由坍塌后的测度读取，故目标载体正是该测度谓词上的某个宏层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

theorem dj_real_level_l (Z : M.Models ZF) {U a X D R c G p C T Y F V A j : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (cut : Ra_cut_d U X A)
    (hj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y)
    (graph : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Dj_real_const_d D p F x y) :
    Ra_level_d V Y ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X A Y V j := by
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨ω, hw, _⟩ := KPi.exists_omega_l K
  have ha := ja_value_congr_l K oa hX (fun x hx =>
    (((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)).symm)
  have emb := dj_real_sigma_emb_l Z oa hX hD hU hG h hr hF pred cut hj (fun x y hxy => ((graph x y).mp hxy).2)
  refine ⟨spred_cofinal_level_l I Z hw oa ha hF.transitive
    (dj_real_ra_closed_l Z oa hX hD hU hG h hr hF pred) emb ?_, emb⟩
  intro y hy
  obtain_dep ⟨B, W, hB, _, _, _, _, bw, all⟩ := dj_real_cofinal_l Z oa hX hD hU hG h hr hF
    (fun _ : Fin 1 => y) (fun _ => hy)
  exact ⟨B, W, (graph B W).mpr ⟨hB, bw⟩, all 0⟩

/-- 后继及极限构造所用的单测度层数据。 -/
structure Dj_stage_d (D X U : M.Domain) : Prop where
  level : Ra_level_d U X
  ordinal : M.IsOrdinal D
  index : M.mem D X
  ultra : Sf_ultra_d X D U
  normal : Dj_press_down_d X D U
  tails : ∀ x, M.mem x D → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i

/-- 同一实际商给出可继续作超幂的 Jensen 层和带谓词初等嵌入。 -/
theorem dj_jensen_successor_l (Z : M.Models ZF) {U X D R c G p C T : M.Domain}
    (s : Dj_stage_d D X U) (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (wf : Wf_rel_d C T) :
    ∃ Y F V d j A, Dj_stage_d d Y V ∧ Wc_iso_d C T Y F ∧ Dj_collapse_pred_d U p F Y V ∧
      Ra_cut_d U X A ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X A Y V j ∧
      Rd_entry_d D d j ∧ M.mem D d ∧ (∀ x, M.mem x D → Rd_entry_d x x j) ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Dj_real_const_d D p F x y) ∧
      (∀ b, M.MemberSubset b D → (M.mem b X ↔ M.mem b Y)) ∧
      (∀ b y, Rd_entry_d b y j → M.MemberSubset b D → (M.mem b U ↔ M.mem D y)) := by
  obtain_dep ⟨a, oa, hX⟩ := s.level
  obtain_dep ⟨Y, F, V, d, j, iso, pred, _, od, dd, ultra, normal, tails, hj, jd, graph, fixed, subsets, reads⟩ :=
    dj_measure_successor_l Z oa hX s.ordinal s.index s.ultra s.normal s.tails hG h hr wf
  obtain_dep ⟨A, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) U X
  have ⟨level, emb⟩ := dj_real_level_l Z oa hX s.index s.ultra hG h hr iso pred cut hj graph
  exact ⟨Y, F, V, d, j, A, ⟨level, od, hj.1.output_mem_of_pairMember jd, ultra, normal, tails⟩,
    iso, pred, cut, emb, jd, dd, fixed, graph, subsets, reads⟩

end YesMetaZFC.SetTheory.InnerModel
