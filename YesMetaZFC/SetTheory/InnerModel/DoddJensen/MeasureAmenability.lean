import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRealization

/-! # 一步超幂保存 rudimentary 闭包和谓词可容性

传递像的有限参数由同一个常值界覆盖。该界上的测度谓词恰为原迹的常值像，
所以传递像中的谓词交集也是它自身的集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

theorem dj_real_mark_l (Z : M.Models ZF) {D X U G p C T Y F V f y : M.Domain}
    (hU : Sf_ultra_d X D U) (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C)
    (hF : Wc_iso_d C T Y F) (pred : Dj_collapse_pred_d U p F Y V) (rep : Dj_real_rep_d p F f y) :
    M.mem y V ↔ Dj_mark_rep_d U f := by
  obtain_dep ⟨q, hq, hqy⟩ := rep
  exact (dj_collapse_mark_l hF pred hqy).trans (dj_mark_class_rep_l Z hU.base h hq)

theorem dj_real_const_mark_l (Z : M.Models ZF) {D X U G p C T Y F V x y : M.Domain}
    (hU : Sf_ultra_d X D U) (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C)
    (hF : Wc_iso_d C T Y F) (pred : Dj_collapse_pred_d U p F Y V)
    (hx : M.mem x X) (rep : Dj_real_const_d D p F x y) : M.mem y V ↔ M.mem x U := by
  obtain_dep ⟨q, hq, hqy⟩ := rep
  exact (dj_collapse_mark_l hF pred hqy).trans (dj_mark_const_l Z hU h hx hq)

/-- 在常值界内，测度谓词与原层谓词迹的常值像一致。 -/
theorem dj_real_trace_l (Z : M.Models ZF) {U a X D R c G p C T Y F V B W P Q y : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V)
    (hB : Dj_real_const_d D p F B W) (hP : Dj_real_const_d D p F P Q)
    (cut : Ra_cut_d U B P) (hy : M.mem y W) : M.mem y V ↔ M.mem y Q := by
  have hB' := hB
  obtain_dep ⟨s, _, hsw⟩ := hB'
  have hyY := hF.transitive W (hF.function.bound_l hsw).2 y hy
  obtain_dep ⟨f, hf, rep⟩ := dj_real_rep_exists_l Z h.map hF hyY
  have mark := dj_real_mark_l Z hU h.map hF pred rep
  have bound := (dj_real_mem_const_l Z oa hX hD hU hG h hr hF rep hB).mp hy
  have right := dj_real_mem_const_l Z oa hX hD hU hG h hr hF rep hP
  refine mark.trans ?_
  rw [right]
  constructor
  · rintro ⟨A, hA, ha⟩
    obtain_dep ⟨J, hJ, hj⟩ := bound
    obtain_dep ⟨E, hE, eA, ej⟩ := hU.base.meet A J hA hJ
    refine ⟨E, hE, fun i hi => ?_⟩
    obtain_dep ⟨x, hx, hix⟩ := ha i (eA i hi)
    obtain_dep ⟨v, hv, hiv⟩ := hj i (ej i hi)
    have fn := ((hG f).mp hf).2
    have eq := fn.2.2 i (hU.base.bounds E hE i hi) x (fn.bound_l hix).2 v (fn.bound_l hiv).2 hix hiv
    exact ⟨v, (ra_cut_iff_l.mp cut v).mpr ⟨hv, eq ▸ hx⟩, hiv⟩
  · rintro ⟨A, hA, ha⟩
    exact ⟨A, hA, fun i hi => (ha i hi).imp fun v hv => ⟨(cut.1 v hv.1).2, hv.2⟩⟩

/-- 原谓词任一内部子集的常值像都包含于新谓词。 -/
theorem dj_real_mark_sup_l (Z : M.Models ZF) {U a X D R c G p C T Y F V P Q : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (hP : Dj_real_const_d D p F P Q)
    (sub : M.MemberSubset P U) : M.MemberSubset Q V := by
  intro y hy
  have hQ : M.mem Q Y := by
    obtain_dep ⟨q, _, hq⟩ := hP
    exact (hF.function.bound_l hq).2
  obtain_dep ⟨f, _, rep⟩ := dj_real_rep_exists_l Z h.map hF (hF.transitive Q hQ y hy)
  obtain_dep ⟨A, hA, val⟩ := (dj_real_mem_const_l Z oa hX hD hU hG h hr hF rep hP).mp hy
  exact (dj_real_mark_l Z hU h.map hF pred rep).mpr
    ⟨A, hA, fun i hi => (val i hi).imp fun t ht => ⟨sub t ht.1, ht.2⟩⟩

variable (k : Rd_sym) (K : M.Models KP) in
private set_predicate Dj_rud_pool_d / dj_rud_pool_m (B E) in M using K satisfies dj_rud_pool_read_l :=
  ⟪∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∃ v ∈ E, rd_graph_sat_l[k] (x, y, z, v)⟫

private theorem dj_rud_pool_delta_l (k : Rd_sym) {n} (B E : Term n) : (dj_rud_pool_m k B E).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.existsMem _ (rd_graph_delta_l ..))))

theorem dj_real_rud_closed_l (Z : M.Models ZF) {U a X D R c G p C T Y F : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F) :
    Rd_closed_d Y := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hX).1
  intro op x y z hx hy hz w hw
  let ξ : Fin 3 → M.Domain := Fin.cases x (Fin.cases y (fun _ => z))
  obtain_dep ⟨B, W, hB, tb, _, _, _, mark, all⟩ := dj_real_cofinal_l Z oa hX hD hU hG h hr hF ξ
    (Fin.cases hx (Fin.cases hy (fun _ => hz)))
  obtain_dep ⟨E, he⟩ := rd_step_exists_l k B
  have hE := rd_step_closed_l k cl hB tb he
  obtain_dep ⟨Q, hQ, em⟩ := dj_real_const_exists_l Z cl hD hG h.map hF hE
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => E), fun _ => B⟩
  let η : Env M 2 := ⟨Fin.cases W (fun _ => Q), fun _ => W⟩
  let φ : Formula 1 2 := dj_rud_pool_m op (.bound 0) (.bound 1)
  have sat (ν : Env M 2) : Formula.satisfies ν φ ↔ Dj_rud_pool_d op (ν.bound 0) (ν.bound 1) := by
    balance [dj_rud_pool_read_l]
  have src : Dj_rud_pool_d op B E := by
    intro x hx y hy z hz
    obtain_dep ⟨v, hv⟩ := rd_fun_exists_l k op x y z
    exact ⟨v, (he v).mpr (Or.inr ⟨op, x, y, z, hx, hy, hz, hv⟩), hv⟩
  have tr := dj_real_const_delta_l Z oa hX hD hU hG h hr hF (dj_rud_pool_delta_l op (.bound 0) (.bound 1))
    (dj_rud_pool_m_freeClosed op _ _ rfl rfl) ρ η (Fin.cases hB (fun _ => hE)) (Fin.cases mark (fun _ => em))
  obtain_dep ⟨v, hv, hv'⟩ := ((sat η).mp (tr.mp ((sat ρ).mpr src)))
    x (all 0) y (all 1) z (all 2)
  exact rd_fun_unique_l Z.1 hv' hw ▸ hF.transitive Q hQ v hv

theorem dj_real_ra_closed_l (Z : M.Models ZF) {U a X D R c G p C T Y F V : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) : Ra_closed_d V Y := by
  let k := ZF.modelsKP Z
  have cl := ja_value_closed_l (ZF.models_kpi_l Z) oa hX
  have ry := dj_real_rud_closed_l Z oa hX hD hU hG h hr hF
  refine ⟨ry, ?_⟩
  intro x hx z hz
  let ξ : Fin 1 → M.Domain := fun _ => x
  obtain_dep ⟨B, W, hB, _, _, _, tw, constB, inside⟩ :=
    dj_real_cofinal_l Z oa hX hD hU hG h hr hF ξ (fun _ => hx)
  obtain_dep ⟨P, hp⟩ := ra_cut_exists_l k U B
  obtain_dep ⟨Q, hQ, constP⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF (cl.2 B hB P hp)
  have same t (ht : M.mem t x) : M.mem t V ↔ M.mem t Q :=
    dj_real_trace_l Z oa hX hD hU hG h hr hF pred constB constP hp (tw x (inside 0) t ht)
  obtain_dep ⟨L, hL, hspec⟩ := ry.exists_l k .diff hx hQ hx
  obtain_dep ⟨M₀, hm, hmem⟩ := ry.exists_l k .diff hx hL hx
  have e : M₀ = z := Z.1.eq_of_same_members _ _ fun t => by
    classical
    have a : M.mem t M₀ ↔ M.mem t x ∧ ¬ M.mem t L := hmem t
    have b : M.mem t L ↔ M.mem t x ∧ ¬ M.mem t Q := hspec t
    rw [a, b, (ra_cut_iff_l.mp hz) t]
    refine and_congr_right fun ht => ?_
    exact ⟨fun hn => (same t ht).mpr (Classical.byContradiction fun nh => hn ⟨ht, nh⟩),
      fun hV hn => hn.2 ((same t ht).mp hV)⟩
  exact e ▸ hm

end YesMetaZFC.SetTheory.InnerModel
