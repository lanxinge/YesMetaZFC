import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureEmbedding

/-! # 单测度超幂中的谓词

用测度判定代表函数的测度纤维。判定只依赖商类，并沿同一张 Mostowski
坍塌图给出传递像上的真实集合谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

/-- 原层可形成「函数值属于谓词」的精确指标集。 -/
theorem ja_predicate_trace_l (Z : M.Models ZF) {U a X D f : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hf : M.mem f X) :
    ∃ B, M.mem B X ∧ ∀ i, M.mem i B ↔ M.mem i D ∧ ∃ y, M.mem y U ∧ Rd_entry_d i y f := by
  let k := ZF.modelsKP Z
  have cl := ja_value_closed_l (ZF.models_kpi_l Z) oa hX
  obtain_dep ⟨V, hV, hv⟩ := cl.1.exists_l k .range hf hf hf
  obtain_dep ⟨W, hw⟩ := ra_cut_exists_l k U V
  have hW := cl.2 V hV W hw
  let ρ : Env M 2 := ⟨Fin.cases W (fun _ => f), fun _ => D⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  have sat i : φ.toUnarySchema.denote ρ i ↔ ∃ y, M.mem y W ∧ Rd_entry_d i y f := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨B, hB, hb⟩ := ja_separation_l Z oa hX hD φ ρ (Fin.cases hW (fun _ => hf))
  exact ⟨B, hB, fun i => (hb i).trans (and_congr_right fun _ => (sat i).trans
    ⟨fun ⟨y, hy, hiy⟩ => ⟨y, (hw.1 y hy).2, hiy⟩,
      fun ⟨y, hy, hiy⟩ => ⟨y, hw.2 y ((hv y).mpr ⟨i, hiy⟩) hy, hiy⟩⟩)⟩

set_predicate Dj_mark_rep_d / dj_mark_rep_m (U f) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ x ∈ U, rd_entry0_sat_l(i, x, f)⟫

theorem dj_mark_eq_l {D X U f g : M.Domain} (hU : Base_d D U)
    (fn : Fn0_d D X f) (he : Rp_eq_d X U f g) (hf : Dj_mark_rep_d U f) :
    Dj_mark_rep_d U g := by
  obtain_dep ⟨A, hA, same⟩ := he
  obtain_dep ⟨B, hB, mark⟩ := hf
  obtain_dep ⟨E, hE, ea, eb⟩ := hU.meet A B hA hB
  refine ⟨E, hE, fun i hi => ?_⟩
  obtain_dep ⟨x, hx, hix, hig⟩ := same i (ea i hi)
  obtain_dep ⟨y, hy, hiy⟩ := mark i (eb i hi)
  have e := fn.2.2 i (fn.bound_l hix).1 x hx y (fn.bound_l hiy).2 hix hiy
  exact ⟨x, e.symm ▸ hy, hig⟩

set_predicate Dj_mark_class_d / dj_mark_class_m (U p B) in M :=
  ⟪∃ f, rd_entry0_sat_l(f, B, p) ∧ Dj_mark_rep_d(U, f)⟫

theorem dj_mark_class_rep_l (Z : M.Models ZF) {D X U G p C f B : M.Domain} (hU : Base_d D U)
    (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C) (hp : Rd_entry_d f B p) :
    Dj_mark_class_d U p B ↔ Dj_mark_rep_d U f := by
  refine ⟨?_, fun hf => ⟨f, hp, hf⟩⟩
  rintro ⟨g, hg, hmark⟩
  have he := (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hU h hg hp).mp rfl
  balance [dj_mark_eq_l, h.functions, h.projection.input_mem_of_pairMember]

theorem dj_mark_const_l (Z : M.Models ZF) {D X U G p C x B : M.Domain}
    (hU : Sf_ultra_d X D U) (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C)
    (hx : M.mem x X) (hb : Dj_const_class_d D p x B) : Dj_mark_class_d U p B ↔ M.mem x U := by
  obtain_dep ⟨f, hf, val⟩ := hb
  have fn := h.functions f (h.projection.input_mem_of_pairMember hf)
  rw [dj_mark_class_rep_l Z hU.base h hf]
  constructor
  · rintro ⟨A, hA, mark⟩
    obtain_dep ⟨i, hi⟩ := hU.proper A hA
    obtain_dep ⟨y, hy, hiy⟩ := mark i hi
    have hiD := hU.base.bounds A hA i hi
    exact fn.2.2 i hiD y (fn.bound_l hiy).2 x hx hiy (val i hiD) ▸ hy
  · exact fun h => ⟨D, hU.base.top, fun i hi => ⟨x, h, val i hi⟩⟩

set_predicate Dj_lift_pred_d / dj_lift_pred_m (U p C P) in M :=
  ⟪∀ B, B ∈ P ↔ B ∈ C ∧ Dj_mark_class_d(U, p, B)⟫

theorem dj_lift_pred_exists_l (Z : M.Models ZF) (U p C : M.Domain) : ∃ P, Dj_lift_pred_d U p C P := by
  let ρ : Env M 2 := ⟨Fin.cases p (fun _ => U), fun _ => C⟩
  let φ : UnarySchema 2 := { code := closedₛ dj_mark_class_m (.bound 2) (.bound 1) .newest }
  have sat B : φ.denote ρ B ↔ Dj_mark_class_d U p B := by
    simp only [schema_read, φ, dj_mark_class_sat_l Z.1]
    rfl
  obtain_dep ⟨P, hP⟩ := ZF.separation_exists_d Z φ ρ C
  exact ⟨P, fun B => (hP B).trans (and_congr_right fun _ => sat B)⟩

set_predicate Dj_collapse_pred_d / dj_collapse_pred_m (U p F Y V) in M :=
  ⟪∀ y, y ∈ V ↔ y ∈ Y ∧ ∃ q, rd_entry0_sat_l(q, y, F) ∧ Dj_mark_class_d(U, p, q)⟫

theorem dj_collapse_pred_exists_l (Z : M.Models ZF) (U p F Y : M.Domain) :
    ∃ V, Dj_collapse_pred_d U p F Y V := by
  let ρ : Env M 3 := ⟨Fin.cases F (Fin.cases p (fun _ => U)), fun _ => Y⟩
  let φ : UnarySchema 3 := { code := closedₛ .existsE (.conj
    (rd_entry0_m .newest (.bound 1) (.bound 2)) (dj_mark_class_m (.bound 4) (.bound 3) .newest)) }
  have sat y : φ.denote ρ y ↔ ∃ q, Rd_entry_d q y F ∧ Dj_mark_class_d U p q := by
    simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, dj_mark_class_sat_l Z.1]
    rfl
  obtain_dep ⟨V, hV⟩ := ZF.separation_exists_d Z φ ρ Y
  exact ⟨V, fun y => (hV y).trans (and_congr_right fun _ => sat y)⟩

theorem dj_collapse_mark_l {U p F Y V C T q y : M.Domain}
    (hF : Wc_iso_d C T Y F) (mark : Dj_collapse_pred_d U p F Y V) (hq : Rd_entry_d q y F) :
    M.mem y V ↔ Dj_mark_class_d U p q := by
  have hy := (hF.function.bound_l hq).2
  refine ⟨fun h => ?_, fun h => (mark y).mpr ⟨hy, q, hq, h⟩⟩
  obtain_dep ⟨_, r, hr, hm⟩ := (mark y).mp h
  exact hF.injective r (hF.function.bound_l hr).1 q (hF.function.bound_l hq).1 y hy hr hq ▸ hm

end YesMetaZFC.SetTheory.InnerModel
