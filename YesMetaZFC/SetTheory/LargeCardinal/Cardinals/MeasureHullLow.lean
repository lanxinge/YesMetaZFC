import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullEvaluation

/-! # 同一测度大集上的评价扩壳保持低片段

任意函数先截值到指定小集合，落在集合外时用旧壳中的一个固定点补全。
截值函数由 H(χ) 的实际函数闭包存在，再由有界公式和原初等性回到旧壳。
因此共同大集上所有评价函数都保持该片段，不只保持原来已限值的函数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mh_cut_d / mh_cut_m (κ A f a g) in M :=
  ⟪Fn0_d(κ, A, g) ∧ (∀ ξ ∈ κ,  ∀ y ∈ A, esp_entry(ξ, y, f) → esp_entry(ξ, y, g)) ∧
    ∀ ξ' ∈ κ, ¬ (∃ y' ∈ A, esp_entry(ξ', y', f)) → esp_entry(ξ', a, g)⟫

theorem mh_cut_delta_l {d} (κ A f a g : Term d) : Formula.IsDelta0 (mh_cut_m κ A f a g) :=
  .conj (fn0_delta_l ..) (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (.forallMem _ (.imp (.neg (.existsMem _ (rd_entry0_delta_l ..))) (rd_entry0_delta_l ..))))

/-- 截值是实际函数图；唯一性只来自原函数，不需要选择公理。 -/
theorem mh_cut_exists_l (hZF : M.Models ZF) {κ H A f a : M.Domain}
    (hf : Fn0_d κ H f) (ha : M.mem a A) : ∃ g, Mh_cut_d κ A f a g := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases f (fun _ => A)), fun _ => a⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .disj (.conj (.mem .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 3)))
      (.conj (.neg (Formula.existsMem (.bound 4) (rd_entry0_m (.bound 2) .newest (.bound 4))))
        (Formula.extensionalEq .newest (.bound 2))) }
  have read ξ y : φ.denote ρ ξ y ↔ (M.mem y A ∧ Rd_entry_d ξ y f) ∨
      (¬∃ z, M.mem z A ∧ Rd_entry_d ξ z f) ∧ y = a := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff,
      rd_entry0_sat_l hZF.1, Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  obtain_dep ⟨g, hg, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := κ) (target := A)
    (fun ξ _ => by
      by_cases h : ∃ y, M.mem y A ∧ Rd_entry_d ξ y f
      · obtain_dep ⟨y, hy⟩ := h; exact ⟨y, (read ξ y).mpr (Or.inl hy)⟩
      · exact ⟨a, (read ξ a).mpr (Or.inr ⟨h, rfl⟩)⟩)
    (fun ξ _ y z hy hz => by
      rcases (read ξ y).mp hy with hy | hy <;> rcases (read ξ z).mp hz with hz | hz
      · exact (fn0_function_l (ZF.modelsKP hZF) hf).1.2 ξ y z hy.2 hz.2
      · exact False.elim (hz.1 ⟨y, hy⟩)
      · exact False.elim (hy.1 ⟨z, hz⟩)
      · exact hy.2.trans hz.2.symm)
    (fun ξ y _ hy => ((read ξ y).mp hy).elim And.left (fun h => h.2 ▸ ha))
  refine ⟨g, fn0_of_function_l (ZF.modelsKP hZF) hg, ?_, ?_⟩
  · exact fun ξ hξ y hy entry => (spec ξ y).mpr ⟨hξ, (read ξ y).mpr (Or.inl ⟨hy, entry⟩)⟩
  · exact fun ξ hξ h => (spec ξ a).mpr ⟨hξ, (read ξ a).mpr (Or.inr ⟨h, rfl⟩)⟩

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 截值图确实属于原初等壳。 -/
theorem mh_cut_mem_l {ω χ c d H R X S κ A f a : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hA : M.mem A X) (hfx : M.mem f X) (hax : M.mem a X)
    (hf : Fn0_d κ H f) (ha : M.mem a A) : ∃ g, M.mem g X ∧ Mh_cut_d κ A f a g := by
  have ht := ZF.h_transitive_l I hZF hH
  obtain_dep ⟨g, hg⟩ := mh_cut_exists_l hZF hf ha
  have hgH := ZFC.h_function_l hZFC hω hχ hωχ hH (sub.subset κ hκ)
    ((fn0_function_l (ZF.modelsKP hZF) hg.1).mono_target_l I (ht A (sub.subset A hA)))
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := S) sub.target.2.1
  let ρ : Env L 4 := ⟨Fin.cases ⟨a, sub.subset a hax⟩ (Fin.cases ⟨f, sub.subset f hfx⟩
    (Fin.cases ⟨A, sub.subset A hA⟩ (fun _ => ⟨κ, sub.subset κ hκ⟩))), fun _ => ⟨a, sub.subset a hax⟩⟩
  let η : Env N 4 := ⟨Fin.cases ⟨a, hax⟩ (Fin.cases ⟨f, hfx⟩
    (Fin.cases ⟨A, hA⟩ (fun _ => ⟨κ, hκ⟩))), fun _ => ⟨a, hax⟩⟩
  let φ : UnarySchema 4 := { code := closedₛ mh_cut_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (b : L.Domain) : φ.denote ρ b ↔ Mh_cut_d κ A f a b.val := by
    apply (UnarySchema.read_open _ _ ρ b).trans
    exact (smem_delta_image_l I model ht (mh_cut_delta_l ..) (ρ.push b)).trans (mh_cut_sat_l hZF.1 ..)
  obtain_dep ⟨b, hb⟩ := selem_witness_l I hZF hω sub elem φ ρ η
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) ⟨⟨g, hgH⟩, (read ⟨g, hgH⟩).mpr hg⟩
  exact ⟨b.val, b.property, (read ⟨b.val, sub.subset b.val b.property⟩).mp hb⟩

/-- 消费同一张小值域常值表和同一个点 α，得到完整的低片段等式。 -/
theorem mh_eval_low_l {ω χ c d H R X S κ U A α Y J C : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hU : M.mem U X) (hA : M.mem A X) (hα : M.mem α κ)
    (filter : FilterZF.IsFilter_d (ℳ := M) κ U) (proper : FilterZF.Proper_d (ℳ := M) U)
    (family : ∀ f, M.mem f J ↔ M.mem f X ∧ Fn0_d κ A f) (table : Fn0_d J A C)
    (values : ∀ f a, Rd_entry_d f a C → Mf_value_d κ U f a)
    (common : ∀ f a, Rd_entry_d f a C → Rd_entry_d α a f)
    (eval : Mh_eval_d κ H X α Y) :
    ∀ y, M.mem y Y ∧ M.mem y A ↔ M.mem y X ∧ M.mem y A := by
  have ht := ZF.h_transitive_l I hZF hH
  have incl := eval.contains_l hZFC hω hχ hωχ hH model sub elem hκ hα
  intro y
  constructor
  · rintro ⟨hyY, hyA⟩
    obtain_dep ⟨f, hfx, hf, hfy⟩ := (eval y).mp hyY
    let L := smdl_structure_l I (R := R) model.1.2.1
    let N := smdl_structure_l I (R := S) sub.target.2.1
    let ρ : Env L 1 := ⟨fun _ => ⟨A, sub.subset A hA⟩, fun _ => ⟨A, sub.subset A hA⟩⟩
    let η : Env N 1 := ⟨fun _ => ⟨A, hA⟩, fun _ => ⟨A, hA⟩⟩
    let φ : UnarySchema 1 := { code := .mem 0 1 }
    have read (a : L.Domain) : φ.denote ρ a ↔ M.mem a.val A := by
      apply (UnarySchema.denote_iff φ ρ a).trans
      exact (smem_delta_image_l I model ht (.mem ..) (ρ.push a)).trans (Formula.satisfies_mem_iff ..)
    obtain_dep ⟨a, ha⟩ := selem_witness_l I hZF hω sub elem φ ρ η (fun _ => rfl)
      ⟨⟨y, (hf.bound_l hfy).2⟩, (read ⟨y, (hf.bound_l hfy).2⟩).mpr hyA⟩
    obtain_dep ⟨g, hgX, hg⟩ := mh_cut_mem_l hZFC hω hχ hωχ hH model sub elem hκ hA hfx a.property hf
      ((read ⟨a.val, sub.subset a.val a.property⟩).mp ha)
    obtain_dep ⟨b, hbA, hgb⟩ := table.2.1 g ((family g).mpr ⟨hgX, hg.1⟩)
    have hyb := (fn0_function_l (ZF.modelsKP hZF) hg.1).1.2 α y b
      (hg.2.1 α hα y hyA hfy) (common g b hgb)
    have hbX := mh_value_mem_l I hZF hω ht model sub elem hκ hU hgX filter proper hg.1 (values g b hgb)
    exact ⟨hyb.symm ▸ hbX, hyA⟩
  · exact fun h => ⟨incl y h.1, h.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
