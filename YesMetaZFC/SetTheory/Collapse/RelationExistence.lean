import YesMetaZFC.SetTheory.Collapse.RelationRecursion
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph

/-! # KP 加分离下任意集合良基关系的实际坍塌

收集前驱的部分图、取并并添加下一值，随后把全部规范值收集成总图。
输出值域是传递集合；不要求关系外延，重复节点可坍塌为同一集合。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (kp : M.Models KP) (sep : Sep_schema_d M) {X R : M.Domain}
include kp sep

theorem wc_value_exists_l (hw : Wf_rel_d X R) {a} (ha : M.mem a X) : ∃ x, Wc_value_d X R a x := by
  let ρ : Env M 2 := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push R
  let φ : UnarySchema 2 := { code := closedₛ .existsE (wc_value_m (.bound 3) (.bound 2) (.bound 1) .newest) }
  have hφ a : φ.denote ρ a ↔ ∃ x, Wc_value_d X R a x := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, wc_value_sat_l kp.1]; rfl
  apply (hφ a).mp
  apply wf_rel_ind_sep_l sep hw φ ρ _ a ha
  intro a ha ih
  apply (hφ a).mpr
  let δ := ρ.push a
  let pred : Delta0UnarySchema 3 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  obtain ⟨D, hd⟩ := KP.separation_exists_d kp pred δ X
  have hD b : M.mem b D ↔ M.mem b X ∧ Rd_entry_d b a R := by
    simpa only [schema_read, pred, rd_entry0_sat_l kp.1] using! hd b
  let cover : Delta0BinarySchema 2 := {
    code := closedₛ .conj (wc_graph0_m (.bound 3) (.bound 2) .newest) (wc_row_m (.bound 1) .newest),
    delta0 := deltaₛ .conj (wc_graph0_delta_l ..) (wc_row_delta_l ..) }
  have hc b F : cover.toBinarySchema.denote ρ b F ↔ Wc_graph_d X R F ∧ ∃ y, Rd_entry_d b y F := by
    simp only [schema_eval, cover, Formula.satisfies_conj_iff, wc_graph0_sat_l kp.1, wc_row_sat_l kp.1]; rfl
  obtain ⟨C₀, hC₀⟩ := KP.collection_exists_d kp cover ρ D (fun b hb => by
    obtain ⟨x, F, hF, hbx⟩ := (hφ b).mp (ih b ((hD b).mp hb).1 ((hD b).mp hb).2)
    exact ⟨F, (hc b F).mpr ⟨hF, x, hbx⟩⟩)
  let valid : Delta0UnarySchema 2 := {
    code := closedₛ wc_graph0_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ wc_graph0_delta_l .. }
  obtain ⟨C, hC'⟩ := KP.separation_exists_d kp valid ρ C₀
  have hC F : M.mem F C ↔ M.mem F C₀ ∧ Wc_graph_d X R F :=
    (hC' F).trans (and_congr_right fun _ => readₛ wc_graph0_sat_l kp.1 (ρ.push F) _ _ _)
  obtain ⟨F, hF⟩ := KP.exists_union kp C
  have hg := wc_union_l kp.1 sep hw (fun G hG => ((hC G).mp hG).2) hF
  have total b (hb : M.mem b X) (hba : Rd_entry_d b a R) : ∃ y, Rd_entry_d b y F := by
    obtain ⟨G, hG, hh⟩ := hC₀ b ((hD b).mpr ⟨hb, hba⟩)
    obtain ⟨hg, y, hby⟩ := (hc b G).mp hh
    exact ⟨y, (wc_union_entry_l hF b y).mpr ⟨G, (hC G).mpr ⟨hG, hg⟩, hby⟩⟩
  obtain ⟨V, hV⟩ := rd_fun_exists_l kp .range F F F
  let η := (ρ.push F).push a
  let image : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (rd_entry0_m .newest (.bound 1) (.bound 3))),
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  have hi y : image.toUnarySchema.denote η y ↔ ∃ b, M.mem b X ∧ Rd_entry_d b a R ∧ Rd_entry_d b y F := by
    simp only [schema_eval, image, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l kp.1]; rfl
  obtain ⟨x, hx⟩ := KP.separation_exists_d kp image η V
  have he y : M.mem y x ↔ ∃ b, M.mem b X ∧ Rd_entry_d b a R ∧ Rd_entry_d b y F :=
    (hx y).trans ((and_congr_right fun _ => hi y).trans
      ⟨And.right, fun ⟨b, hb, hba, hby⟩ => ⟨(hV y).mpr ⟨b, hby⟩, b, hb, hba, hby⟩⟩)
  exact ⟨x, wc_adjoin_l sep hw kp hg ha ⟨total, he⟩⟩

/-- 总坍塌图、精确值域与传递性一次构造，不把其中任何一项作为前提。 -/
theorem wc_collapse_l (hw : Wf_rel_d X R) : ∃ T F, Fn0_d X T F ∧ Wc_graph_d X R F ∧
    (∀ x, M.mem x T ↔ ∃ a, Rd_entry_d a x F) ∧ M.TransitiveSet T := by
  let ρ : Env M 2 := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push R
  let φ : S1_binary 2 := ⟨{
    code := closedₛ .conj (wc_graph0_m (.bound 4) (.bound 3) .newest) (rd_entry0_m (.bound 2) (.bound 1) .newest),
    delta0 := deltaₛ .conj (wc_graph0_delta_l ..) (rd_entry0_delta_l ..) }⟩
  have hφ a x : φ.schema.denote ρ a x ↔ Wc_value_d X R a x := by
    simp only [schema_read, S1_binary.sat_l,φ,Formula.satisfies_conj_iff,wc_graph0_sat_l kp.1,rd_entry0_sat_l kp.1,Wc_value_d]
    rfl
  have total a (ha : M.mem a X) := (wc_value_exists_l kp sep hw ha).imp fun x hx => (hφ a x).mpr hx
  have unique a (_ : M.mem a X) x y hx hy := wc_value_unique_l kp.1 sep hw ((hφ a x).mp hx) ((hφ a y).mp hy)
  obtain ⟨T, hT⟩ := KP.s1_image_l kp φ ρ X total unique
  obtain ⟨F, fn, hf⟩ := s1_function_l kp φ ρ X T total unique (fun a ha x hx => (hT x).mpr ⟨a, ha, hx⟩)
  have entry a x : Rd_entry_d a x F ↔ M.mem a X ∧ Wc_value_d X R a x :=
    (hf a x).trans (and_congr_right fun _ => hφ a x)
  have range x : M.mem x T ↔ ∃ a, Rd_entry_d a x F := (hT x).trans
    (exists_congr fun a => ((and_congr_right fun _ => hφ a x).trans (entry a x).symm))
  refine ⟨T, F, fn, ⟨fun p hp => (fn.1 p hp).elim fun a ha => ha.2.elim fun b hb => ⟨a,b,hb.2⟩, ?_⟩, range, ?_⟩
  · intro a x hax
    obtain ⟨ha, hx⟩ := (entry a x).mp hax
    refine ⟨ha, fun b hb _ => (fn.2.1 b hb).imp fun _ h => h.2, fun y => ?_⟩
    exact (wc_value_equation_l kp.1 sep hw hx y).trans (exists_congr fun b => and_congr_right fun hb =>
      and_congr_right fun _ => ⟨fun hy => (entry b y).mpr ⟨hb, hy⟩, fun hy => ((entry b y).mp hy).2⟩)
  · intro x hx y hy
    obtain ⟨a, hax⟩ := (range x).mp hx
    obtain ⟨b, hb, _, hby⟩ := (wc_value_equation_l kp.1 sep hw ((entry a x).mp hax).2 y).mp hy
    exact (range y).mpr ⟨b, (entry b y).mpr ⟨hb, hby⟩⟩

omit kp sep in
/-- 任意实际全域坍塌图都反映内部良基性，供编码关系与模型间回拉使用。 -/
theorem wf_of_collapse_l (hZF : M.Models ZF) {T F} (fn : Fn0_d X T F) (hg : Wc_graph_d X R F) : Wf_rel_d X R := by
  intro Y hY hn
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry_m (.bound 1) .newest (.bound 2) }
  have hφ a x : φ.denote ρ a x ↔ Rd_entry_d a x F := readₛ rd_entry_sat_l hZF.1 _ _ _ _
  obtain ⟨Z, hZ⟩ := ZF.exists_functionalImageOn hZF φ ρ Y
    (fun a ha => (fn.2.1 a (hY a ha)).imp fun x hx => (hφ a x).mpr hx.2)
    (fun a ha x y hx hy => fn.2.2 a (hY a ha) x (fn.bound_l ((hφ a x).mp hx)).2
      y (fn.bound_l ((hφ a y).mp hy)).2 ((hφ a x).mp hx) ((hφ a y).mp hy))
  obtain ⟨a, ha⟩ := hn
  obtain ⟨x, _, hax⟩ := fn.2.1 a (hY a ha)
  obtain ⟨x, hx, hm⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨x, (hZ x).mpr ⟨a, ha, (hφ a x).mpr hax⟩⟩
  obtain ⟨a, ha, hax⟩ := (hZ x).mp hx
  refine ⟨a, ha, fun b hb hba => ?_⟩
  obtain ⟨y, _, hby⟩ := fn.2.1 b (hY b hb)
  exact hm y ((hZ y).mpr ⟨b, hb, (hφ b y).mpr hby⟩)
    (((hg.2 a x ((hφ a x).mp hax)).2.2 y).mpr ⟨b, hY b hb, hba, hby⟩)

end YesMetaZFC.SetTheory
