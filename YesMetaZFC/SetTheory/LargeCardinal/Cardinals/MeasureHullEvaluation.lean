import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullConstants
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 测度扩壳的实际评价集合

先在 H(χ) 中造函数图，再由原初等性拉回旧壳。评价集合通过分离存在，
其定义只量化旧壳内的真实 κ 定义域函数，不预设任何闭包或初等性字段。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule mhe_fn := fn0_sat_l
set_predicate_rule mhe_entry := rd_entry0_sat_l

set_predicate Mh_eval_d / mh_eval_m (κ H X α Y) in M :=
  ⟪∀ y, y ∈ Y ↔ ∃ f ∈ X, mhe_fn(κ, H, f) ∧ mhe_entry(α, y, f)⟫

theorem mh_eval_exists_l (hZF : M.Models ZF) (κ H X α : M.Domain) :
    ∃ Y, Mh_eval_d κ H X α Y := by
  let ρ : Env M 4 := ⟨Fin.cases α (Fin.cases X (Fin.cases H (fun _ => κ))), fun _ => H⟩
  let φ : UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (fn0_m (.bound 5) (.bound 4) .newest) (rd_entry0_m (.bound 2) (.bound 1) .newest)) }
  have read y : φ.denote ρ y ↔ ∃ f, M.mem f X ∧ Fn0_d κ H f ∧ Rd_entry_d α y f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1]
    rfl
  obtain ⟨Y, hY⟩ := ZF.separation_exists_d hZF φ ρ H
  refine ⟨Y, fun y => (hY y).trans ?_⟩
  exact ⟨fun h => (read y).mp h.2, fun h =>
    ⟨h.elim fun _ h => (h.2.1.bound_l h.2.2).2, (read y).mpr h⟩⟩

theorem Mh_eval_d.subset_l {κ H X α Y : M.Domain} (h : Mh_eval_d κ H X α Y) :
    M.MemberSubset Y H := fun y hy => ((h y).mp hy).elim fun _ hf => (hf.2.1.bound_l hf.2.2).2

set_predicate_rule mhe_pair := kpair0_sat_l

set_predicate Mh_const_d / mh_const_m (κ a f) in M :=
  ⟪(∀ p ∈ f, ∃ ξ ∈ κ, mhe_pair(p, ξ, a)) ∧ ∀ ξ ∈ κ, mhe_entry(ξ, a, f)⟫

theorem mh_const_delta_l {d} (κ a f : Term d) : (mh_const_m κ a f).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (kpair0_delta_l ..))) (.forallMem _ (rd_entry0_delta_l ..))

theorem Mh_const_d.function_l {κ H a f : M.Domain} (h : Mh_const_d κ a f) (ha : M.mem a H) :
    Fn0_d κ H f := by
  refine ⟨fun p hp => (h.1 p hp).imp fun ξ hξ => ⟨hξ.1, a, ha, hξ.2⟩,
    fun ξ hξ => ⟨a, ha, h.2 ξ hξ⟩, ?_⟩
  intro ξ _ b _ c _ hb hc
  obtain ⟨p, hp, hpf⟩ := hb
  obtain ⟨q, hq, hqf⟩ := hc
  obtain ⟨_, _, hp'⟩ := h.1 p hpf
  obtain ⟨_, _, hq'⟩ := h.1 q hqf
  exact (kpair_injective_l M hp hp').2.trans (kpair_injective_l M hq hq').2.symm

variable (hZFC : M.Models ZFC)
local notation "hZF" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 旧壳中每个点都有旧壳内的真实 κ 常值函数。 -/
theorem mh_constant_mem_l {ω χ c d H R X S κ a : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (ha : M.mem a X) : ∃ f, M.mem f X ∧ Mh_const_d κ a f := by
  have ht := ZF.h_transitive_l I hZF hH
  obtain ⟨f, hf, points⟩ := ZF.exists_constantFunction hZF I (source := κ) (sub.subset a ha)
  have hfH := ZFC.h_function_l hZFC hω hχ hωχ hH (sub.subset κ hκ) hf
  have hc : Mh_const_d κ a f := by
    refine ⟨fun p hp => ?_, fun ξ hξ => (points ξ a).mpr ⟨hξ, rfl⟩⟩
    obtain ⟨ξ, y, hxy⟩ := hf.1.1 p hp
    have h := (points ξ y).mp ⟨p, hxy, hp⟩
    exact ⟨ξ, h.1, h.2 ▸ hxy⟩
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := S) sub.target.2.1
  let ρ : Env L 2 := ⟨Fin.cases ⟨a, sub.subset a ha⟩ (fun _ => ⟨κ, sub.subset κ hκ⟩), fun _ => ⟨a, sub.subset a ha⟩⟩
  let η : Env N 2 := ⟨Fin.cases ⟨a, ha⟩ (fun _ => ⟨κ, hκ⟩), fun _ => ⟨a, ha⟩⟩
  let φ : UnarySchema 2 := { code := closedₛ mh_const_m (.bound 2) (.bound 1) .newest }
  have read (g : L.Domain) : φ.denote ρ g ↔ Mh_const_d κ a g.val := by
    apply (UnarySchema.read_open _ _ ρ g).trans
    exact (smem_delta_image_l I model ht (mh_const_delta_l ..) (ρ.push g)).trans (mh_const_sat_l hZF.1 ..)
  obtain ⟨g, hg⟩ := selem_witness_l I hZF hω sub elem φ ρ η (Fin.cases rfl (fun _ => rfl))
    ⟨⟨f, hfH⟩, (read ⟨f, hfH⟩).mpr hc⟩
  exact ⟨g.val, g.property, (read ⟨g.val, sub.subset g.val g.property⟩).mp hg⟩

theorem Mh_eval_d.contains_l {ω χ c d H R X S κ α Y : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hα : M.mem α κ) (eval : Mh_eval_d κ H X α Y) : M.MemberSubset X Y := by
  intro a ha
  obtain ⟨f, hfx, hf⟩ := mh_constant_mem_l hZFC hω hχ hωχ hH model sub elem hκ ha
  exact (eval a).mpr ⟨f, hfx, hf.function_l (sub.subset a ha), hf.2 α hα⟩

end YesMetaZFC.SetTheory.LargeCardinal
