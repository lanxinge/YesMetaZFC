import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallRangeFiber
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_MeasureHullConstants
/-! # 测度大纤维的常值真实回到旧初等壳

大纤维的判定改写为有界原公式。在传递大环境中该公式绝对，完整初等性把
其见证拉回旧壳；大纤维的唯一性再识别原常值。这里不要求旧壳传递，也不
把“常值属于旧壳”作为扩壳前提。正则 H(Θ) 是已有的实际大环境实例。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mh_fiber0_native_d / mh_fiber0_m (κ f c E) in M satisfies mh_fiber0_read_l :=
  ⟪E ⊆ κ ∧ ∀ x4 ∈ κ, x4 ∈ E ↔ esp_entry(x4, c, f)⟫

theorem mh_fiber0_delta_l {d} (κ f c E : Term d) : (mh_fiber0_m κ f c E).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..)))

theorem mh_fiber0_sat_l (hE : Extensional M) {d} (ρ : Env M d) (κ f c E : Term d) :
    Formula.satisfies ρ (mh_fiber0_m κ f c E) ↔
      Mf_fiber_d (κ.eval ρ) (f.eval ρ) (c.eval ρ) (E.eval ρ) := by
  simp (disch := assumption) only [mh_fiber0_read_l, Mh_fiber0_native_d]
  exact ⟨fun ⟨sub, h⟩ x => ⟨fun hx => ⟨sub x hx, (h x (sub x hx)).mp hx⟩,
      fun ⟨hx, edge⟩ => (h x hx).mpr edge⟩,
    fun h => ⟨fun x hx => ((h x).mp hx).1,
      fun x hx => (h x).trans ⟨And.right, fun edge => ⟨hx, edge⟩⟩⟩⟩

set_predicate Mh_value0_native_d / mh_value0_m (κ U f c) in M satisfies mh_value0_read_l :=
  ⟪∃ x4 ∈ U, mh_fiber0_sat_l(κ, f, c, x4)⟫

theorem mh_value0_delta_l {d} (κ U f c : Term d) : (mh_value0_m κ U f c).IsDelta0 :=
  .existsMem _ (mh_fiber0_delta_l ..)

theorem mh_value0_sat_l (hE : Extensional M) {d} (ρ : Env M d) (κ U f c : Term d) :
    Formula.satisfies ρ (mh_value0_m κ U f c) ↔
      Mf_value_d (κ.eval ρ) (U.eval ρ) (f.eval ρ) (c.eval ρ) := by
  simp (disch := assumption) only [mh_value0_read_l, Mh_value0_native_d, Mf_value_d]

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 唯一大纤维常值属于旧壳；只用大环境传递、原初等性与真滤子的有限交。 -/
theorem mh_value_mem_l (hZF : M.Models ZF) {ω c d H R X S κ U V f a : M.Domain}
    (hω : M.IsOmega ω) (hH : M.TransitiveSet H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hU : M.mem U X) (hfx : M.mem f X)
    (filter : FilterZF.IsFilter_d (ℳ := M) κ U) (proper : FilterZF.Proper_d (ℳ := M) U)
    (hf : Fn0_d κ V f) (value : Mf_value_d κ U f a) : M.mem a X := by
  have haH : M.mem a H := by
    obtain_dep ⟨E, hEU, fiber⟩ := value
    obtain_dep ⟨x, hx⟩ := proper E hEU
    exact (rd_entry_transitive_l hH (sub.subset f hfx) ((fiber x).mp hx).2).2
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := S) sub.target.2.1
  let ρ : Env L 3 := ⟨Fin.cases ⟨f, sub.subset f hfx⟩
    (Fin.cases ⟨U, sub.subset U hU⟩ (fun _ => ⟨κ, sub.subset κ hκ⟩)), fun _ => ⟨κ, sub.subset κ hκ⟩⟩
  let η : Env N 3 := ⟨Fin.cases ⟨f, hfx⟩ (Fin.cases ⟨U, hU⟩ (fun _ => ⟨κ, hκ⟩)), fun _ => ⟨κ, hκ⟩⟩
  let φ : UnarySchema 3 := { code := closedₛ mh_value0_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (x : L.Domain) : φ.denote ρ x ↔ Mf_value_d κ U f x.val := by
    apply (UnarySchema.read_open _ _ ρ x).trans
    exact (smem_delta_image_l I model hH (mh_value0_delta_l ..) (ρ.push x)).trans (mh_value0_sat_l hZF.1 ..)
  obtain_dep ⟨b, hb⟩ := selem_witness_l I hZF hω sub elem φ ρ η (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    ⟨⟨a, haH⟩, (read ⟨a, haH⟩).mpr value⟩
  have hbval := (read ⟨b.val, sub.subset b.val b.property⟩).mp hb
  exact hbval.unique_l filter proper hf value ▸ b.property

/-- 已实现的 H(Θ) 环境直接实例化上述常值回拉，不另添闭包字段。 -/
theorem mh_h_value_mem_l (hZF : M.Models ZF) {ω χ c d H R X S κ U V f a : M.Domain}
    (hω : M.IsOmega ω) (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hU : M.mem U X) (hfx : M.mem f X)
    (filter : FilterZF.IsFilter_d (ℳ := M) κ U) (proper : FilterZF.Proper_d (ℳ := M) U)
    (hf : Fn0_d κ V f) (value : Mf_value_d κ U f a) : M.mem a X :=
  mh_value_mem_l I hZF hω (ZF.h_transitive_l I hZF hH) model sub elem hκ hU hfx filter proper hf value

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureHullConstants

section _merged_1_MeasureHullEvaluation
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
  obtain_dep ⟨Y, hY⟩ := ZF.separation_exists_d hZF φ ρ H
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
  obtain_dep ⟨p, hp, hpf⟩ := hb
  obtain_dep ⟨q, hq, hqf⟩ := hc
  obtain_dep ⟨_, _, hp'⟩ := h.1 p hpf
  obtain_dep ⟨_, _, hq'⟩ := h.1 q hqf
  exact (kpair_injective_l M hp hp').2.trans (kpair_injective_l M hq hq').2.symm

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 旧壳中每个点都有旧壳内的真实 κ 常值函数。 -/
theorem mh_constant_mem_l {ω χ c d H R X S κ a : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (ha : M.mem a X) : ∃ f, M.mem f X ∧ Mh_const_d κ a f := by
  have ht := ZF.h_transitive_l I hZF hH
  obtain_dep ⟨f, hf, points⟩ := ZF.exists_constantFunction hZF I (source := κ) (sub.subset a ha)
  have hfH := ZFC.h_function_l hZFC hω hχ hωχ hH (sub.subset κ hκ) hf
  have hc : Mh_const_d κ a f := by
    refine ⟨fun p hp => ?_, fun ξ hξ => (points ξ a).mpr ⟨hξ, rfl⟩⟩
    obtain_dep ⟨ξ, y, hxy⟩ := hf.1.1 p hp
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
  obtain_dep ⟨g, hg⟩ := selem_witness_l I hZF hω sub elem φ ρ η (Fin.cases rfl (fun _ => rfl))
    ⟨⟨f, hfH⟩, (read ⟨f, hfH⟩).mpr hc⟩
  exact ⟨g.val, g.property, (read ⟨g.val, sub.subset g.val g.property⟩).mp hg⟩

theorem Mh_eval_d.contains_l {ω χ c d H R X S κ α Y : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hα : M.mem α κ) (eval : Mh_eval_d κ H X α Y) : M.MemberSubset X Y := by
  intro a ha
  obtain_dep ⟨f, hfx, hf⟩ := mh_constant_mem_l hZFC hω hχ hωχ hH model sub elem hκ ha
  exact (eval a).mpr ⟨f, hfx, hf.function_l (sub.subset a ha), hf.2 α hα⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureHullEvaluation
