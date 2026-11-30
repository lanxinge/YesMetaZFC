import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallRangeFiber
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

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
    obtain ⟨E, hEU, fiber⟩ := value
    obtain ⟨x, hx⟩ := proper E hEU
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
  obtain ⟨b, hb⟩ := selem_witness_l I hZF hω sub elem φ ρ η (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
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
