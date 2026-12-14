import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullEvaluation
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 评价壳的真实新点与大小界

恒等函数由传递 Hχ 中的有界定义实际反射回旧壳，故评价点本身属于评价壳。
评价像的大小通过实际函数图及序数上的最小原像编号控制，只消耗 ZF。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mh_identity_native_d / mh_identity_m (κ f) in M satisfies mh_identity_read_l :=
  ⟪Fn0_d(κ, κ, f) ∧ ∀ ξ ∈ κ, esp_entry(ξ, ξ, f)⟫

theoremₛ mh_identity_delta_l {d} (κ f : Term d) : (mh_identity_m κ f).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..))

theoremₛ mh_identity_sat_l (hE : Extensional M) .. (ρ : Env M d) (κ f) :
    Formula.satisfies ρ (mh_identity_m κ f) ↔ Fn0_d (κ.eval ρ) (κ.eval ρ) (f.eval ρ) ∧
      ∀ ξ, M.mem ξ (κ.eval ρ) → Rd_entry_d ξ ξ (f.eval ρ) := by
  simp (disch := assumption) only [mh_identity_read_l, Mh_identity_native_d]

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 原壳中实际存在 κ 的恒等图；不把函数封闭性作为额外输入。 -/
theoremₛ mh_identity_mem_l {ω χ c d H R X S κ}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) : ∃ f, M.mem f X ∧ Fn0_d κ κ f ∧ ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ f := by
  have ht := ZF.h_transitive_l I hZF hH
  obtainₛ f, hf, graph := ⟪a ∈ κ ↦ b ∈ κ | a = b⟫ using I
  have id : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ f := fun ξ hξ => (graph ξ ξ).mpr ⟨hξ, rfl⟩
  have fn := fn0_of_function_l (ZF.modelsKP hZF) hf
  have hfH := ZFC.h_function_l hZFC hω hχ hωχ hH (sub.subset κ hκ)
    (fn0_function_l (ZF.modelsKP hZF) (fn.mono_target_l (ht κ (sub.subset κ hκ))))
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := S) sub.target.2.1
  let ρ : Env L 1 := ⟨fun _ => ⟨κ, sub.subset κ hκ⟩, fun _ => ⟨κ, sub.subset κ hκ⟩⟩
  let η : Env N 1 := ⟨fun _ => ⟨κ, hκ⟩, fun _ => ⟨κ, hκ⟩⟩
  let φ : UnarySchema 1 := { code := closedₛ mh_identity_m (.bound 1) .newest }
  have sat (g : L.Domain) : φ.denote ρ g ↔ Fn0_d κ κ g.val ∧ ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ g.val := by
    apply (UnarySchema.read_open _ _ ρ g).trans
    exact (smem_delta_image_l I model ht (mh_identity_delta_l ..) (ρ.push g)).trans (mh_identity_sat_l hZF.1 ..)
  obtain_dep ⟨g, hg⟩ := selem_witness_l I hZF hω sub elem φ ρ η (fun _ => rfl)
    ⟨⟨f, hfH⟩, (sat ⟨f, hfH⟩).mpr ⟨fn, id⟩⟩
  exact ⟨g.val, g.property, (sat ⟨g.val, sub.subset g.val g.property⟩).mp hg⟩

theoremₛ Mh_eval_d.point_l {ω χ c d H R X S κ α Y}
    (hω hχ hωχ hH model sub elem hκ) (hα : M.mem α κ) (eval : Mh_eval_d κ H X α Y) : M.mem α Y := by
  obtain_dep ⟨f, hfx, hf, id⟩ := mh_identity_mem_l hZFC hω hχ hωχ hH model sub elem hκ
  exact (eval α).mpr ⟨f, hfx, hf.mono_target_l ((ZF.h_transitive_l I hZF hH) κ (sub.subset κ hκ)), id α hα⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 有序数大小界的旧壳，其实际评价像保持同一个大小界；不调用选择公理。 -/
theoremₛ Mh_eval_d.small_l {κ H X α Y μ j} (hα : M.mem α κ) (hμ : M.IsOrdinal μ)
    (small : M.IsSetInjectionFromTo I j X μ) (eval : Mh_eval_d κ H X α Y) :
    M.CardinalLessOrEqual I Y μ := by
  obtainₛ J, members := ⟪f ∈ X | Fn0_d(κ, H, f)⟫
  obtainₛ e, he := ⟪J ↪ X⟫ using I via (fun f hf => ((members f).mp hf).1)
  have smallJ := ZF.exists_compositionInjection hZF I he small
  obtainₛ g, hg, graph := ⟪f ∈ J ↦ y ∈ Y | Rd_entry_d(α, y, f)⟫ using I
  case total => exact fun f hf => (((members f).mp hf).2.2.1 α hα).imp fun y hy => hy.2
  case unique =>
    exact fun f hf y z hy hz =>
      (fn0_function_l (ZF.modelsKP hZF) ((members f).mp hf).2).1.2 α y z hy hz
  case bound => exact fun f y hf hy => (eval y).mpr ⟨f, ((members f).mp hf).1, ((members f).mp hf).2, hy⟩
  apply ZF.ordinal_image_bound_l I hZF hμ smallJ hg
  intro y hy
  obtain_dep ⟨f, hfx, hf, edge⟩ := (eval y).mp hy
  have hfJ := (members f).mpr ⟨hfx, hf⟩
  exact ⟨f, hfJ, (graph f y).mpr ⟨hfJ, edge⟩⟩

/-- 小旧壳在正则 κ 中的序数迹有一个实际上界。 -/
theoremₛ mh_trace_bound_l {κ X μ j} (hκ : M.IsRegularCardinal I κ)
    (hμ : M.mem μ κ) (small) :
    ∃ β, M.mem β κ ∧ ∀ ξ, M.mem ξ X → M.mem ξ κ → ξ = β ∨ M.mem ξ β := by
  obtainₛ T, cap := ⟪z ∈ X | z ∈ κ⟫
  obtainₛ e, he := ⟪T ↪ X⟫ using I via (fun ξ hξ => ((cap ξ).mp hξ).1)
  have size := ZF.exists_compositionInjection hZF I he small
  obtain_dep ⟨β, hβ, bound⟩ := (ZF.small_subset_bounded_l I hZF hκ
    (fun ξ hξ => ((cap ξ).mp hξ).2) hμ size).exists_bound
  exact ⟨β, hβ, fun ξ hξX hξκ => bound ξ ((cap ξ).mpr ⟨hξX, hξκ⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
