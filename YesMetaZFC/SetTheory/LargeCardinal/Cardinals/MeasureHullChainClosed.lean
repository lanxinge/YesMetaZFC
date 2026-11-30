import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullFinite
import YesMetaZFC.SetTheory.Stationary.SupportProjection
import YesMetaZFC.SetTheory.Stationary.FullSyntax

/-! # 最终初等壳的实际有限元闭性

先反射已有函数图的唯一取值，再用全部内部有限参数列属于壳的已证结论，
证明初等壳在指定载体上的交迹对该载体上的实际有限元函数闭合。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}}

/-- 函数图及输入在初等壳中时，已有的唯一函数值也在壳中。 -/
theorem mh_function_value_mem_l (hZF : M.Models ZF) {ω c d H R X S D E f s x : M.Domain}
    (hω : M.IsOmega ω) (hH : M.TransitiveSet H)
    (model : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c H R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP hZF)) c d H R X S)
    (elem : Selem_d (kp_pair_l (ZF.modelsKP hZF)) ω c d)
    (hfX : M.mem f X) (hsX : M.mem s X) (hf : Fn0_d D E f) (hfx : Rd_entry_d s x f) : M.mem x X := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := S) sub.target.2.1
  have hfH := sub.subset f hfX
  have hsH := sub.subset s hsX
  have hxH := (rd_entry_transitive_l hH hfH hfx).2
  let ρ : Env L 2 := ⟨Fin.cases ⟨s, hsH⟩ (fun _ => ⟨f, hfH⟩), fun _ => ⟨s, hsH⟩⟩
  let η : Env N 2 := ⟨Fin.cases ⟨s, hsX⟩ (fun _ => ⟨f, hfX⟩), fun _ => ⟨s, hsX⟩⟩
  let φ : UnarySchema 2 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have read (y : L.Domain) : φ.denote ρ y ↔ Rd_entry_d s y.val f := by
    apply (UnarySchema.read_open _ _ ρ y).trans
    exact (smem_delta_image_l I model hH (rd_entry0_delta_l ..) (ρ.push y)).trans (rd_entry0_sat_l hZF.1 ..)
  obtain ⟨y, hy⟩ := selem_witness_l I hZF hω sub elem φ ρ η (fun i => by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl) ⟨⟨x, hxH⟩, (read ⟨x, hxH⟩).mpr hfx⟩
  have hfy := (read ⟨y.val, sub.subset y.val y.property⟩).mp hy
  have eq := hf.2.2 s (hf.bound_l hfx).1 y.val (hf.bound_l hfy).2 x (hf.bound_l hfx).2 hfy hfx
  exact eq ▸ y.property

/-- 任意实际内部有限元函数属于最终初等壳时，其载体迹是闭点。 -/
theorem mh_trace_closed_l (hZFC : M.Models ZFC) {ω χ c d H R X S V Q F Z : M.Domain}
    (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R X S)
    (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d)
    (hFX : M.mem F X) (hF : Fn0_d Q V F) (cap : Sp_inter_d V X Z) :
    Fs_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω F Z := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  intro n s x hn hs hfx
  have fs := (fn0_of_function_l (ZF.modelsKP hZF) hs).mono_target_l (fun y hy => ((cap y).mp hy).1)
  have hsX := mh_finite_mem_l hZFC hω hχ hωχ hH model sub elem hn fs
  have hxX := mh_function_value_mem_l hZF hω (ZF.h_transitive_l I hZF hH) model sub elem hFX hsX hF hfx
  exact (cap x).mpr ⟨hxX, (hF.bound_l hfx).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
