import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementaryWitness
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementaryProgram

section _merged_0_MeasureHullElementaryRepresentatives
/-! # 评价参数的实际函数代表

背景集合选择逐坐标选取原壳内的真实函数，得到一张外部赋值图。这里不声称
整张 ω 赋值属于 X；完整内部初等性本来就量化所有这样的实际赋值。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZFC

theorem mh_representatives_l {κ H X α Y D f : M.Domain} (eval : Mh_eval_d κ H X α Y)
    (params : Fn0_d D Y f) : ∃ g, Fn0_d D X g ∧ ∀ i a, Rd_entry_d i a g →
      Fn0_d κ H a ∧ ∀ y, Rd_entry_d i y f → Rd_entry_d α y a := by
  let ρ : Env M 4 := ⟨Fin.cases α (Fin.cases f (Fin.cases H (fun _ => κ))), fun _ => H⟩
  let φ : BinarySchema 4 := {
    code := closedₛ .conj (fn0_m (.bound 5) (.bound 4) .newest)
      (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 3) .newest (.bound 1)))) }
  have read i a : φ.denote ρ i a ↔ Fn0_d κ H a ∧ ∃ y, Rd_entry_d i y f ∧ Rd_entry_d α y a := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1]
    rfl
  obtain_dep ⟨g, fn, select⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := D) (Y := X) (fun i hi => by
    obtain_dep ⟨y, hy, hiy⟩ := params.2.1 i hi
    obtain_dep ⟨a, ha, fn, value⟩ := (eval y).mp hy
    exact ⟨a, ha, (read i a).mpr ⟨fn, y, hiy, value⟩⟩)
  refine ⟨g, fn0_of_function_l (ZF.modelsKP hZF) fn, fun i a hia => ?_⟩
  obtain_dep ⟨fa, y, hiy, hay⟩ := (read i a).mp (select i a hia)
  exact ⟨fa, fun z hiz => (fn0_function_l (ZF.modelsKP hZF) params).1.2 i y z hiy hiz ▸ hay⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureHullElementaryRepresentatives

section _merged_1_MeasureHullElementary
/-! # 实际评价壳的完整内部初等性

完整赋值逐坐标取得旧壳内的函数代表。实际内部程序逐坐标读取这些代表，
统一化回拉产生旧壳内的 κ 函数，其在 α 处的值就是评价壳中的原公式见证。
论证覆盖全部内部公式码和全部内部 ω 赋值，没有把 H(χ) 的真值码作为内部参数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem mh_eval_elementary_l {ω χ c d H R X S κ α Y : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκ : M.mem κ X) (hα : M.mem α κ) (eval : Mh_eval_d κ H X α Y) :
    ∃ d' S', Ssub_d I c d' H R Y S' ∧ Selem_d I ω c d' := by
  have trans := ZF.h_transitive_l I hZF hH
  have old := eval.contains_l hZFC hω hχ hωχ hH model sub elem hκ hα
  obtain_dep ⟨e, heX⟩ := sub.target.2.1
  obtain_dep ⟨d', S', subY⟩ := smdl_substructure_l I hZF model.1 eval.subset_l ⟨e, old e heX⟩
  obtain_dep ⟨C, codes⟩ := scode_exists_l I hZF hω
  refine ⟨d', S', subY, selem_of_tv_l I hZF subY codes ?_⟩
  rintro a i f ha hi params ⟨y, g, hy, update, truth⟩
  obtain_dep ⟨n, F, r, code⟩ := (codes a).mp ha
  obtain_dep ⟨b, hb, bound, hib, _⟩ := sbound_above_l I hZF hω code.2.1 hi hi
  have ir := KP.mem_irrefl_d (ZF.modelsKP hZF)
  have hbi : b ≠ i := fun eq => ir i (eq ▸ hib)
  obtain_dep ⟨m, G, k, build, read⟩ := mh_eval_program_l I hZF hω code.2.1 code.2.2 hb bound hb (ir b) (i := i)
  obtain_dep ⟨E, space⟩ := ZF.exists_functionSpace hZF I ω H
  obtain_dep ⟨p, pf, representatives⟩ := mh_representatives_l hZFC eval (fn0_of_function_l (ZF.modelsKP hZF) params)
  have pX := fn0_function_l (ZF.modelsKP hZF) pf
  have pH := pX.mono_target_l I sub.subset
  have fH := params.mono_target_l I eval.subset_l
  have hαH := trans κ (sub.subset κ hκ) α hα
  have transform z (hz : M.mem z H) q (uq : Senv_update_d I f i z q) :
      Sbin_d I H R E G m k b i p α z ↔ Ssat_d I H R E F n r q := by
    obtain_dep ⟨p₁, up₁, fp₁⟩ := senv_update_exists_l I hZF pH hb hαH
    obtain_dep ⟨p₂, up₂, fp₂⟩ := senv_update_exists_l I hZF fp₁ hi hz
    have fq := uq.function_l I fH hi hz
    have input := (up₂.2 b α).mpr (Or.inr ⟨hbi, (up₁.2 b α).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    have columns : Mh_columns_d I b i κ H α p₂ q := by
      intro v t w hv hvt hvw
      refine ⟨fun eq => ?_, fun hvi => ?_⟩
      · subst v
        have eqt := fp₂.1.2 i t z hvt ((up₂.2 i z).mpr (Or.inl ⟨rfl, rfl⟩))
        have eqw := fq.1.2 i w z hvw ((uq.2 i z).mpr (Or.inl ⟨rfl, rfl⟩))
        exact eqw.trans eqt.symm
      · have hvb : v ≠ b := fun eq => ir b (eq ▸ hv)
        have hvt₁ := ((up₂.2 v t).mp hvt).elim (fun h => (hvi h.1).elim) And.right
        have hvt₀ := ((up₁.2 v t).mp hvt₁).elim (fun h => (hvb h.1).elim) And.right
        have hvw₀ := ((uq.2 v w).mp hvw).elim (fun h => (hvi h.1).elim) And.right
        exact ⟨(representatives v t hvt₀).1, (representatives v t hvt₀).2 w hvw₀⟩
    exact (sbin_value_l I hZF.1 up₁ up₂).trans
      (read H R E c p₂ q κ α trans model space ((space p₂).mpr fp₂) ((space q).mpr fq) input columns)
  have witness : ∃ z, M.mem z H ∧ Sbin_d I H R E G m k b i p α z :=
    ⟨y, hy, (transform y hy g update).mpr ((satisfies_decode_l I hZF.1 model.1 code space).mp truth)⟩
  obtain_dep ⟨B, hBX, fn, select⟩ := mh_partial_uniform_mem_l hZFC hω hχ hωχ hH model sub elem space
    build.program build.root hb hi hbi pX hκ
  obtain_dep ⟨z, hzH, edge⟩ := fn.2.1 α hα
  have hzY := (eval z).mpr ⟨B, hBX, fn, edge⟩
  obtain_dep ⟨q, uq, _⟩ := senv_update_exists_l I hZF params hi hzY
  exact ⟨z, q, hzY, uq, (satisfies_decode_l I hZF.1 model.1 code space).mpr
    ((transform z hzH q uq).mp (select α z edge witness))⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureHullElementary
