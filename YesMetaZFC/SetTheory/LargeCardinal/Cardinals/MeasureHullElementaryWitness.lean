import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementaryUniform

/-! # 部分见证问题的实际总化

将任意内部公式 Ψ(x,y) 改成 Ψ(x,y)∨¬∃z Ψ(x,z)。无见证处任意源点可补值，
有见证处所选图必须满足原公式。总化仍是实际内部程序，不编码环境真谓词。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem mh_update_overwrite_l {f g h i x y : M.Domain}
    (u : Senv_update_d I f i x g) (v : Senv_update_d I g i y h) : Senv_update_d I f i y h := by
  refine ⟨v.1, fun j z => ?_⟩
  rw [v.2 j z, u.2 j z]
  by_cases hj : j = i <;> simp [hj]

theorem mh_update_replace_l {f g h i x y : M.Domain}
    (u : Senv_update_d I f i x g) (v : Senv_update_d I f i y h) : Senv_update_d I g i y h := by
  refine ⟨v.1, fun j z => ?_⟩
  rw [v.2 j z, u.2 j z]
  by_cases hj : j = i <;> simp [hj]

theorem mh_totalize_code_l (hZF : M.Models ZF) {ω n F r j : M.Domain}
    (hω : M.IsOmega ω) (program : Sfm_d I ω n F) (root : M.mem r n) (hj : M.mem j ω) :
    ∃ m G k, Sbuild_d I ω n F m G k ∧ ∀ H R E f i x y,
      M.IsFunctionSpace I E ω H → M.mem f E → M.mem i ω → M.mem x H → M.mem y H →
      (Sbin_d I H R E G m k i j f x y ↔ Sbin_d I H R E F n r i j f x y ∨
        ¬∃ z, M.mem z H ∧ Sbin_d I H R E F n r i j f x z) := by
  obtain ⟨m₁, G₁, k₁, b₁, read₁⟩ := sfm_ex_l I hZF hω program hj root
  obtain ⟨m₂, G₂, k₂, b₂, read₂⟩ := sfm_neg_l I hZF hω b₁.program b₁.root
  obtain ⟨m, G, k, b₃, read₃⟩ := sfm_or_l I hZF hω b₂.program (b₂.span r (b₁.span r root)) b₂.root
  refine ⟨m, G, k, (b₁.comp I b₂).comp I b₃, fun H R E f i x y space hf hi hx hy => ?_⟩
  obtain ⟨f₁, u₁, fn₁⟩ := senv_update_exists_l I hZF ((space f).mp hf) hi hx
  obtain ⟨f₂, u₂, fn₂⟩ := senv_update_exists_l I hZF fn₁ hj hy
  have hf₂ := (space f₂).mpr fn₂
  have exists_iff : (∃ z h, M.mem z H ∧ Senv_update_d I f₂ j z h ∧ Ssat_d I H R E F n r h) ↔
      ∃ z, M.mem z H ∧ Sbin_d I H R E F n r i j f x z := by
    constructor
    · rintro ⟨z, h, hz, update, truth⟩
      exact ⟨z, hz, f₁, h, u₁, mh_update_overwrite_l I u₂ update, truth⟩
    · rintro ⟨z, hz, truth⟩
      obtain ⟨h, update, truth⟩ := (sbin_update_l I hZF.1 u₁).mp truth
      exact ⟨z, h, hz, mh_update_replace_l I u₂ update, truth⟩
  apply (sbin_value_l I hZF.1 u₁ u₂).trans
  rw [read₃ H R E f₂ hf₂, ← b₂.sat_l I hZF b₁.program (b₁.span r root) H R E f₂,
    ← b₁.sat_l I hZF program root H R E f₂, read₂ H R E f₂ hf₂, read₁ H R E f₂ hf₂]
  exact or_congr (sbin_value_l I hZF.1 u₁ u₂).symm (not_congr exists_iff)

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "hZF" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 不预设逐点存在性：所得旧壳函数在每个有见证的点都选择真实见证。 -/
theorem mh_partial_uniform_mem_l {ω χ c d H R X S E F n r i j f D : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (space : M.IsFunctionSpace I E ω H) (program : Sfm_d I ω n F) (root : M.mem r n)
    (hi : M.mem i ω) (hj : M.mem j ω) (hij : i ≠ j)
    (params : M.IsSetFunctionFromTo I f ω X) (hD : M.mem D X) :
    ∃ B, M.mem B X ∧ Fn0_d D H B ∧ ∀ x y, Rd_entry_d x y B →
      (∃ z, M.mem z H ∧ Sbin_d I H R E F n r i j f x z) → Sbin_d I H R E F n r i j f x y := by
  obtain ⟨m, G, k, build, read⟩ := mh_totalize_code_l I hZF hω program root hj
  have hf := (space f).mpr (params.mono_target_l I sub.subset)
  have trans := ZF.h_transitive_l I hZF hH
  have total : Scollect_d I H R E G m k i j f D H := by
    intro x hx
    have hxH := trans D (sub.subset D hD) x hx
    by_cases exists' : ∃ z, M.mem z H ∧ Sbin_d I H R E F n r i j f x z
    · obtain ⟨z, hz, truth⟩ := exists'
      exact ⟨z, hz, (read H R E f i x z space hf hi hxH hz).mpr (Or.inl truth)⟩
    · obtain ⟨z, hz⟩ := model.1.2.1
      exact ⟨z, hz, (read H R E f i x z space hf hi hxH hz).mpr (Or.inr exists')⟩
  obtain ⟨B, hBX, fn, select⟩ := mh_uniform_mem_l hZFC hω hχ hωχ hH model sub elem space build.program build.root
    hi hj hij params hD total
  refine ⟨B, hBX, fn, fun x y edge exists' => ?_⟩
  exact ((read H R E f i x y space hf hi (trans D (sub.subset D hD) x (fn.bound_l edge).1)
    (fn.bound_l edge).2).mp (select x y edge)).elim id (fun h => (h exists').elim)

end YesMetaZFC.SetTheory.LargeCardinal
