import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 任意内部集合的正则 H(χ) 环境

将给定对象与 ω 一起放入传递闭包，用内部选择取得序数大小界，再取其基数代表
的 Hartogs 后继。正则性已由实际小并计数证明，故入口没有额外的大基数前提。
-/

namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任意集合属于某个实际 H(χ)，其中 χ 是不可数正则基数。 -/
theoremₛ h_cover_l (hZFC : M.Models ZFC) {ω} (hω : M.IsOmega ω) (x : M.Domain) :
    ∃ χ H, M.IsRegularCardinal I χ ∧ M.mem ω χ ∧ H_d I χ H ∧ M.mem x H := by
  have hZF := models_zf_l hZFC
  letₛ a := ⟪{x, ω}⟫
  obtainₛ T from ZF.tc_exists_l I hZF a
  have hxT := hT.1 a hT.2.1 x ((ha x).mpr (Or.inl rfl))
  have hωT := hT.1 a hT.2.1 ω ((ha ω).mpr (Or.inr rfl))
  obtain_dep ⟨γ, F, hγ, hF, hf⟩ := ordinal_enum_l hZFC I T
  letₛ G := ⟪idₛ(γ)⟫ using I
  obtainₛ J from ZF.ordinal_image_bound_l I hZF hγ ⟨G, hG.1⟩ hF hf
  obtain_dep ⟨μ, hμ, _⟩ := ZF.ordinalCardinal_existsUnique hZF I hγ
  obtainₛ K from hμ.2.symm hZF I
  obtainₛ L, hL := ⟪K ∘ J⟫ via hJ, hK.1
  letₛ W := ⟪ω ↪ T⟫ using I via (hT.1 ω hωT)
  have hωμ := ZF.exists_compositionInjection hZF I hW hL
  obtainₛ χ from ZF.exists_hartogsNumber hZF I μ
  have hχr := hartogs_regular_l I hZFC hω ⟨hμ.1, hωμ⟩ hχ
  letₛ P := ⟪idₛ(μ)⟫ using I
  have hμχ := (hχ.2 μ hμ.1.1).mpr ⟨P, hP.1⟩
  have hωχ : M.mem ω χ := by
    rcases (ZF.omega_cardinal_l I hZF hω).eq_or_mem_of_cardinalLessOrEqual hZF I hμ.1 hωμ with he | he
    · exact he.symm ▸ hμχ
    · balance [hχ.1.transitive]
  obtainₛ H from ZF.h_exists_l I hZF hχr.isCardinal
  exact_pack ⟨χ, H, hχr, hωχ, hH, (hH x).mpr (ZF.hmem_of_transitive_l I hZF hT.1 hxT hμχ ⟨L, hL⟩)⟩

end YesMetaZFC.SetTheory.ZFC
