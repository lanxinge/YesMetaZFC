import YesMetaZFC.SetTheory.Cumulative

/-! # 任意内部累积层族之并

收集各层的序数指标并取上确界，所得层精确等于原族的并。指标和族可以为空，
不要求给定枚举、共尾性或外部良基性。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ ZF.v_union_l (hZF : M.Models ZF) {C X} (hX : M.IsUnionOf X C)
    (hC : ∀ Y, M.mem Y C → ∃ α, V_d I α Y) : ∃ α, V_d I α X := by
  obtainₛ D, hD := ⟪∀ Y ∈ C, ∃ α ∈ D, V_d(α, Y)⟫
  obtainₛ S, hS := ⟪α ∈ D | ∃ Y ∈ C, v_sat_l(α, Y)⟫ using I
  obtainₛ δ, hδ := ⟪⋃S⟫
  have hδo := Structure.IsOrdinal.of_union (modelsKP hZF) hδ (fun α hα =>
    ((hS α).mp hα).2.elim fun Y hY => v_ordinal_l I hY.2)
  obtain ⟨V, hV⟩ := v_exists_l I hZF hδo
  have he : X = V := hZF.1.eq_of_same_members X V (fun x => by
    constructor
    · intro hx
      obtain_dep ⟨Y, hYC, hxY⟩ := (hX x).mp hx
      obtain_dep ⟨α, hαD, hαY⟩ := hD Y hYC
      have hαS := (hS α).mpr ⟨hαD, Y, hYC, hαY⟩
      exact v_mono_l I hZF hαY hV (fun i hi => (hδ i).mpr ⟨α, hαS, hi⟩) x hxY
    · intro hx
      obtain_dep ⟨β, W, hβ, hW, hxW⟩ := (v_unfold_l I hZF hV x).mp hx
      obtain_dep ⟨α, hαS, hβα⟩ := (hδ β).mp hβ
      obtain_dep ⟨Y, hYC, hY⟩ := ((hS α).mp hαS).2
      exact (hX x).mpr ⟨Y, hYC, (v_unfold_l I hZF hY x).mpr ⟨β, W, hβα, hW, hxW⟩⟩)
  exact ⟨δ, he.symm ▸ hV⟩

end YesMetaZFC.SetTheory
