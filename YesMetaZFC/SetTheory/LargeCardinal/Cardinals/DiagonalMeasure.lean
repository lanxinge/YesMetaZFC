import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 正规测度的实际对角交

对 κ 列测度一集合，若对角交的补集也有测度一，就将其中每一点送到
最小失败指标。正规性使这个回归图在一个大集上恒值，与相应列成员矛盾。
最小指标通过分离和基础公理构造，整张函数图通过替换构造，不使用选择。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule dm_entry := rd_entry0_sat_l

/-- ξ 在第 α 列失败，且 α 严格小于 ξ。 -/
set_predicate Dm_bad_d / dm_bad_m (U F ξ α) in M :=
  ⟪α ∈ ξ ∧ ∃ A ∈ U, dm_entry(α, A, F) ∧ ξ ∉ A⟫

/-- 正规超滤的 κ 列实际对角交有测度一；不需要再假设 κ 完备性。 -/
theoremₛ nm_diagonal_l (hZF : M.Models ZF) {κ U F} (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (normal : Nm_normal_d κ U)
    (hF : Fn0_d κ U F) :
    ∃ D, M.mem D U ∧ ∀ ξ, M.mem ξ D ↔ M.mem ξ κ ∧ Ed_all_d ξ U F ξ := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ D, diagonal := ⟪ξ ∈ κ | Ed_all_d(ξ, U, F, ξ)⟫
  refine ⟨D, ?_, diagonal⟩
  obtainₛ B, hB := ⟪z ∈ κ | z ∉ D⟫
  obtainₛ P, hP := ⟪𝒫(κ)⟫
  rcases FilterZF.maximal_decides_d (ZF.modelsKP hZF) hP hU
      (fun ξ hξ => ((diagonal ξ).mp hξ).1) hB with hDU | hBU
  · exact hDU
  · -- 在补集上逐点构造最小失败指标，其唯一性来自序数线性。
    have failure ξ (hξ : M.mem ξ B) : ∃ α, Dm_bad_d U F ξ α := by
      apply Classical.byContradiction
      intro h
      exact ((hB ξ).mp hξ).2 ((diagonal ξ).mpr ⟨((hB ξ).mp hξ).1,
        fun α hα A hAU hαA => Classical.byContradiction
          (fun hξA => h ⟨α, hα, A, hAU, hαA, hξA⟩)⟩)
    have least ξ (hξ : M.mem ξ B) : ∃ α, Dm_bad_d U F ξ α ∧
        ∀ β, M.mem β α → ¬ Dm_bad_d U F ξ β := by
      obtainₛ A, spec := ⟪α ∈ ξ | Dm_bad_d(U, F, ξ, α)⟫
      obtain ⟨α, ha⟩ := failure ξ hξ
      obtain_dep ⟨α, hα, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF)
        ⟨α, (spec α).mpr ⟨ha.1, ha⟩⟩
      exact ⟨α, ((spec α).mp hα).2, fun β hβα hb => minimal β ((spec β).mpr ⟨hb.1, hb⟩) hβα⟩
    have unique ξ α β (hξ : M.mem ξ κ)
        (ha : Dm_bad_d U F ξ α) (hb : Dm_bad_d U F ξ β)
        (mina : ∀ γ, M.mem γ α → ¬ Dm_bad_d U F ξ γ)
        (minb : ∀ γ, M.mem γ β → ¬ Dm_bad_d U F ξ γ) : α = β := by
      rcases Structure.IsOrdinal.trichotomy hZF.1 ((hκ.mem hξ).mem ha.1) ((hκ.mem hξ).mem hb.1)
          (KP.difference_exists_d (ZF.modelsKP hZF))
          (KP.intersection_exists_d (ZF.modelsKP hZF) α β) with eq | lt | gt
      · exact hZF.1.eq_of_same_members α β eq
      · exact (minb α lt ha).elim
      · exact (mina β gt hb).elim
    -- 补集外采用恒等值，将回归图扩为 κ→κ；不需要额外指定默认元素。
    obtainₛ f, hf, read := ⟪ξ ∈ κ ↦ α ∈ κ |
      (ξ ∈ B ∧ Dm_bad_d(U, F, ξ, α) ∧ ∀ β ∈ α, ¬ Dm_bad_d(U, F, ξ, β)) ∨ (ξ ∉ B ∧ ξ = α)⟫ using I
    case total =>
      intro ξ _
      by_cases hξ : M.mem ξ B
      · obtain ⟨α, hα⟩ := least ξ hξ
        exact ⟨α, (.inl ⟨hξ, hα⟩)⟩
      · exact ⟨ξ, (.inr ⟨hξ, rfl⟩)⟩
    case unique =>
      intro ξ hξ α β ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · balance [unique, ha.2.1, hb.2.1, ha.2.2, hb.2.2]
      · exact (hb.1 ha.1).elim
      · exact (ha.1 hb.1).elim
      · exact ha.2.symm.trans hb.2
    case bound =>
      intro ξ α hξ ha
      rcases ha with ha | ha
      · balance [hκ.transitive, ha.2.1.1]
      · exact ha.2 ▸ hξ
    have regressive ξ α (hξ : M.mem ξ B) (hξα : Rd_entry_d ξ α f) : M.mem α ξ := by
      rcases ((read ξ α).mp hξα).2 with ha | ha
      · exact ha.2.1.1
      · exact (ha.1 hξ).elim
    obtain_dep ⟨β, T, hβκ, hTU, fiber⟩ := normal B f hBU
      (fn0_of_function_l (ZF.modelsKP hZF) hf) regressive
    obtain_dep ⟨A, hAU, hβA⟩ := hF.2.1 β hβκ
    -- 常值纤维与第 β 列有共同点，该点同时属于且不属于同一个 A。
    obtain_dep ⟨C, hCU, hCT, hCA⟩ := hU.1.2.2.2 T A hTU hAU
    obtain ⟨ξ, hξ⟩ := hU.2.1 C hCU
    obtain ⟨hξB, hξβ⟩ := (fiber ξ).mp (hCT ξ hξ)
    rcases ((read ξ β).mp hξβ).2 with bad | outside
    · obtain_dep ⟨A', hA'U, hβA', hξA'⟩ := bad.2.1.2
      have eq := hF.2.2 β hβκ A' hA'U A hAU hβA' hβA
      exact (hξA' (eq.symm ▸ hCA ξ hξ)).elim
    · exact (outside.1 hξB).elim

/-- 实际二元关系的一个截面。 -/
set_predicate Dm_row_d / dm_row_m (κ R α A) in M :=
  ⟪∀ β, β ∈ A ↔ β ∈ κ ∧ dm_entry(α, β, R)⟫

/-- 任意实际二元关系有一个测度一齐性集，颜色对全部递增二元组一致。 -/
theoremₛ nm_pair_homogeneous_l (hZF) .. (hκ hU normal) (R : M.Domain) :
    ∃ H, M.mem H U ∧
      ((∀ α β, M.mem α H → M.mem β H → M.mem α β → Rd_entry_d α β R) ∨
       (∀ α β, M.mem α H → M.mem β H → M.mem α β → ¬ Rd_entry_d α β R)) := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ P, hP := ⟪𝒫(κ)⟫
  have row α : ∃ B, Dm_row_d κ R α B := by
    obtainₛ B, hB := ⟪β ∈ κ | rd_entry0_sat_l(α, β, R)⟫
    exact ⟨B, hB⟩
  have row_unique {α B C} (hb : Dm_row_d κ R α B) (hc : Dm_row_d κ R α C) : B = C :=
    hZF.1.eq_of_same_members B C (fun β => (hb β).trans (hc β).symm)
  -- 每一行有唯一的实际截面；按原 U 的判定，取截面或其精确补集。
  obtainₛ F, hf, read := ⟪α ∈ κ ↦ A ∈ U |
    ∃ B, Dm_row_d(κ, R, α, B) ∧ ((B ∈ U ∧ A = B) ∨ (B ∉ U ∧ ∀ β, β ∈ A ↔ β ∈ κ ∧ β ∉ B))⟫ using I
  case total =>
    intro α _
    obtain_dep ⟨B, hb⟩ := row α
    by_cases hBU : M.mem B U
    · exact ⟨B, ⟨B, hb, .inl ⟨hBU, rfl⟩⟩⟩
    · obtain_dep ⟨A, ha⟩ := KP.difference_exists_d (ZF.modelsKP hZF) B κ
      exact ⟨A, ⟨B, hb, .inr ⟨hBU, ha⟩⟩⟩
  case unique =>
    intro α _ A C ha hc
    obtain_dep ⟨B, hb, ha⟩ := ha
    obtain_dep ⟨B', hb', hc⟩ := hc
    have eq := row_unique hb' hb
    subst B'
    rcases ha with ha | ha <;> rcases hc with hc | hc
    · exact ha.2.trans hc.2.symm
    · exact (hc.1 ha.1).elim
    · exact (ha.1 hc.1).elim
    · exact hZF.1.eq_of_same_members A C (fun β => (ha.2 β).trans (hc.2 β).symm)
  case bound =>
    intro α A _ ha
    obtain_dep ⟨B, hb, ha⟩ := ha
    rcases ha with ha | ha
    · exact ha.2.symm ▸ ha.1
    · exact (FilterZF.maximal_decides_d (ZF.modelsKP hZF) hP hU
        (fun β hβ => ((hb β).mp hβ).1) ha.2).elim (fun h => (ha.1 h).elim) id
  have hF := fn0_of_function_l (ZF.modelsKP hZF) hf
  obtain_dep ⟨D, hDU, diagonal⟩ := nm_diagonal_l hZF hκ hU normal hF
  -- 正色行本身形成内部集合 Z；同一个超滤决定最后保留哪种颜色。
  obtainₛ Z, positive := ⟪α ∈ κ | ∃ B ∈ U, Dm_row_d(κ, R, α, B)⟫
  have color α β A (hαA : Rd_entry_d α A F) (hβA : M.mem β A) :
      M.mem α Z ↔ Rd_entry_d α β R := by
    obtain_dep ⟨B, hb, ha⟩ := ((read α A).mp hαA).2
    rcases ha with ha | ha
    · have hαZ := (positive α).mpr ⟨(hF.bound_l hαA).1, B, ha.1, hb⟩
      exact ⟨fun _ => ((hb β).mp (ha.2 ▸ hβA)).2, fun _ => hαZ⟩
    · have hαZ : ¬ M.mem α Z := by
        intro h
        obtain_dep ⟨_, C, hCU, hc⟩ := (positive α).mp h
        exact ha.1 (row_unique hc hb ▸ hCU)
      have hR : ¬ Rd_entry_d α β R := fun h => ((ha.2 β).mp hβA).2
        ((hb β).mpr ⟨((ha.2 β).mp hβA).1, h⟩)
      exact ⟨fun h => (hαZ h).elim, fun h => (hR h).elim⟩
  obtainₛ W, hw := ⟪z ∈ κ | z ∉ Z⟫
  rcases FilterZF.maximal_decides_d (ZF.modelsKP hZF) hP hU
      (fun α hα => ((positive α).mp hα).1) hw with hZU | hWU
  · obtainₛ H, hH := ⟪z ∈ D | z ∈ Z⟫
    refine ⟨H, FilterZF.inter_mem_d hU.1 hDU hZU hH, .inl ?_⟩
    intro α β hα hβ hαβ
    obtain_dep ⟨A, hAU, hαA⟩ := hF.2.1 α ((diagonal α).mp ((hH α).mp hα).1).1
    exact (color α β A hαA (((diagonal β).mp ((hH β).mp hβ).1).2 α hαβ A hAU hαA)).mp
      ((hH α).mp hα).2
  · obtainₛ H, hH := ⟪z ∈ D | z ∈ W⟫
    refine ⟨H, FilterZF.inter_mem_d hU.1 hDU hWU hH, .inr ?_⟩
    intro α β hα hβ hαβ hr
    obtain_dep ⟨A, hAU, hαA⟩ := hF.2.1 α ((diagonal α).mp ((hH α).mp hα).1).1
    exact ((hw α).mp ((hH α).mp hα).2).2
      ((color α β A hαA (((diagonal β).mp ((hH β).mp hβ).1).2 α hαβ A hAU hαA)).mpr hr)

end YesMetaZFC.SetTheory.LargeCardinal
