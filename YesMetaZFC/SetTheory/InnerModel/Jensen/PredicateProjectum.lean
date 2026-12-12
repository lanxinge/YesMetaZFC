import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram

/-! # 单谓词结构的第一投影

通过实际 Σ₁ 码和内部有限参数列定义序数子集。整段序数用等号公式定义，
却不属于原传递结构，因此可在序数截面上分离并取首次失败。此处的载体
是已经给定的集合结构。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ra_s1_subset_d / ra_s1_subset_m (ω c X α C) in M using I :=
  ⟪∃ a n F r b s u i, Ss1_formula_d(ω, a, n, F, r) ∧ b ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s, b, X) ∧ u ∈ X ∧ i ∈ ω ∧
    ∀ x, x ∈ C ↔ x ∈ α ∧ Ssk_wit_d(ω, c, X, u, a, i, s, x)⟫

variable (k : M.Models KP) in
private set_predicate Ra_s1_missing_d / ra_s1_missing_m (ω c X α) in M using (kp_pair_l k) :=
  ⟪∃ C, C ∉ X ∧ Ra_s1_subset_d(ω, c, X, α, C)⟫

variable (k : M.Models KP) in
set_predicate Ra_pr1_d / ra_pr1_m (ω c X ρ) in M using k, (kp_pair_l k) :=
  ⟪KP.ord0_sat_l(ρ) ∧ Ra_s1_missing_d(ω, c, X, ρ) ∧ ∀ β ∈ ρ, ¬ Ra_s1_missing_d(ω, c, X, β)⟫

private theorem ra_s1_full_cut_l (Z : M.Models ZF) {ω c X A R δ : M.Domain} (hw : M.IsOmega ω)
    (h : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sub : M.MemberSubset δ X) :
    Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X δ δ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨e, he, heω⟩ := hw.1.1
  obtain_dep ⟨u, hu⟩ := h.1.2.1
  have emp := Structure.IsSequenceOfLength.empty I he
  have fe : M.IsSetFunctionFromTo I e e X := ⟨emp.2.1, emp.2.2, fun i hi => (he i hi).elim⟩
  obtain_dep ⟨f, hf, ff⟩ := senv_fill_exists_l I Z fe hu
  obtain_dep ⟨a, n, F, r, b, eq⟩ := sb_eq_formula_l I Z hw heω heω
  have hF := b.1.2.1
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  refine ⟨a, n, F, r, e, e, u, e, b.sigma1_l I, heω, fe, hu, heω, fun x => ⟨?_, And.left⟩⟩
  intro hx
  obtain_dep ⟨g, hg, gg⟩ := senv_update_exists_l I Z ff heω (sub x hx)
  have p := (hg.2 e x).mpr (.inl ⟨rfl, rfl⟩)
  have t := (sb_at_eq_l I Z hF hH eq hE ((hE g).mpr gg) p p).mpr rfl
  exact ⟨hx, (ssk_wit_decode_l I Z.1 heω fe hf hg).mpr ((satisfies_decode_l I Z.1 h.1 b.1 hE).mpr t)⟩

/-- 第一投影是原载体的序数截面内最小的 Σ₁ 分离失败点，允许等于截面的高度。 -/
theorem ra_pr1_exists_l (Z : M.Models ZF) {ω c X A R : M.Domain} (hw : M.IsOmega ω)
    (h : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tr : M.TransitiveSet X) :
    ∃ ρ, Ra_pr1_d (ZF.modelsKP Z) ω c X ρ ∧ M.MemberSubset ρ X := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨δ, od, memδ⟩ := KP.ordinal_part_l k tr
  have subδ x (hx : M.mem x δ) := ((memδ x).mp hx).1
  have no : ¬ M.mem δ X := fun hx => KP.mem_irrefl_d k δ ((memδ δ).mpr ⟨hx, od⟩)
  have fails : Ra_s1_missing_d k ω c X δ := ⟨δ, no, ra_s1_full_cut_l Z hw h subδ⟩
  obtain_dep ⟨a, oa, sa⟩ := KP.ordinal_successor_l k od
  let ψ : UnarySchema 3 := { code := closedₛ ra_s1_missing_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let v : Env M 3 := ⟨fun i => [X, c, ω].get i, fun _ => X⟩
  have sat x : ψ.denote v x ↔ Ra_s1_missing_d k ω c X x := by
    simp only [ψ, schema_read, ra_s1_missing_sat_l k Z.1]; rfl
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d Z ψ v a
  have memD x := (hD x).trans (and_congr_right fun _ => sat x)
  obtain_dep ⟨ρ, hρ, min⟩ := KP.mem_minimal_exists_d k ⟨δ, (memD δ).mpr ⟨sa.predecessor_mem, fails⟩⟩
  have ⟨ρa, miss⟩ := (memD ρ).mp hρ
  refine ⟨ρ, ⟨oa.mem ρa, miss, fun β hβ bad =>
    min β ((memD β).mpr ⟨oa.transitive ρ ρa β hβ, bad⟩) hβ⟩, ?_⟩
  rcases (sa ρ).mp ρa with lt | eq
  · exact fun x hx => subδ x (od.transitive ρ lt x hx)
  · exact fun x hx => subδ x ((eq x).mp hx)

theorem Ra_pr1_d.unique_l (k : M.Models KP) {ω c X ρ σ : M.Domain}
    (h : Ra_pr1_d k ω c X ρ) (g : Ra_pr1_d k ω c X σ) : ρ = σ := by
  rcases KP.ordinal_trichotomy_l k h.1 g.1 with e | lt | lt
  · exact e
  · exact (g.2.2 ρ lt h.2.1).elim
  · exact (h.2.2 σ lt g.2.1).elim

/-- 投影以下的 Σ₁ 分离可返回原载体中的实际子集。 -/
theorem Ra_pr1_d.separation_l (Z : M.Models ZF) {ω c X ρ β a n F r b s u i : M.Domain}
    (h : Ra_pr1_d (ZF.modelsKP Z) ω c X ρ) (lt : M.mem β ρ)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (hb : M.mem b ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b X) (hu : M.mem u X) (hi : M.mem i ω) :
    ∃ C, M.mem C X ∧ ∀ x, M.mem x C ↔ M.mem x β ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x := by
  classical
  let I := kp_pair_l (ZF.modelsKP Z)
  let φ : UnarySchema 7 := {
    code := closedₛ ssk_wit_m (𝒞 := kpair_convention_l) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let v : Env M 7 := ⟨fun j => [s, i, a, u, X, c, ω].get j, fun _ => X⟩
  have sat x : φ.denote v x ↔ Ssk_wit_d I ω c X u a i s x := by
    simp only [φ, schema_read, ssk_wit_sat_l I Z.1]; rfl
  obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d Z φ v β
  have read x := (hC x).trans (and_congr_right fun _ => sat x)
  exact ⟨C, Classical.byContradiction fun no => h.2.2 β lt ⟨C, no, a, n, F, r, b, s, u, i,
    ha, hb, hs, hu, hi, read⟩, read⟩

end YesMetaZFC.SetTheory.InnerModel
