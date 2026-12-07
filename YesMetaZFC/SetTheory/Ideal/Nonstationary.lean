import YesMetaZFC.SetTheory.Ideal.Dual
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Omega

/-! # 非平稳理想与 Fodor 引理

在任意结构中定义闭无界滤子与非平稳理想，并在纯 ZF 中证明其对偶、理想性与有界性，
在 ZFC 中用均匀化与对角交证明 κ-完备性与 Fodor 回归引理，最后构造 ω₁ = h(ω) 上的
真实正规非平稳理想实例。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- κ 上的闭无界滤子：至少包含一条 κ-club 的子集族。 -/
set_predicate Oc_club_filter_d / oc_club_filter_m (κ F) in M :=
  ⟪∀ A, A ∈ F ↔ A ⊆ κ ∧ ∃ C, Oc_club_d(κ, C) ∧ C ⊆ A⟫

/-- κ 上的非平稳理想：存在与之不相交的 κ-club 的子集族。 -/
set_predicate Ns_ideal_d / ns_ideal_m (κ J) in M :=
  ⟪∀ A, A ∈ J ↔ A ⊆ κ ∧ ∃ C, Oc_club_d(κ, C) ∧ ∀ α ∈ A, ¬ α ∈ C⟫

section PureZF

theorem oc_club_filter_exists_l (hZF : M.Models ZF) (κ : M.Domain) :
    ∃ F, Oc_club_filter_d κ F := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.conj (oc_club_m (.bound 2) .newest) (Formula.subset .newest (.bound 1))) }
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ
  obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨F, fun A => (hF A).trans (and_congr (hP A) ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    oc_club_sat_l, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
    Term.eval_bound_one_push, Term.eval_bound_two_push]
  rfl

/-- 形成非平稳理想只需该序数的实际幂集与相应实例的分离。 -/
theorem ns_ideal_of_power_l (sep : Sep_schema_d M) {κ P : M.Domain}
    (hP : M.IsPowerSetOf P κ) : ∃ J, Ns_ideal_d κ J := by
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.conj (oc_club_m (.bound 2) .newest)
      (Formula.forallMem (.bound 1) (.neg (.mem .newest (.bound 1))))) }
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ
  obtain_dep ⟨J, hJ⟩ := sep φ ρ P
  refine ⟨J, fun A => (hJ A).trans (and_congr (hP A) ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    oc_club_sat_l, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
    Term.eval_bound_two_push]
  rfl

theorem ns_ideal_exists_l (hZF : M.Models ZF) (κ : M.Domain) : ∃ J, Ns_ideal_d κ J := by
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet hZF κ
  exact ns_ideal_of_power_l (ZF.separates_l hZF) hP

/-- 非平稳理想正是闭无界滤子的对偶理想。 -/
theorem ns_dual_l (hZF : M.Models ZF) {κ F J : M.Domain}
    (hF : Oc_club_filter_d κ F) (hJ : Ns_ideal_d κ J) : Id_dual_d κ F J := by
  intro A
  refine (hJ A).trans ⟨fun ⟨hA, C, hC, hav⟩ => ?_, fun ⟨hA, B, hBF, hB⟩ => ?_⟩
  · obtain_dep ⟨B, hB⟩ := KP.difference_exists_d (ZF.modelsKP hZF) A κ
    exact ⟨hA, B, (hF B).mpr ⟨fun x hx => ((hB x).mp hx).1, C, hC,
      fun x hxC => (hB x).mpr ⟨hC.1.1 x hxC, fun hxA => hav x hxA hxC⟩⟩, hB⟩
  · obtain_dep ⟨_, C, hC, hCB⟩ := (hF B).mp hBF
    exact ⟨hA, C, hC, fun x hxA hxC => ((hB x).mp (hCB x hxC)).2 hxA⟩

theorem ns_pos_iff_stationary_l {κ J : M.Domain} (hJ : Ns_ideal_d κ J) (S : M.Domain) :
    Id_pos_d κ J S ↔ Oc_stationary_d κ S := by
  classical
  constructor
  · rintro ⟨hS, hnS⟩
    refine ⟨hS, fun C hC => Classical.byContradiction fun hne => hnS ?_⟩
    exact (hJ S).mpr ⟨hS, C, hC, fun α hα hαC => hne ⟨α, hα, hαC⟩⟩
  · rintro ⟨hS, hst⟩
    refine ⟨hS, fun hSJ => ?_⟩
    obtain_dep ⟨_, C, hC, hav⟩ := (hJ S).mp hSJ
    obtain_dep ⟨α, hαS, hαC⟩ := hst C hC
    exact hav α hαS hαC

theorem ns_is_ideal_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω κ J : M.Domain} (hω : M.IsOmega ω)
    (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ) (hJ : Ns_ideal_d κ J) :
    Id_ideal_d κ J := by
  obtain_dep ⟨o, ho⟩ := KP.exists_empty (ZF.modelsKP hZF)
  refine ⟨⟨fun A hA => ((hJ A).mp hA).1, ⟨o, ho, (hJ o).mpr ?_⟩,
      fun A B hA hBA => (hJ B).mpr ?_, fun A B hA hB => ?_⟩, ?_⟩
  · exact ⟨fun x hx => (ho x hx).elim, κ, oc_self_club_l hκ.isLimitOrdinal,
      fun α hα _ => ho α hα⟩
  · obtain_dep ⟨hAκ, C, hC, hav⟩ := (hJ A).mp hA
    exact ⟨fun x hx => hAκ x (hBA x hx), C, hC, fun α hα => hav α (hBA α hα)⟩
  · obtain_dep ⟨U, hU⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) A B
    obtain_dep ⟨hAκ, C₀, hC₀, hav₀⟩ := (hJ A).mp hA
    obtain_dep ⟨hBκ, C₁, hC₁, hav₁⟩ := (hJ B).mp hB
    obtain_dep ⟨C, hC, hCC⟩ := oc_inter_club_l I hZF hω hωκ hκ hC₀ hC₁
    refine ⟨U, (hJ U).mpr ⟨fun x hx => ((hU x).mp hx).elim (hAκ x) (hBκ x), C, hC,
      fun α hα hαC => ?_⟩, hU⟩
    rcases (hU α).mp hα with hαA | hαB
    · exact hav₀ α hαA ((hCC α).mp hαC).1
    · exact hav₁ α hαB ((hCC α).mp hαC).2
  · intro hκJ
    obtain_dep ⟨_, C, hC, hav⟩ := (hJ κ).mp hκJ
    obtain_dep ⟨α, hακ, hαC⟩ := (oc_stationary_self_l hκ.isLimitOrdinal).2 C hC
    exact hav α hακ hαC

theorem ns_nonprincipal_l (hKP : M.Models KP) {κ J : M.Domain}
    (hκ : M.IsLimitOrdinal κ) (hJ : Ns_ideal_d κ J) : Id_nonprincipal_d κ J := by
  intro x hxκ
  obtain_dep ⟨s, hs⟩ := KP.exists_singleton hKP x
  obtain_dep ⟨C, hC, spec⟩ := oc_tail_club_l hKP hκ hxκ
  refine ⟨s, (hJ s).mpr ⟨fun y hy => (hs y).mp hy ▸ hxκ, C, hC, fun α hαs hαC => ?_⟩, hs⟩
  have h1 := ((hs α).mp hαs).symm ▸ hαC
  exact KP.mem_irrefl_d hKP x ((spec x).mp h1).2

theorem ns_bounded_l (hKP : M.Models KP) {κ J : M.Domain}
    (hκ : M.IsLimitOrdinal κ) (hJ : Ns_ideal_d κ J) : Id_bounded_d κ J := by
  intro α hακ
  obtain_dep ⟨C, hC, spec⟩ := oc_tail_club_l hKP hκ hακ
  refine (hJ α).mpr ⟨hκ.1.transitive α hακ, C, hC, fun β hβα hβC => ?_⟩
  have hαβ := ((spec β).mp hβC).2
  exact KP.mem_irrefl_d hKP α ((hκ.1.mem hακ).transitive β hβα α hαβ)

end PureZF

section ZFC

theorem ns_complete_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {ω κ J : M.Domain} (hω : M.IsOmega ω)
    (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ) (hJ : Ns_ideal_d κ J) :
    Id_complete_d κ κ J := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let J₀ := kp_pair_l hKP
  intro δ F hδκ hF
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ).push F
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (oc_club_m (.bound 3) .newest) (.existsE
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
        (Formula.forallMem .newest (.neg (.mem .newest (.bound 2)))))) }
  have hφ i C : φ.denote ρ i C ↔ Oc_club_d κ C ∧
      ∃ A, Rd_entry_d i A F ∧ ∀ α, M.mem α A → ¬ M.mem α C := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, oc_club_sat_l,
      Formula.satisfies_exists_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨G, hG, hGsat⟩ := ZFC.uniformize_formula_l J₀ hZFC φ ρ (X := δ) (Y := P) (fun i hi => by
    obtain_dep ⟨A, hAJ, hiA⟩ := hF.2.1 i hi
    obtain_dep ⟨_, C, hC, hav⟩ := (hJ A).mp hAJ
    exact ⟨C, (hP C).mpr hC.1.1, (hφ i C).mpr ⟨hC, A, hiA, hav⟩⟩)
  have hG0 : Fn0_d δ P G := fn0_of_function_l hKP hG
  obtain_dep ⟨C, hC, specC⟩ := oc_small_inter_club_l I hZF hω hωκ hκ hδκ hG0 (fun i Ci hi => by
    have ⟨_, hCi⟩ := hG0.bound_l hi
    exact ((hφ i Ci).mp (hGsat i Ci hi)).1)
  let ψ : UnarySchema 2 := {
    code := closedₛ .existsE (.existsE (.conj (.mem (.bound 1) (.bound 4))
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)))) }
  let ρψ : Env M 2 := ((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push δ).push F
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF ψ ρψ κ
  have specB x : M.mem x B ↔ M.mem x κ ∧ ∃ i A, M.mem i δ ∧ Rd_entry_d i A F ∧ M.mem x A := by
    refine (hB x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
      Term.eval_bound_four_push]
    rfl
  refine ⟨B, (hJ B).mpr ⟨fun x hx => ((specB x).mp hx).1, C, hC, fun x hxB hxC => ?_⟩, specB⟩
  obtain_dep ⟨_, i, A, hiδ, hiA, hxA⟩ := (specB x).mp hxB
  obtain_dep ⟨Ci, _, hiCi⟩ := hG0.2.1 i hiδ
  have ⟨_, A', hiA', hav⟩ := (hφ i Ci).mp (hGsat i Ci hiCi)
  have hAA' : A = A' := hF.2.2 i hiδ A (hF.bound_l hiA).2 A' (hF.bound_l hiA').2 hiA hiA'
  exact hav x (hAA' ▸ hxA) (((specC x).mp hxC).2 i Ci hiCi)

/-- ZFC 中非平稳理想对 κ-对角并封闭。 -/
theorem ns_diag_union_mem_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {ω κ J F D : M.Domain} (hω : M.IsOmega ω)
    (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ) (hJ : Ns_ideal_d κ J)
    (hF : Fn0_d κ J F) (hD : Id_diag_union_d κ F D) : M.mem D J := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let J₀ := kp_pair_l hKP
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ).push F
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (oc_club_m (.bound 3) .newest) (.existsE
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
        (Formula.forallMem .newest (.neg (.mem .newest (.bound 2)))))) }
  have hφ ξ C : φ.denote ρ ξ C ↔ Oc_club_d κ C ∧
      ∃ A, Rd_entry_d ξ A F ∧ ∀ α, M.mem α A → ¬ M.mem α C := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, oc_club_sat_l,
      Formula.satisfies_exists_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨G, hG, hGsat⟩ := ZFC.uniformize_formula_l J₀ hZFC φ ρ (X := κ) (Y := P) (fun ξ hξ => by
    obtain_dep ⟨A, hAJ, hξA⟩ := hF.2.1 ξ hξ
    obtain_dep ⟨_, C, hC, hav⟩ := (hJ A).mp hAJ
    exact ⟨C, (hP C).mpr hC.1.1, (hφ ξ C).mpr ⟨hC, A, hξA, hav⟩⟩)
  have hG0 : Fn0_d κ P G := fn0_of_function_l hKP hG
  obtain_dep ⟨C, hC, specC⟩ := oc_diagonal_club_l I hZF hω hωκ hκ hG0 (fun ξ Cξ hξ =>
    ((hφ ξ Cξ).mp (hGsat ξ Cξ hξ)).1)
  refine (hJ D).mpr ⟨fun α hα => ((hD α).mp hα).1, C, hC, fun α hαD hαC => ?_⟩
  obtain_dep ⟨hακ, ξ, A, hξα, hξA, hαA⟩ := (hD α).mp hαD
  have hξκ := hκ.isCardinal.1.transitive α hακ ξ hξα
  obtain_dep ⟨Cξ, _, hξCξ⟩ := hG0.2.1 ξ hξκ
  have ⟨_, A', hξA', hav⟩ := (hφ ξ Cξ).mp (hGsat ξ Cξ hξCξ)
  have hAA' : A = A' := hF.2.2 ξ hξκ A (hF.bound_l hξA).2 A' (hF.bound_l hξA').2 hξA hξA'
  exact hav α (hAA' ▸ hαA) (((specC α).mp hαC).2 ξ Cξ hξα hξCξ)

/-- Fodor 引理：非平稳理想在正则不可数基数上正规。 -/
theorem ns_normal_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {ω κ J : M.Domain} (hω : M.IsOmega ω)
    (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ) (hJ : Ns_ideal_d κ J) :
    Id_normal_d κ J := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let J₀ := kp_pair_l hKP
  intro S r hS hr hreg
  apply Classical.byContradiction
  intro hno
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  let ρ : Env M 3 := (((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ).push S).push r
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (oc_club_m (.bound 4) .newest)
      (Formula.forallMem (.bound 3) (.imp (rd_entry0_m .newest (.bound 2) (.bound 3))
        (.neg (.mem .newest (.bound 1))))) }
  have hφ β C : φ.denote ρ β C ↔ Oc_club_d κ C ∧
      ∀ α, M.mem α S → Rd_entry_d α β r → ¬ M.mem α C := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, oc_club_sat_l,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l hZF.1,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
      Term.eval_bound_four_push]
    rfl
  obtain_dep ⟨G, hG, hGsat⟩ := ZFC.uniformize_formula_l J₀ hZFC φ ρ (X := κ) (Y := P) (fun β hβκ => by
    let ψ : UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
    obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF ψ
      (((⟨Fin.elim0, fun _ => r⟩ : Env M 0).push r).push β) S
    have specB α : M.mem α B ↔ M.mem α S ∧ Rd_entry_d α β r := by
      refine (hB α).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, ψ, rd_entry0_sat_l hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push]
      rfl
    have hBκ : M.MemberSubset B κ := fun α hα => hS.1 α ((specB α).mp hα).1
    have hBJ : M.mem B J := Classical.byContradiction fun hnB => hno ⟨β, B, hβκ,
      ⟨hBκ, hnB⟩, specB⟩
    obtain_dep ⟨_, C, hC, hav⟩ := (hJ B).mp hBJ
    exact ⟨C, (hP C).mpr hC.1.1, (hφ β C).mpr ⟨hC, fun α hαS hαβ => hav α ((specB α).mpr ⟨hαS, hαβ⟩)⟩⟩)
  have hG0 : Fn0_d κ P G := fn0_of_function_l hKP hG
  obtain_dep ⟨D, hD, specD⟩ := oc_diagonal_club_l I hZF hω hωκ hκ hG0 (fun β Cβ hβ =>
    ((hφ β Cβ).mp (hGsat β Cβ hβ)).1)
  obtain_dep ⟨α, hαS, hαD⟩ := ((ns_pos_iff_stationary_l hJ S).mp hS).2 D hD
  obtain_dep ⟨β, _, hαβ⟩ := hr.2.1 α hαS
  have hβα := hreg α β hαS hαβ
  have hακ := hS.1 α hαS
  have hβκ := hκ.isCardinal.1.transitive α hακ β hβα
  obtain_dep ⟨Cβ, _, hβCβ⟩ := hG0.2.1 β hβκ
  have ⟨_, hav⟩ := (hφ β Cβ).mp (hGsat β Cβ hβCβ)
  exact hav α hαS hαβ (((specD α).mp hαD).2 β Cβ hβα hβCβ)

/-- 在任意 ZFC 模型中直接构造 ω₁ = h(ω) 上的正规非平稳理想实例。 -/
theorem ns_omega_one_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) :
    ∃ ω κ J, M.IsOmega ω ∧ M.IsHartogsNumber I κ ω ∧ M.mem ω κ ∧
      M.IsRegularCardinal I κ ∧ Ns_ideal_d κ J ∧ Id_ideal_d κ J ∧
      Id_nonprincipal_d κ J ∧ Id_bounded_d κ J ∧ Id_complete_d κ κ J ∧ Id_normal_d κ J := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  obtain ⟨ω, hω⟩ := ZF.exists_omega hZF
  obtain ⟨κ, hκ⟩ := ZF.exists_hartogsNumber hZF I ω
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr
    (ZF.exists_inclusionInjection hZF I (fun _ h => h))
  have hωInf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I hZF hω, ZF.exists_inclusionInjection hZF I (fun _ h => h)⟩
  have hκReg := ZFC.hartogs_regular_l I hZFC hω hωInf hκ
  obtain_dep ⟨J, hJ⟩ := ns_ideal_exists_l hZF κ
  exact_pack ⟨ω, κ, J, hω, hκ, hωκ, hκReg, hJ, ns_is_ideal_l I hZF hω hωκ hκReg hJ,
    ns_nonprincipal_l hKP hκReg.isLimitOrdinal hJ, ns_bounded_l hKP hκReg.isLimitOrdinal hJ,
    ns_complete_l I hZFC hω hωκ hκReg hJ, ns_normal_l I hZFC hω hωκ hκReg hJ⟩

end ZFC

end YesMetaZFC.SetTheory.Ideal
