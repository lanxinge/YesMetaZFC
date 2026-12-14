import YesMetaZFC.SetTheory.Ideal.Syntax
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure

/-! # 滤子与理想的对偶理论

建立载体上的集合滤子与集合理想之间的补集对偶，并证明极大滤子与正集族一致，
同时把超滤的非主性、κ-完备性与正规性无损失地转化为对偶理想的对应性质。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Id_dual_d / id_dual_m (D F J) in M :=
  ⟪∀ A, A ∈ J ↔ A ⊆ D ∧ ∃ B ∈ F,  ∀ x, x ∈ B ↔ x ∈ D ∧ ¬ x ∈ A⟫

theoremₛ Id_dual_d.mem_iff_diff_l (hE : Extensional M) {D F J A B}
    (h : Id_dual_d D F J) (hAD : M.MemberSubset A D)
    (hB : ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A) : M.mem A J ↔ M.mem B F := by
  refine ⟨fun hA => ?_, fun hBF => (h A).mpr ⟨hAD, B, hBF, hB⟩⟩
  obtain_dep ⟨_, B', hB'F, hB'⟩ := (h A).mp hA
  exact hE.eq_of_same_members B' B (fun x => (hB' x).trans (hB x).symm) ▸ hB'F

theoremₛ Id_dual_d.filter_mem_iff_diff_l (hE) {D F J A B}
    (h) (hBD : M.MemberSubset B D)
    (hA : ∀ x, M.mem x A ↔ M.mem x D ∧ ¬ M.mem x B) : M.mem B F ↔ M.mem A J := by
  refine (h.mem_iff_diff_l hE (fun x hx => ((hA x).mp hx).1) fun x => ?_).symm
  refine ⟨fun hx => ⟨hBD x hx, fun hxa => ((hA x).mp hxa).2 hx⟩, fun ⟨hxD, hna⟩ => ?_⟩
  exact Classical.byContradiction fun hn => hna ((hA x).mpr ⟨hxD, hn⟩)

/-- 从载体上的任意集合族分离对偶理想。 -/
theoremₛ id_dual_of_filter_exists_l (hZF : M.Models ZF) (D F : M.Domain) :
    ∃ J, Id_dual_d D F J := by
  obtainₛ J, hJ := ⟪A ∈ 𝒫(D) | ∃ B ∈ F, ∀ x, x ∈ B ↔ x ∈ D ∧ x ∉ A⟫
  exact ⟨J, hJ⟩

/-- 从载体理想分离对偶滤子，成员均为载体的子集。 -/
theoremₛ id_dual_of_ideal_exists_l (hZF) {D J}
    (hJD : ∀ A, M.mem A J → M.MemberSubset A D) :
    ∃ F, (∀ B, M.mem B F → M.MemberSubset B D) ∧ Id_dual_d D F J := by
  obtainₛ F, spec := ⟪B ∈ 𝒫(D) | ∃ A ∈ J, ∀ x, x ∈ B ↔ x ∈ D ∧ x ∉ A⟫
  refine ⟨F, fun B hB => ((spec B).mp hB).1, fun A => ⟨fun hA => ?_, fun ⟨hAD, B, hBF, hB⟩ => ?_⟩⟩
  · obtainₛ B, hB := ⟪z ∈ D | z ∉ A⟫
    exact ⟨hJD A hA, B, (spec B).mpr ⟨fun x hx => ((hB x).mp hx).1, A, hA, hB⟩, hB⟩
  · obtain_dep ⟨_, A', hA'J, hBA'⟩ := (spec B).mp hBF
    have eq : A = A' := hZF.1.eq_of_same_members A A' fun x => ⟨
      fun hx => Classical.byContradiction fun hn => ((hB x).mp ((hBA' x).mpr ⟨hAD x hx, hn⟩)).2 hx,
      fun hx => Classical.byContradiction fun hn => ((hBA' x).mp ((hB x).mpr ⟨hJD A' hA'J x hx, hn⟩)).2 hx⟩
    exact eq ▸ hA'J

/-- ZF 中对偶集族分别为真滤子与真理想的充分必要条件。 -/
theoremₛ id_dual_ideal_iff_filter_l (hZF) ..
    (h) (hFD : ∀ B, M.mem B F → M.MemberSubset B D) :
    (FilterZF.IsFilter_d (ℳ := M) D F ∧ FilterZF.Proper_d (ℳ := M) F) ↔ Id_ideal_d D J := by
  have hKP := ZF.modelsKP hZF
  constructor
  · rintro ⟨hF, hp⟩
    refine ⟨⟨fun A hA => ((h A).mp hA).1, ?_, ?_, ?_⟩, fun hDJ => ?_⟩
    · obtainₛ o, ho := ⟪∅[M]⟫
      exact ⟨o, ho, (h.mem_iff_diff_l hZF.1 (fun _ hx => (ho _ hx).elim)
        (fun x => ⟨fun hx => ⟨hx, ho x⟩, And.left⟩)).mpr hF.2.1⟩
    · intro A B hA hBA
      have hAD := ((h A).mp hA).1
      have hBD : M.MemberSubset B D := fun x hx => hAD x (hBA x hx)
      obtainₛ CA, hCA := ⟪z ∈ D | z ∉ A⟫
      obtainₛ CB, hCB := ⟪z ∈ D | z ∉ B⟫
      have hCAF := (h.mem_iff_diff_l hZF.1 hAD hCA).mp hA
      have hCBF := hF.2.2.1 CA CB hCAF
        (fun x hx => (hCB x).mpr ⟨((hCA x).mp hx).1, fun hxB => ((hCA x).mp hx).2 (hBA x hxB)⟩)
        (fun x hx => ((hCB x).mp hx).1)
      balance [Iff.mpr, h.mem_iff_diff_l, hZF.1]
    · intro A B hA hB
      have hAD := ((h A).mp hA).1
      have hBD := ((h B).mp hB).1
      obtainₛ C, hC := ⟪A ∪ B⟫
      have hCD : M.MemberSubset C D := fun x hx => ((hC x).mp hx).elim (hAD x) (hBD x)
      obtainₛ CA, hCA := ⟪z ∈ D | z ∉ A⟫
      obtainₛ CB, hCB := ⟪z ∈ D | z ∉ B⟫
      obtainₛ CC, hCC := ⟪z ∈ D | z ∉ C⟫
      obtain_dep ⟨E, hEF, hECA, hECB⟩ := hF.2.2.2 CA CB
        ((h.mem_iff_diff_l hZF.1 hAD hCA).mp hA) ((h.mem_iff_diff_l hZF.1 hBD hCB).mp hB)
      have hCCF := hF.2.2.1 E CC hEF
        (fun x hx => (hCC x).mpr ⟨((hCA x).mp (hECA x hx)).1, fun hxC =>
          ((hC x).mp hxC).elim ((hCA x).mp (hECA x hx)).2 ((hCB x).mp (hECB x hx)).2⟩)
        (fun x hx => ((hCC x).mp hx).1)
      exact ⟨C, (h.mem_iff_diff_l hZF.1 hCD hCC).mpr hCCF, hC⟩
    · obtain_dep ⟨_, B, hBF, hB⟩ := (h D).mp hDJ
      obtain_dep ⟨x, hx⟩ := hp B hBF
      exact ((hB x).mp hx).2 ((hB x).mp hx).1
  · rintro ⟨⟨hJD, ⟨o, ho, hoJ⟩, hdown, hunion⟩, hproper⟩
    refine ⟨⟨hFD, ?_, ?_, ?_⟩, fun B hBF => ?_⟩
    · exact (h.filter_mem_iff_diff_l hZF.1 (fun _ hx => hx)
        (fun x => ⟨fun hxo => (ho x hxo).elim, fun hx => False.elim (hx.2 hx.1)⟩)).mpr hoJ
    · intro A B hAF hAB hBD
      obtainₛ CA, hCA := ⟪z ∈ D | z ∉ A⟫
      obtainₛ CB, hCB := ⟪z ∈ D | z ∉ B⟫
      have hCAJ := (h.filter_mem_iff_diff_l hZF.1 (hFD A hAF) hCA).mp hAF
      have hCBJ := hdown CA CB hCAJ fun x hx => (hCA x).mpr ⟨((hCB x).mp hx).1, fun hxA =>
        ((hCB x).mp hx).2 (hAB x hxA)⟩
      exact (h.filter_mem_iff_diff_l hZF.1 hBD hCB).mpr hCBJ
    · intro A B hAF hBF
      obtainₛ CA, hCA := ⟪z ∈ D | z ∉ A⟫
      obtainₛ CB, hCB := ⟪z ∈ D | z ∉ B⟫
      obtain_dep ⟨U, hUJ, hU⟩ := hunion CA CB
        ((h.filter_mem_iff_diff_l hZF.1 (hFD A hAF) hCA).mp hAF)
        ((h.filter_mem_iff_diff_l hZF.1 (hFD B hBF) hCB).mp hBF)
      obtainₛ C, hC := ⟪z ∈ D | z ∉ U⟫
      have hCD : M.MemberSubset C D := fun x hx => ((hC x).mp hx).1
      refine ⟨C, (h.filter_mem_iff_diff_l hZF.1 hCD fun x => ?_).mpr hUJ,
        fun x hx => Classical.byContradiction fun hn => ((hC x).mp hx).2
          ((hU x).mpr (Or.inl ((hCA x).mpr ⟨hCD x hx, hn⟩))),
        fun x hx => Classical.byContradiction fun hn => ((hC x).mp hx).2
          ((hU x).mpr (Or.inr ((hCB x).mpr ⟨hCD x hx, hn⟩)))⟩
      refine ⟨fun hx => ⟨hJD U hUJ x hx, fun hxC => ((hC x).mp hxC).2 hx⟩, fun ⟨hxD, hnc⟩ => ?_⟩
      exact Classical.byContradiction fun hn => hnc ((hC x).mpr ⟨hxD, hn⟩)
    · exact Classical.byContradiction fun hne => hproper <|
        (h.filter_mem_iff_diff_l hZF.1 (hFD B hBF) fun x =>
          ⟨fun hx => ⟨hx, fun hxb => hne ⟨x, hxb⟩⟩, And.left⟩).mp hBF

/-- 对偶为极大滤子时，滤子恰好等于正集族。 -/
theoremₛ id_dual_maximal_pos_l (hZF) {D U J}
    (h : Id_dual_d D U J) (hu : FilterZF.Maximal_d (ℳ := M) D U) :
    ∀ A, M.mem A U ↔ Id_pos_d D J A := by
  have hKP := ZF.modelsKP hZF
  intro A
  constructor
  · intro hAU
    refine ⟨hu.1.1 A hAU, fun hAJ => ?_⟩
    obtain_dep ⟨_, B, hBU, hB⟩ := (h A).mp hAJ
    obtain_dep ⟨C, hCU, hCA, hCB⟩ := hu.1.2.2.2 A B hAU hBU
    obtain_dep ⟨x, hx⟩ := hu.2.1 C hCU
    exact ((hB x).mp (hCB x hx)).2 (hCA x hx)
  · rintro ⟨hAD, hnAJ⟩
    obtainₛ P, hP := ⟪𝒫(D)⟫
    obtainₛ B, hB := ⟪z ∈ D | z ∉ A⟫
    rcases FilterZF.maximal_decides_d hKP hP hu hAD hB with hAU | hBU
    · exact hAU
    · exact (hnAJ ((h A).mpr ⟨hAD, B, hBU, hB⟩)).elim

/-- 非主超滤的对偶是包含全体单元素集的非主理想。 -/
theoremₛ id_dual_nonprincipal_l (hZF) {κ U J}
    (h : Id_dual_d κ U J) (hu : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) : Id_nonprincipal_d κ J := by
  have hKP := ZF.modelsKP hZF
  intro x hxκ
  obtainₛ s, hs := ⟪{x}⟫
  obtainₛ B, hB := ⟪z ∈ κ | z ∉ s⟫
  obtainₛ P, hP := ⟪𝒫(κ)⟫
  have hsκ : M.MemberSubset s κ := fun y hy => ((hs y).mp hy).symm ▸ hxκ
  rcases FilterZF.maximal_decides_d hKP hP hu hsκ hB with hsU | hBU
  · exact (hn x s hs hsU).elim
  · exact ⟨s, (h s).mpr ⟨hsκ, B, hBU, hB⟩, hs⟩

/-- κ-完备滤子的对偶理想对所有小于 κ 的并封闭。 -/
theoremₛ id_dual_complete_l (hZF) {κ D U J : M.Domain}
    (h : Id_dual_d D U J) (hc : Ed_complete_d κ D U) : Id_complete_d κ D J := by
  have hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  intro δ F hδ hFn
  obtainₛ G, hG, read := ⟪i ∈ δ ↦ B ∈ U | ∀ x, x ∈ B ↔ x ∈ D ∧ ¬ ∃ A, Rd_entry_d(i, A, F) ∧ x ∈ A⟫ using I
  case total =>
    intro i hi
    obtain_dep ⟨A, hAJ, hiA⟩ := hFn.2.1 i hi
    obtain_dep ⟨_, B, hBU, hB⟩ := (h A).mp hAJ
    refine ⟨B, fun x => (hB x).trans (and_congr_right fun _ => not_congr ?_)⟩
    exact ⟨fun hx => ⟨A, hiA, hx⟩, fun ⟨A', hiA', hx⟩ =>
      (hFn.2.2 i hi A' (hFn.bound_l hiA').2 A hAJ hiA' hiA) ▸ hx⟩
  case unique =>
    exact fun i _ B₁ B₂ h₁ h₂ => hZF.1.eq_of_same_members B₁ B₂ fun x =>
      (h₁ x).trans (h₂ x).symm
  case bound =>
    intro i B hi hB
    obtain_dep ⟨A, hAJ, hiA⟩ := hFn.2.1 i hi
    obtain_dep ⟨_, B', hB'U, hB'⟩ := (h A).mp hAJ
    have eq := hZF.1.eq_of_same_members B B' fun x => by
      rw [hB x, hB' x]
      exact and_congr_right fun _ => not_congr
        ⟨fun ⟨A', hiA', hx⟩ => (hFn.2.2 i hi A' (hFn.bound_l hiA').2 A hAJ hiA' hiA) ▸ hx,
         fun hx => ⟨A, hiA, hx⟩⟩
    exact eq ▸ hB'U
  obtain_dep ⟨R, hRU, hR⟩ := hc δ hδ G (fn0_of_function_l hKP hG)
  obtainₛ B, hB := ⟪z ∈ D | z ∉ R⟫
  have hBD : M.MemberSubset B D := fun x hx => ((hB x).mp hx).1
  refine ⟨B, (h B).mpr ⟨hBD, R, hRU, fun x => ?_⟩, fun x => (hB x).trans (and_congr_right fun hxD => ?_)⟩
  · refine ⟨fun hxR => ⟨((hR x).mp hxR).1, fun hxB => ((hB x).mp hxB).2 hxR⟩, fun ⟨hxD, hn⟩ => ?_⟩
    exact Classical.byContradiction fun hnR => hn ((hB x).mpr ⟨hxD, hnR⟩)
  · constructor
    · intro hnR
      apply Classical.byContradiction
      intro hn
      apply hnR
      refine (hR x).mpr ⟨hxD, fun i hi S hSU hiS => ?_⟩
      exact (((read i S).mp hiS).2 x).mpr ⟨hxD, fun ⟨A, hiA, hxA⟩ => hn ⟨i, A, hi, hiA, hxA⟩⟩
    · rintro ⟨i, A, hi, hiA, hxA⟩ hxR
      obtain_dep ⟨S, hSU, hiS⟩ := hG.2.2 i hi
      have hxS := ((hR x).mp hxR).2 i hi S hSU hiS
      exact (((read i S).mp hiS).2 x).mp hxS |>.2 ⟨A, hiA, hxA⟩

/-- 正规超滤的对偶理想满足正规性。 -/
theoremₛ id_dual_normal_l (hZF) {κ U J}
    (h hu)
    (hn : Nm_normal_d κ U) : Id_normal_d κ J := by
  apply (id_normal_total_iff_l hZF).mpr
  intro S f hS hf reg
  have hSU := (id_dual_maximal_pos_l hZF h hu S).mpr hS
  obtain_dep ⟨β, T, hβ, hTU, fiber⟩ := hn S f hSU hf reg
  exact ⟨β, T, hβ, (id_dual_maximal_pos_l hZF h hu T).mp hTU, fiber⟩

end YesMetaZFC.SetTheory.Ideal
