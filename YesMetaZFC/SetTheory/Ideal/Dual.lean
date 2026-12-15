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

private theorem diff_symm_l {D A B : M.Domain}
    (hBD : M.MemberSubset B D) (hA : ∀ x, M.mem x A ↔ M.mem x D ∧ ¬ M.mem x B) :
    ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A := fun x =>
  ⟨fun hx => ⟨hBD x hx, fun hxa => ((hA x).mp hxa).2 hx⟩, fun ⟨hxD, hna⟩ =>
    Classical.byContradiction fun hn => hna ((hA x).mpr ⟨hxD, hn⟩)⟩

theoremₛ Id_dual_d.mem_iff_diff_l (hE : Extensional M) {D F J A B}
    (h : Id_dual_d D F J) (hAD : M.MemberSubset A D)
    (hB : ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A) : M.mem A J ↔ M.mem B F := by
  refine ⟨fun hA => ?_, fun hBF => (h A).mpr ⟨hAD, B, hBF, hB⟩⟩
  obtain_dep ⟨_, B', hB'F, hB'⟩ := (h A).mp hA
  exact hE.eq_of_same_members B' B (fun x => (hB' x).trans (hB x).symm) ▸ hB'F

theoremₛ Id_dual_d.filter_mem_iff_diff_l (hE) {D F J A B}
    (h) (hBD : M.MemberSubset B D)
    (hA : ∀ x, M.mem x A ↔ M.mem x D ∧ ¬ M.mem x B) : M.mem B F ↔ M.mem A J :=
  (h.mem_iff_diff_l hE (fun x hx => ((hA x).mp hx).1) (diff_symm_l hBD hA)).symm

section
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l K
local_alias "E" => hZF.1

/-- 从载体上的任意集合族分离对偶理想。 -/
theoremₛ id_dual_of_filter_exists_l (hZF : M.Models ZF) (D F : M.Domain) :
    ∃ J, Id_dual_d D F J := by
  letₛ J := ⟪A ∈ 𝒫(D) | ∃ B ∈ F, ∀ x, x ∈ B ↔ x ∈ D ∧ x ∉ A⟫
  exact_pack ⟨J, hJ⟩

/-- 从载体理想分离对偶滤子，成员均为载体的子集。 -/
theoremₛ id_dual_of_ideal_exists_l (hZF) {D J}
    (hJD : ∀ A, M.mem A J → M.MemberSubset A D) :
    ∃ F, (∀ B, M.mem B F → M.MemberSubset B D) ∧ Id_dual_d D F J := by
  letₛ F := ⟪B ∈ 𝒫(D) | ∃ A ∈ J, ∀ x, x ∈ B ↔ x ∈ D ∧ x ∉ A⟫ with spec
  refine_pack ⟨F, fun B hB => ((spec B).mp hB).1, fun A => ⟨fun hA => ?_, fun ⟨hAD, B, hBF, hB⟩ => ?_⟩⟩
  · letₛ B := ⟪z ∈ D | z ∉ A⟫
    exact_pack ⟨hJD A hA, B, (spec B).mpr ⟨fun x hx => ((hB x).mp hx).1, A, hA, hB⟩, hB⟩
  · obtain_dep ⟨_, A', hA'J, hBA'⟩ := (spec B).mp hBF
    exact E.eq_of_same_members A A' (fun x =>
      (diff_symm_l hAD hB x).trans (diff_symm_l (hJD A' hA'J) hBA' x).symm) ▸ hA'J

/-- ZF 中对偶集族分别为真滤子与真理想的充分必要条件。 -/
theoremₛ id_dual_ideal_iff_filter_l (hZF) ..
    (h) (hFD : ∀ B, M.mem B F → M.MemberSubset B D) :
    (FilterZF.IsFilter_d (ℳ := M) D F ∧ FilterZF.Proper_d (ℳ := M) F) ↔ Id_ideal_d D J := by
  constructor
  · rintro ⟨hF, hp⟩
    refine_pack ⟨⟨fun A hA => ((h A).mp hA).1, ?_, ?_, ?_⟩, fun hDJ => ?_⟩
    · letₛ o := ⟪∅[M]⟫
      exact_pack ⟨o, ho, (h.mem_iff_diff_l E (fun _ hx => (ho _ hx).elim)
        (fun x => ⟨fun hx => ⟨hx, ho x⟩, And.left⟩)).mpr hF.2.1⟩
    · intro A B hA hBA
      obtain_dep ⟨hAD, CA, hCAF, hCA⟩ := (h A).mp hA
      have hBD : M.MemberSubset B D := fun x hx => hAD x (hBA x hx)
      letₛ CB := ⟪z ∈ D | z ∉ B⟫
      have hCBF := hF.2.2.1 CA CB hCAF
        (fun x hx => (hCB x).mpr ⟨((hCA x).mp hx).1, fun hxB => ((hCA x).mp hx).2 (hBA x hxB)⟩)
        (fun x hx => ((hCB x).mp hx).1)
      balance [Iff.mpr, h.mem_iff_diff_l, E]
    · intro A B hA hB
      obtain_dep ⟨hAD, CA, hCAF, hCA⟩ := (h A).mp hA
      obtain_dep ⟨hBD, CB, hCBF, hCB⟩ := (h B).mp hB
      letₛ C := ⟪A ∪ B⟫
      letₛ CC := ⟪z ∈ D | z ∉ C⟫
      obtain_dep ⟨W, hWF, hWCA, hWCB⟩ := hF.2.2.2 CA CB hCAF hCBF
      have hCCF := hF.2.2.1 W CC hWF
        (fun x hx => (hCC x).mpr ⟨((hCA x).mp (hWCA x hx)).1, fun hxC =>
          ((hC x).mp hxC).elim ((hCA x).mp (hWCA x hx)).2 ((hCB x).mp (hWCB x hx)).2⟩)
        (fun x hx => ((hCC x).mp hx).1)
      exact_pack ⟨C, (h.mem_iff_diff_l E (fun x hx => ((hC x).mp hx).elim (hAD x) (hBD x)) hCC).mpr hCCF, hC⟩
    · obtain_dep ⟨_, B, hBF, hB⟩ := (h D).mp hDJ
      obtain_dep ⟨x, hx⟩ := hp B hBF
      exact ((hB x).mp hx).2 ((hB x).mp hx).1
  · rintro ⟨⟨hJD, ⟨o, ho, hoJ⟩, hdown, hunion⟩, hproper⟩
    refine_pack ⟨⟨hFD, ?_, ?_, ?_⟩, fun B hBF => ?_⟩
    · exact (h.filter_mem_iff_diff_l E (fun _ hx => hx)
        (fun x => ⟨fun hxo => (ho x hxo).elim, fun hx => False.elim (hx.2 hx.1)⟩)).mpr hoJ
    · intro A B hAF hAB hBD
      letₛ CA := ⟪z ∈ D | z ∉ A⟫
      letₛ CB := ⟪z ∈ D | z ∉ B⟫
      have hCAJ := (h.filter_mem_iff_diff_l E (hFD A hAF) hCA).mp hAF
      have hCBJ := hdown CA CB hCAJ fun x hx => (hCA x).mpr ⟨((hCB x).mp hx).1, fun hxA =>
        ((hCB x).mp hx).2 (hAB x hxA)⟩
      exact (h.filter_mem_iff_diff_l E hBD hCB).mpr hCBJ
    · intro A B hAF hBF
      letₛ CA := ⟪z ∈ D | z ∉ A⟫
      letₛ CB := ⟪z ∈ D | z ∉ B⟫
      obtain_dep ⟨U, hUJ, hU⟩ := hunion CA CB
        ((h.filter_mem_iff_diff_l E (hFD A hAF) hCA).mp hAF)
        ((h.filter_mem_iff_diff_l E (hFD B hBF) hCB).mp hBF)
      obtain_dep ⟨_, C, hCF, hC⟩ := (h U).mp hUJ
      exact_pack ⟨C, hCF,
        fun x hx => Classical.byContradiction fun hn => ((hC x).mp hx).2
          ((hU x).mpr (Or.inl ((hCA x).mpr ⟨hFD C hCF x hx, hn⟩))),
        fun x hx => Classical.byContradiction fun hn => ((hC x).mp hx).2
          ((hU x).mpr (Or.inr ((hCB x).mpr ⟨hFD C hCF x hx, hn⟩)))⟩
    · exact Classical.byContradiction fun hne => hproper <|
        (h.filter_mem_iff_diff_l E (hFD B hBF) fun x =>
          ⟨fun hx => ⟨hx, fun hxb => hne ⟨x, hxb⟩⟩, And.left⟩).mp hBF

/-- 对偶为极大滤子时，滤子恰好等于正集族。 -/
theoremₛ id_dual_maximal_pos_l (hZF) {D U J}
    (h : Id_dual_d D U J) (hu : FilterZF.Maximal_d (ℳ := M) D U) :
    ∀ A, M.mem A U ↔ Id_pos_d D J A := by
  intro A
  constructor
  · intro hAU
    refine_pack ⟨hu.1.1 A hAU, fun hAJ => ?_⟩
    obtain_dep ⟨_, B, hBU, hB⟩ := (h A).mp hAJ
    obtain_dep ⟨C, hCU, hCA, hCB⟩ := hu.1.2.2.2 A B hAU hBU
    obtain_dep ⟨x, hx⟩ := hu.2.1 C hCU
    exact ((hB x).mp (hCB x hx)).2 (hCA x hx)
  · rintro ⟨hAD, hnAJ⟩
    letₛ P := ⟪𝒫(D)⟫
    letₛ B := ⟪z ∈ D | z ∉ A⟫
    rcases FilterZF.maximal_decides_d K hP hu hAD hB with hAU | hBU
    · exact hAU
    · exact (hnAJ ((h A).mpr ⟨hAD, B, hBU, hB⟩)).elim

/-- 非主超滤的对偶是包含全体单元素集的非主理想。 -/
theoremₛ id_dual_nonprincipal_l (hZF) {κ U J}
    (h : Id_dual_d κ U J) (hu : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) : Id_nonprincipal_d κ J := by
  intro x hxκ
  letₛ s := ⟪{x}⟫
  letₛ B := ⟪z ∈ κ | z ∉ s⟫
  letₛ P := ⟪𝒫(κ)⟫
  have hsκ : M.MemberSubset s κ := fun y hy => ((hs y).mp hy).symm ▸ hxκ
  rcases FilterZF.maximal_decides_d K hP hu hsκ hB with hsU | hBU
  · exact (hn x s hs hsU).elim
  · exact_pack ⟨s, (h s).mpr ⟨hsκ, B, hBU, hB⟩, hs⟩

/-- κ-完备滤子的对偶理想对所有小于 κ 的并封闭。 -/
theoremₛ id_dual_complete_l (hZF) {κ D U J : M.Domain}
    (h : Id_dual_d D U J) (hc : Ed_complete_d κ D U) : Id_complete_d κ D J := by
  intro δ F hδ hFn
  letₛ (point) G := ⟪i ∈ δ ↦ B ∈ U | ∀ x, x ∈ B ↔ x ∈ D ∧ ¬ ∃ A, Rd_entry_d(i, A, F) ∧ x ∈ A⟫ using I with hG, read
  case value =>
    intro i hi
    obtain_dep ⟨A, hAJ, hiA⟩ := hFn.2.1 i hi
    obtain_dep ⟨_, B, hBU, hB⟩ := (h A).mp hAJ
    have hPB : ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ ∃ A', Rd_entry_d i A' F ∧ M.mem x A' := fun x =>
      (hB x).trans (and_congr_right fun _ => not_congr
        ⟨fun hx => ⟨A, hiA, hx⟩, fun ⟨A', hiA', hx⟩ =>
          (hFn.2.2 i hi A' (hFn.bound_l hiA').2 A hAJ hiA' hiA) ▸ hx⟩)
    exact_pack ⟨B, hBU, hPB, fun B' hB' => E.eq_of_same_members B B' fun x => (hPB x).trans (hB' x).symm⟩
  obtain_dep ⟨R, hRU, hR⟩ := hc δ hδ G (fn0_of_function_l K hG)
  letₛ B := ⟪z ∈ D | z ∉ R⟫
  refine_pack ⟨B, (h.filter_mem_iff_diff_l E (fun x hx => ((hR x).mp hx).1) hB).mp hRU,
    fun x => (hB x).trans (and_congr_right fun hxD => ?_)⟩
  constructor
  · intro hnR
    refine Classical.byContradiction fun hn => hnR ((hR x).mpr ⟨hxD, fun i hi S hSU hiS => ?_⟩)
    exact (((read i S).mp hiS).2 x).mpr ⟨hxD, fun ⟨A, hiA, hxA⟩ => hn ⟨i, A, hi, hiA, hxA⟩⟩
  · rintro ⟨i, A, hi, hiA, hxA⟩ hxR
    obtain_dep ⟨S, hSU, hiS⟩ := hG.2.2 i hi
    exact (((read i S).mp hiS).2 x).mp (((hR x).mp hxR).2 i hi S hSU hiS) |>.2 ⟨A, hiA, hxA⟩

/-- 正规超滤的对偶理想满足正规性。 -/
theoremₛ id_dual_normal_l (hZF) {κ U J}
    (h hu)
    (hn : Nm_normal_d κ U) : Id_normal_d κ J := by
  apply (id_normal_total_iff_l hZF).mpr
  intro S f hS hf reg
  have hSU := (id_dual_maximal_pos_l hZF h hu S).mpr hS
  obtain_dep ⟨β, T, hβ, hTU, fiber⟩ := hn S f hSU hf reg
  exact_pack ⟨β, T, hβ, (id_dual_maximal_pos_l hZF h hu T).mp hTU, fiber⟩

end

end YesMetaZFC.SetTheory.Ideal
