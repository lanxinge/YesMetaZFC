import YesMetaZFC.SetTheory.Ideal.ClubFiltrationBuild

/-! # Shelah 引理 4.4 的全部初段小集列 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_short_cofinal_d / oc_short_cofinal_m (κ α U) in M using I :=
  ⟪U ⊆ α ∧ Oc_unbounded_d(α,U) ∧ ∃ b ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(U,b)⟫

set_predicate Oc_shelah_series_d / oc_shelah_series_m (κ z α F) in M using I :=
  ⟪Oc_filtration_d(κ,α,F) ∧
    (∀ i A, Formula.satisfies_orderedPairMem_iff(i,A,F) →
      Oc_predecessors_d(A) ∧ (z ∈ α → z ∈ A) ∧
      ((∃ U, Oc_short_cofinal_d(κ,α,U)) → Oc_unbounded_d(α,A))) ∧
    ∀ i j A B, Formula.satisfies_isSuccessor_iff(j,i) → Formula.satisfies_orderedPairMem_iff(i,A,F) →
      Formula.satisfies_orderedPairMem_iff(j,B,F) → ∀ x ∈ α, Oc_acc_d(A,x) → x ∈ B⟫

private theorem oc_series_seed_l (Z : M.Models ZF) {ω κ α z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (kc : M.IsCardinal I κ) :
    ∃ A b, M.MemberSubset A α ∧ M.mem b κ ∧ M.CardinalLessOrEqual I A b ∧
      (M.mem z α → M.mem z A) ∧
      ((∃ U, Oc_short_cofinal_d I κ α U) → Oc_unbounded_d α A) := by
  classical
  let kp := ZF.modelsKP Z
  have seed : ∃ U b, M.MemberSubset U α ∧ M.mem b κ ∧ M.CardinalLessOrEqual I U b ∧
      ((∃ W, Oc_short_cofinal_d I κ α W) → Oc_unbounded_d α U) := by
    by_cases hit : ∃ W, Oc_short_cofinal_d I κ α W
    · obtain ⟨U,s,un,b,bk,le⟩ := hit
      exact ⟨U,b,s,bk,le,fun _ => un⟩
    · obtain ⟨U,he⟩ := KP.exists_empty kp
      exact ⟨U,ω,fun x hx => (he x hx).elim,wk,
        ZF.exists_inclusionInjection Z I (fun x hx => (he x hx).elim),fun h => (hit h).elim⟩
  obtain ⟨U,b,ua,bk,le,un⟩ := seed
  by_cases za : M.mem z α
  · obtain ⟨A,aa⟩ := KP.exists_insert kp U z
    obtain ⟨c,ck,ci,_,bc⟩ := ZF.common_cardinal_l I Z kc.1 wk wk bk
    obtain ⟨f,fi⟩ := le
    obtain ⟨g,gi⟩ := bc
    exact ⟨A,c,fun x hx => ((aa x).mp hx).elim (ua x) (fun e => e.symm ▸ za),
      ck,ZF.infinite_insert_l I Z hw ci (ZF.exists_compositionInjection Z I fi gi) aa,
      fun _ => (aa z).mpr (Or.inr rfl),
      fun h x hx => (un h x hx).imp fun y yh => ⟨(aa y).mpr (Or.inl yh.1),yh.2⟩⟩
  · exact ⟨U,b,ua,bk,le,fun h => (za h).elim,un⟩

/-- 同时选定 λ⁺ 的全部初段的 λ 长连续小集列。 -/
theorem oc_shelah_filtration_table_l (Z : M.Models ZFC) {ω κ ν z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (sc : M.IsHartogsNumber I ν κ) :
    ∃ R G, M.IsSetFunctionFromTo I G ν R ∧ ∀ α F, M.PairMember I α F G →
      Oc_shelah_series_d I κ z α F := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 2 := {code := closedₛ (oc_shelah_series_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push z
  have read α F : φ.denote ρ α F ↔ Oc_shelah_series_d I κ z α F := readₛ oc_shelah_series_sat_l I h.1 ..
  obtain ⟨R,G,gf,gr⟩ := ZFC.collect_choice_l I Z φ ρ ν (by
    intro α αν
    have ao := sc.1.mem αν
    obtain ⟨e,ei⟩ := (sc.2 α ao).mp αν
    obtain ⟨A,b,asub,bk,ale,za,acu⟩ := oc_series_seed_l I h hw wk reg.isCardinal (α := α) (z := z)
    obtain ⟨F,ff,keep,cl⟩ := oc_filtration_create_l I Z hw wk reg ao ei asub bk ale
    refine ⟨F,(read α F).mpr ⟨ff,?_,cl⟩⟩
    intro i B ib
    obtain ⟨sub,pred⟩ := keep i B ib
    exact ⟨pred,fun h => sub z (za h),fun h x xα =>
      (acu h x xα).imp fun y hy => ⟨sub y hy.1,hy.2⟩⟩)
  exact ⟨R,G,gf,fun α F aF => (read α F).mp (gr α F aF)⟩

end YesMetaZFC.SetTheory.Ideal
