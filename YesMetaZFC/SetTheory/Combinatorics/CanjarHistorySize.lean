import YesMetaZFC.SetTheory.Combinatorics.CanjarHistory

/-! # Canjar 递归的旧滤基与旧函数族 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ev_cof_basis_at_d / ev_cof_basis_at_m (F i B) in M using I :=
  ⟪∃ p g, Ev_cof_at_d(F, i, p, B, g)⟫

set_predicate Ev_cof_func_at_d / ev_cof_func_at_m (F i g) in M using I :=
  ⟪∃ p B, Ev_cof_at_d(F, i, p, B, g)⟫

theorem ev_cof_functions_l (h : M.Models ZF) {ω N e Seed F γ}
    (seq : M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F γ) :
    ∃ v, M.IsSetFunctionFromTo I v γ N ∧ ∀ i g, M.PairMember I i g v ↔ Ev_cof_func_at_d I F i g := by
  let φ : BinarySchema 1 := {code := closedₛ (ev_cof_func_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have sat i g : φ.denote ρ i g ↔ Ev_cof_func_at_d I F i g := readₛ ev_cof_func_at_sat_l I ..
  obtain ⟨v, hv, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := γ) (target := N)
    (fun i hi => (ev_cof_at_l I seq hi).elim fun p ⟨B, g, row⟩ => ⟨g, (sat i g).mpr ⟨p, B, row⟩⟩)
    (fun i _ g f hg hf => by
      obtain ⟨p, B, a⟩ := (sat i g).mp hg
      obtain ⟨q, L, b⟩ := (sat i f).mp hf
      exact (ev_cof_at_eq_l I seq.1.2.1 a b).2.2)
    (fun i g _ hg => ((sat i g).mp hg).elim fun _ ⟨_, row⟩ => (ev_cof_read_l I h seq row).func)
  exact ⟨v, hv, fun i g => (read i g).trans ⟨fun h => (sat i g).mp h.2, fun ⟨p, B, row⟩ =>
    ⟨ev_cof_index_l I seq.1.2.2 row, (sat i g).mpr ⟨p, B, row⟩⟩⟩⟩

/-- 在任一 γ < d 阶段，所有旧滤基的并受 max(ω,|γ|) 控制，允许 d 为奇异基数。 -/
theorem ev_cof_basis_union_l (Z : M.Models ZFC) {ω N e Seed F γ p μ B₀} (hw : M.IsOmega ω)
    (μi : M.IsInfiniteCardinal I ω μ) (gs : M.CardinalLessOrEqual I γ μ)
    (basis : Ev_filter_basis_d Seed B₀) (bs : M.CardinalLessOrEqual I B₀ ω)
    (seq : M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F γ)
    (union : Ev_cof_filter_union_d I F Seed p) :
    ∃ B, Ev_filter_basis_d p B ∧ M.CardinalLessOrEqual I B μ := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 1 := {code := closedₛ (ev_cof_basis_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have sat i B : φ.denote ρ i B ↔ Ev_cof_basis_at_d I F i B := readₛ ev_cof_basis_at_sat_l I ..
  obtain ⟨_, v, hv, pick⟩ := ZFC.collect_choice_l I Z φ ρ γ (fun i hi => by
    obtain ⟨p, B, g, row⟩ := ev_cof_at_l I seq hi
    exact ⟨B, (sat i B).mpr ⟨p, g, row⟩⟩)
  obtain ⟨S, hS⟩ := ZF.exists_range_of_setFunction h I hv.1 hv.2.1
  have fn : M.IsSetFunctionFromTo I v γ S := ⟨hv.1, hv.2.1, fun i hi =>
    (hv.2.2 i hi).imp fun B hb => ⟨(hS B).mpr ⟨i, hb.2⟩, hb.2⟩⟩
  have ss := ZF.ordinal_image_bound_l I h μi.1.1 gs fn
    (fun B hb => ((hS B).mp hb).imp fun i ib => ⟨fn.input_mem_of_pairMember ib, ib⟩)
  obtain ⟨U, hU⟩ := KP.exists_union K S
  have us := ZFC.infinite_union_l I Z hw μi ss hU (fun B hb => by
    obtain ⟨i, ib⟩ := (hS B).mp hb
    obtain ⟨q, g, row⟩ := (sat i B).mp (pick i B ib)
    obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection h I (seq.1.1.transitive i (fn.input_mem_of_pairMember ib))
    obtain ⟨t, ht⟩ := gs
    exact (ev_cof_read_l I h seq row).budget μ μi (ZF.exists_compositionInjection h I hf ht))
  obtain ⟨B, hB⟩ := KP.exists_unionOfTwo K B₀ U
  obtain ⟨f, hf⟩ := bs
  obtain ⟨g, hg⟩ := μi.2
  refine ⟨B, ⟨?_, ?_⟩, ZF.infinite_union_two_l I h hw μi (ZF.exists_compositionInjection h I hf hg) us hB⟩
  · intro T tb
    rcases (hB T).mp tb with ht | ht
    · exact (union T).mpr (Or.inl (basis.1 T ht))
    · obtain ⟨L, hL, tl⟩ := (hU T).mp ht
      obtain ⟨i, iL⟩ := (hS L).mp hL
      obtain ⟨q, g, row⟩ := (sat i L).mp (pick i L iL)
      exact (union T).mpr (Or.inr ⟨i, q, L, g, row, (ev_cof_read_l I h seq row).basis.1 T tl⟩)
  · intro T tp
    rcases (union T).mp tp with ht | ⟨i, q, L, g, row, tq⟩
    · obtain ⟨b, hb, bt⟩ := basis.2 T ht
      exact ⟨b, (hB b).mpr (Or.inl hb), bt⟩
    · obtain ⟨b, bl, bt⟩ := (ev_cof_read_l I h seq row).basis.2 T tq
      obtain ⟨L', hL, iL⟩ := fn.2.2 i (ev_cof_index_l I seq.1.2.2 row)
      obtain ⟨q', g', row'⟩ := (sat i L').mp (pick i L' iL)
      have e := (ev_cof_at_eq_l I seq.1.2.1 row row').2.1
      exact ⟨b, (hB b).mpr (Or.inr ((hU b).mpr ⟨L', hL, e ▸ bl⟩)), bt⟩

end YesMetaZFC.SetTheory.Combinatorics
