import YesMetaZFC.SetTheory.Combinatorics.UltrafilterDomination
import YesMetaZFC.SetTheory.Combinatorics.FiniteMaxFunctions
import YesMetaZFC.SetTheory.Filter.FiniteBase

/-! # Canjar 构造中同时加入比较集 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_filter_basis_d / ev_filter_basis_m (p B) in M :=
  ⟪B ⊆ p ∧ ∀ T ∈ p, ∃ b ∈ B, b ⊆ T⟫

set_predicate Ev_free_d / ev_free_m (ω p) in M using I :=
  ⟪∀ T, finite_sat_l(ω, T) → T ∉ p⟫

private set_predicate Ev_comparisons_d / ev_comparisons_m (ω H g T) in M using I :=
  ⟪∃ f ∈ H, Ev_compare_set_d(ω, f, g, T)⟫

private set_predicate Ev_compare_witness_d / ev_compare_witness_m (ω H g T f) in M using I :=
  ⟪f ∈ H ∧ Ev_compare_set_d(ω, f, g, T)⟫

/-- 对小滤基和小函数族，加入全部比较集后仍有小滤基，并保存自由性。 -/
theorem ev_canjar_adjoin_l (Z : M.Models ZFC) {ω N d μ p Bases H} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hd : Ev_d_d I ω N d) (μd : M.mem μ d)
    (μi : M.IsInfiniteCardinal I ω μ) (hp : IsFilter_d ω p) (free : Ev_free_d I ω p)
    (basis : Ev_filter_basis_d p Bases) (bs : M.CardinalLessOrEqual I Bases μ)
    (hn : M.MemberSubset H N) (hs : M.CardinalLessOrEqual I H μ) :
    ∃ q B g, IsFilter_d ω q ∧ Proper_d q ∧ Ev_free_d I ω q ∧ Ev_filter_basis_d q B ∧
      M.CardinalLessOrEqual I B μ ∧ M.MemberSubset p q ∧ M.mem g N ∧ Ev_incr_d I g ∧
      ∀ f, M.mem f H → Ev_mod_le_d I ω q f g := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨Max, maxN, maxs, sup⟩ := ev_fin_sup_family_l I Z hw hN hn μi hs
  obtain ⟨g, gn, inc, large⟩ := ev_canjar_step_l I Z hw hN hd μd μi bs maxs
    (fun b hb => ⟨hp.1 b (basis.1 b hb), fun bf => free b bf (basis.1 b hb)⟩) maxN
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h ω
  let φ : UnarySchema 3 := {code := closedₛ (ev_comparisons_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push H |>.push g
  obtain ⟨X, hX⟩ := ZF.separation_exists_d h φ ρ P
  have cmp T : M.mem T X ↔ Ev_comparisons_d I ω H g T := by
    have read : φ.denote ρ T ↔ Ev_comparisons_d I ω H g T := readₛ ev_comparisons_sat_l I h.1 ..
    exact (hX T).trans ((and_congr_right fun _ => read).trans ⟨And.right, fun ⟨f, hf, ht⟩ =>
      ⟨(hP T).mpr (fun i hi => ((ht i).mp hi).1), f, hf, ht⟩⟩)
  let ψ : BinarySchema 2 := {code := closedₛ (ev_compare_set_m (𝒞 := 𝒞) (.bound 3) (.bound 1) (.bound 2) .newest)}
  let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push g
  have sat f T : ψ.denote η f T ↔ Ev_compare_set_d I ω f g T := readₛ ev_compare_set_sat_l I h.1 ..
  obtain ⟨v, hv, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η (source := H) (target := X)
    (fun f _ => (ev_compare_set_l I h ω f g).imp fun T ht => (sat f T).mpr ht)
    (fun f _ T U ht hu => h.1.eq_of_same_members T U (fun i => ((sat f T).mp ht i).trans ((sat f U).mp hu i).symm))
    (fun f T hf ht => (cmp T).mpr ⟨f, hf, (sat f T).mp ht⟩)
  have xs := ZF.ordinal_image_bound_l I h μi.1.1 hs hv (fun T ht =>
    ((cmp T).mp ht).imp fun f ⟨hf, compare⟩ => ⟨hf, (read f T).mpr ⟨hf, (sat f T).mpr compare⟩⟩)
  obtain ⟨S, hS⟩ := KP.exists_unionOfTwo K Bases X
  have ss := ZF.infinite_union_two_l I h hw μi bs xs hS
  have sw T (ht : M.mem T S) : M.MemberSubset T ω := ((hS T).mp ht).elim
    (fun hb => hp.1 T (basis.1 T hb)) (fun hx => (hP T).mp ((hX T).mp hx).1)
  have center : Fi_free_centered_d I ω ω S := by
    rintro U ⟨J, js, jf, meet⟩ uf
    obtain ⟨Old, hOld⟩ := KP.intersection_exists_d K J Bases
    obtain ⟨New, hNew⟩ := KP.intersection_exists_d K J X
    obtain ⟨T, ht⟩ := fi_meet_l h ω Old
    have tp := fi_filter_finite_meet_l I h hw hp (ZF.finite_subset_l I h jf (fun x hx => ((hOld x).mp hx).1))
      (fun T ht => basis.1 T ((hOld T).mp ht).2) ht
    obtain ⟨b, hb, bt⟩ := basis.2 T tp
    let θ : BinarySchema 3 := {code := closedₛ (ev_compare_witness_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    have rd T f : θ.denote ρ T f ↔ Ev_compare_witness_d I ω H g T f := readₛ ev_compare_witness_sat_l I h.1 ..
    obtain ⟨_, a, ha, rr⟩ := ZFC.collect_choice_l I Z θ ρ New (fun T ht => by
      obtain ⟨f, fh, hf⟩ := (cmp T).mp ((hNew T).mp ht).2
      exact ⟨f, (rd T f).mpr ⟨fh, hf⟩⟩)
    obtain ⟨L, hL⟩ := ZF.exists_range_of_setFunction h I ha.1 ha.2.1
    have aL : M.IsSetFunctionFromTo I a New L := ⟨ha.1, ha.2.1, fun T ht =>
      (ha.2.2 T ht).imp fun f hf => ⟨(hL f).mpr ⟨T, hf.2⟩, hf.2⟩⟩
    have lf := ZF.finite_image_l I h hw (ZF.finite_subset_l I h jf (fun x hx => ((hNew x).mp hx).1)) aL
      (fun f hf => ((hL f).mp hf).imp fun T Tf => ⟨aL.input_mem_of_pairMember Tf, Tf⟩)
    have lH : M.MemberSubset L H := by
      intro f hf
      obtain ⟨T, Tf⟩ := (hL f).mp hf
      exact ((rd T f).mp (rr T f Tf)).1
    obtain ⟨u, un, sup⟩ := sup L lH lf
    have uw : M.MemberSubset U ω := fun i hi => ((meet i).mp hi).1
    obtain ⟨n, nw, un'⟩ := (fe_fin_iff_bound_l I h hw uw).mp uf
    obtain ⟨k, kb, nk, big⟩ := large b hb u un n nw
    have kw := hp.1 b (basis.1 b hb) k kb
    have ku : M.mem k U := by
      refine (meet k).mpr ⟨kw, fun V hv => ?_⟩
      rcases (hS V).mp (js V hv) with vb | vx
      · exact ((ht k).mp (bt k kb)).2 V ((hOld V).mpr ⟨hv, vb⟩)
      · obtain ⟨f, fl, vf⟩ := aL.2.2 V ((hNew V).mpr ⟨hv, vx⟩)
        obtain ⟨x, _, kx⟩ := ((hN f).mp (hn f (lH f fl))).2.2 k kw
        obtain ⟨y, yw, ky⟩ := ((hN g).mp gn).2.2 k kw
        obtain ⟨z, _, kz⟩ := sup.1.2.2 k kw
        have xz := (sup.2 k z kz).2 f fl x kx
        have zy := big z y kz ky
        exact (((rd V f).mp (rr V f vf)).2 k).mpr ⟨kw, x, y, kx, ky, Or.inl
          (xz.elim (fun xz => ((hw.isOrdinal K).mem yw).transitive z zy x xz) (fun e => e.symm ▸ zy))⟩
    exact KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive k (un' k ku) n nk)
  obtain ⟨B, hb, size⟩ := fi_finite_base_l I h hw μi ss
  obtain ⟨q, hq, proper, incl, free', spec⟩ := fi_centered_filter_l I h hw sw center hb
  have qb : Ev_filter_basis_d q B := ⟨fun T tb => (spec T).mpr
    ⟨fun x hx => ((show Fi_finite_base_d I ω ω S T from (hb T).mp tb).elim fun _ h => ((h.2.2 x).mp hx).1),
      T, tb, fun _ h => h⟩, fun T ht => ((spec T).mp ht).2⟩
  refine ⟨q, B, g, hq, proper, free', qb, size, ?_, gn, inc, ?_⟩
  · intro T ht
    obtain ⟨b, hb, bt⟩ := basis.2 T ht
    exact hq.2.2.1 b T (incl b ((hS b).mpr (Or.inl hb))) bt (hp.1 T ht)
  · intro f fh
    obtain ⟨T, ht, ft⟩ := hv.2.2 f fh
    exact ⟨T, incl T ((hS T).mpr (Or.inr ht)), (sat f T).mp ((read f T).mp ft).2⟩

end YesMetaZFC.SetTheory.Combinatorics
