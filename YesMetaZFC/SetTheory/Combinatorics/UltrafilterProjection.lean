import YesMetaZFC.SetTheory.Combinatorics.CanjarAdjunction
import YesMetaZFC.SetTheory.Filter.Pushforward

/-! # 推前保留小滤基与模超滤子支配族的大小界 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_image_d / ev_image_m (f A B) in M using I :=
  ⟪∀ y, y ∈ B ↔ ∃ x ∈ A, Formula.satisfies_orderedPairMem_iff(x, y, f)⟫

theorem ev_image_l (h : M.Models ZF) {D E f A} (fn : M.IsSetFunctionFromTo I f D E) (ad : M.MemberSubset A D) :
    ∃ B, Ev_image_d I f A B := by
  obtain ⟨g, hg⟩ := ZF.exists_restriction h I f A
  have gt := hg.isSetFunctionFromTo fn ad
  obtain ⟨B, hB⟩ := ZF.exists_range_of_setFunction h I gt.1 gt.2.1
  exact ⟨B, fun y => (hB y).trans (exists_congr fun x => hg.2 x y)⟩

/-- 滤基逐个取像即可生成推前滤子，大小保持原滤基的序数界。 -/
theorem ev_push_basis_l (h : M.Models ZF) {D E f U V B μ} (fn : M.IsSetFunctionFromTo I f D E)
    (hu : IsFilter_d D U) (push : Fi_push_d I E f U V) (basis : Ev_filter_basis_d U B)
    (μo : M.IsOrdinal μ) (bs : M.CardinalLessOrEqual I B μ) :
    ∃ C, Ev_filter_basis_d V C ∧ M.CardinalLessOrEqual I C μ := by
  let φ : BinarySchema 1 := {code := closedₛ (ev_image_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have sat A T : φ.denote ρ A T ↔ Ev_image_d I f A T := readₛ ev_image_sat_l I ..
  obtain ⟨g, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := B) (target := V)
    (fun A ha => (ev_image_l I h fn (hu.1 A (basis.1 A ha))).imp fun T ht => (sat A T).mpr ht)
    (fun A _ T C ht hc => h.1.eq_of_same_members T C (fun y => ((sat A T).mp ht y).trans ((sat A C).mp hc y).symm))
    (fun A T ha ht => by
      have im := (sat A T).mp ht
      obtain ⟨S, hs⟩ := fe_pull_exists_l I h fn T
      exact (push T).mpr ⟨fun y hy => ((im y).mp hy).elim fun x ⟨_, xy⟩ => fn.output_mem_of_pairMember xy,
        S, hu.2.2.1 A S (basis.1 A ha) (fun x hx => by
          obtain ⟨y, _, xy⟩ := fn.2.2 x (hu.1 A (basis.1 A ha) x hx)
          exact (hs x).mpr ⟨y, (im y).mpr ⟨x, hx, xy⟩, xy⟩)
          (fun x hx => ((hs x).mp hx).elim fun y ⟨_, xy⟩ => fn.input_mem_of_pairMember xy), hs⟩)
  obtain ⟨C, hc⟩ := ZF.exists_range_of_setFunction h I hg.1 hg.2.1
  have gc : M.IsSetFunctionFromTo I g B C := ⟨hg.1, hg.2.1, fun A ha =>
    (hg.2.2 A ha).imp fun T ht => ⟨(hc T).mpr ⟨A, ht.2⟩, ht.2⟩⟩
  refine ⟨C, ⟨fun T ht => ((hc T).mp ht).elim fun A at' => hg.output_mem_of_pairMember at', ?_⟩,
    ZF.ordinal_image_bound_l I h μo bs gc (fun T ht => ((hc T).mp ht).imp fun A at' =>
      ⟨hg.input_mem_of_pairMember at', at'⟩)⟩
  intro T tv
  obtain ⟨_, S, su, pre⟩ := (push T).mp tv
  obtain ⟨A, ab, as⟩ := basis.2 S su
  obtain ⟨W, wc, aw⟩ := gc.2.2 A ab
  refine ⟨W, wc, fun y hy => ?_⟩
  obtain ⟨x, hx, xy⟩ := ((sat A W).mp ((read A W).mp aw).2 y).mp hy
  obtain ⟨z, zt, xz⟩ := (pre x).mp (as x hx)
  exact fn.1.2 x z y xz xy ▸ zt

set_predicate Ev_fiber_upper_d / ev_fiber_upper_m (ω f g h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h, ω, ω) ∧ ∀ i j a b,
    Formula.satisfies_orderedPairMem_iff(i, j, f) → Formula.satisfies_orderedPairMem_iff(i, a, g) →
    Formula.satisfies_orderedPairMem_iff(j, b, h) → Ev_ord_le_d(a, b)⟫

private set_predicate Ev_fiber_values_d / ev_fiber_values_m (f g j a) in M using I :=
  ⟪∃ i, Formula.satisfies_orderedPairMem_iff(i, j, f) ∧ Formula.satisfies_orderedPairMem_iff(i, a, g)⟫

private set_predicate Ev_fiber_max_d / ev_fiber_max_m (f g j b) in M using I :=
  ⟪(Ev_fiber_values_d(f, g, j, b) ∨ Formula.satisfies_isEmpty_iff(b)) ∧
    ∀ a, Ev_fiber_values_d(f, g, j, a) → Ev_ord_le_d(a, b)⟫

theorem ev_fiber_upper_l (h : M.Models ZF) {ω f g} (hw : M.IsOmega ω)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω)
    (fib : Fi_finite_to_one_d I ω f) : ∃ u, Ev_fiber_upper_d I ω f g u := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨z, hz, zw⟩ := hw.1.1
  let φ : BinarySchema 2 := {code := closedₛ (ev_fiber_max_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push g
  have sat j b : φ.denote ρ j b ↔ Ev_fiber_max_d I f g j b := readₛ ev_fiber_max_sat_l I h.1 ..
  have value {j b} (hb : Ev_fiber_max_d I f g j b) : M.mem b ω := hb.1.elim
    (fun ⟨i, _, ib⟩ => gf.output_mem_of_pairMember ib) (fun zero =>
      (h.1.eq_of_same_members b z (fun x => iff_of_false (zero x) (hz x))).symm ▸ zw)
  have le0 b (bw : M.mem b ω) : Ev_ord_le_d z b :=
    (o.compare_eq_l h.1 zw bw).elim Or.inr (fun c => c.elim Or.inl (fun hb => (hz b hb).elim))
  have least {j a b} (ha : Ev_fiber_max_d I f g j a) (hb : Ev_fiber_max_d I f g j b) : Ev_ord_le_d a b :=
    ha.1.elim (hb.2 a) (fun za => (h.1.eq_of_same_members a z (fun x => iff_of_false (za x) (hz x))).symm ▸ le0 b (value hb))
  obtain ⟨u, uf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := ω) (by
    intro j _
    obtain ⟨S, hs⟩ := KP.exists_singleton K j
    obtain ⟨A, ha⟩ := fe_pull_exists_l I h ff S
    have cell : Fi_fiber_d I f j A := fun i => (ha i).trans ⟨fun ⟨x, xs, ix⟩ => (hs x).mp xs ▸ ix,
      fun ij => ⟨j, (hs j).mpr rfl, ij⟩⟩
    have aw : M.MemberSubset A ω := fun i hi => ff.input_mem_of_pairMember ((cell i).mp hi)
    obtain ⟨V, hV⟩ := ev_image_l I h gf aw
    have eq a : M.mem a V ↔ Ev_fiber_values_d I f g j a :=
      (hV a).trans (exists_congr fun i => and_congr (cell i) Iff.rfl)
    obtain ⟨r, hr⟩ := ZF.exists_restriction h I g A
    have rt := hr.isSetFunctionFromTo gf aw
    have rv : M.IsSetFunctionFromTo I r A V := ⟨rt.1, rt.2.1, fun i hi => (gf.2.2 i (aw i hi)).imp fun a ha =>
      ⟨(hV a).mpr ⟨i, hi, ha.2⟩, (hr.2 i a).mpr ⟨hi, ha.2⟩⟩⟩
    have vf := ZF.finite_image_l I h hw (fib j A cell) rv (fun a av => ((hV a).mp av).imp
      fun i ⟨hi, ia⟩ => ⟨hi, (hr.2 i a).mpr ⟨hi, ia⟩⟩)
    classical
    by_cases ne : ∃ a, M.mem a V
    · obtain ⟨b, bv, max⟩ := ZF.finite_max_l I h hw o vf
        (fun a av => ((eq a).mp av).elim fun i ⟨_, ia⟩ => gf.output_mem_of_pairMember ia) ne
      exact ⟨b, (sat j b).mpr ⟨Or.inl ((eq b).mp bv), fun a av => max a ((eq a).mpr av)⟩⟩
    · exact ⟨z, (sat j z).mpr ⟨Or.inr hz, fun a av => (ne ⟨a, (eq a).mpr av⟩).elim⟩⟩)
    (fun j _ a b ha hb => by
      have ha := (sat j a).mp ha
      have hb := (sat j b).mp hb
      rcases least ha hb with ab | e
      · rcases least hb ha with ba | e
        · exact (KP.mem_irrefl_d K a ((o.mem (value ha)).transitive b ba a ab)).elim
        · exact e.symm
      · exact e)
    (fun j b _ hb => value ((sat j b).mp hb))
  exact ⟨u, uf, fun i j a b ij ia jb => ((sat j b).mp ((read j b).mp jb).2).2 a ⟨i, ij, ia⟩⟩

/-- 沿有限纤维取最大值，使模原滤子支配族成为模推前滤子的支配族。 -/
theorem ev_push_dom_l (Z : M.Models ZFC) {ω N f U V H μ} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (fn : M.IsSetFunctionFromTo I f ω ω) (fib : Fi_finite_to_one_d I ω f)
    (hu : IsFilter_d ω U) (push : Fi_push_d I ω f U V) (dom : Ev_mod_dom_d I ω N U H)
    (μo : M.IsOrdinal μ) (hs : M.CardinalLessOrEqual I H μ) :
    ∃ Q, Ev_mod_dom_d I ω N V Q ∧ M.CardinalLessOrEqual I Q μ := by
  let h := ZFC.models_zf_l Z
  let o := hw.isOrdinal (ZF.modelsKP h)
  let φ : BinarySchema 2 := {code := closedₛ (ev_fiber_upper_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push f
  have sat g u : φ.denote ρ g u ↔ Ev_fiber_upper_d I ω f g u := readₛ ev_fiber_upper_sat_l I h.1 ..
  obtain ⟨_, v, hv, read⟩ := ZFC.collect_choice_l I Z φ ρ H (fun g hg =>
    (ev_fiber_upper_l I h hw fn ((hN g).mp (dom.1 g hg)) fib).imp fun u hu => (sat g u).mpr hu)
  obtain ⟨Q, hQ⟩ := ZF.exists_range_of_setFunction h I hv.1 hv.2.1
  have vq : M.IsSetFunctionFromTo I v H Q := ⟨hv.1, hv.2.1, fun g hg =>
    (hv.2.2 g hg).imp fun u hu => ⟨(hQ u).mpr ⟨g, hu.2⟩, hu.2⟩⟩
  refine ⟨Q, ⟨fun u hu => ((hQ u).mp hu).elim fun g gu => (hN u).mpr ((sat g u).mp (read g u gu)).1, ?_⟩,
    ZF.ordinal_image_bound_l I h μo hs vq (fun u hu => ((hQ u).mp hu).imp fun g gu => ⟨hv.input_mem_of_pairMember gu, gu⟩)⟩
  intro a ha
  obtain ⟨b, bf, readb⟩ := ZF.exists_compositionFunction h I fn ((hN a).mp ha)
  obtain ⟨g, hg, W, wu, cmp⟩ := dom.2 b ((hN b).mpr bf)
  obtain ⟨u, uq, gu⟩ := vq.2.2 g hg
  have upper := (sat g u).mp (read g u gu)
  obtain ⟨T, hT⟩ := ev_compare_set_l I h ω a u
  obtain ⟨S, hS⟩ := fe_pull_exists_l I h fn T
  have sw : M.MemberSubset S ω := fun i hi => ((hS i).mp hi).elim fun j ⟨_, ij⟩ => fn.input_mem_of_pairMember ij
  refine ⟨u, uq, T, (push T).mpr ⟨fun j hj => ((hT j).mp hj).1, S, hu.2.2.1 W S wu (fun i iw => ?_) sw, hS⟩, hT⟩
  obtain ⟨_, x, y, ix, iy, xy⟩ := (cmp i).mp iw
  obtain ⟨_, j, ij, jx⟩ := (readb i x).mp ix
  have jw := fn.output_mem_of_pairMember ij
  obtain ⟨z, zw, jz⟩ := upper.1.2.2 j jw
  have yz := upper.2 i j y z ij iy jz
  have xz : Ev_ord_le_d x z := by
    rcases xy with xy | rfl <;> rcases yz with yz | rfl
    · exact Or.inl ((o.mem zw).transitive y yz x xy)
    · exact Or.inl xy
    · exact Or.inl yz
    · exact Or.inr rfl
  exact (hS i).mpr ⟨j, (hT j).mpr ⟨jw, x, z, jx, jz, xz⟩, ij⟩

end YesMetaZFC.SetTheory.Combinatorics
