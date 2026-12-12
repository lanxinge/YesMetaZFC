import YesMetaZFC.SetTheory.Combinatorics.IntervalGrowth
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! # 内部有限函数族的逐点最大值 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_fin_sup_at_d / ev_fin_sup_at_m (H i a) in M using I :=
  ⟪((∃ f ∈ H, Formula.satisfies_orderedPairMem_iff(i, a, f)) ∨ Formula.satisfies_isEmpty_iff(a)) ∧
    ∀ f ∈ H, ∀ b, Formula.satisfies_orderedPairMem_iff(i, b, f) → Ev_ord_le_d(b, a)⟫

set_predicate Ev_fin_sup_d / ev_fin_sup_m (ω H g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g, ω, ω) ∧
    ∀ i a, Formula.satisfies_orderedPairMem_iff(i, a, g) → Ev_fin_sup_at_d(H, i, a)⟫

private set_predicate Ev_finite_values_d / ev_finite_values_m (H i a) in M using I :=
  ⟪∃ f ∈ H, Formula.satisfies_orderedPairMem_iff(i, a, f)⟫

/-- 坐标值的内部有限像或为空，或有一个实际最大元。 -/
theorem ev_fin_sup_l (h : M.Models ZF) {ω N H} (hw : M.IsOmega ω) (hN : M.IsFunctionSpace I N ω ω)
    (sub : M.MemberSubset H N) (fin : Finite_d I ω H) : ∃ g, Ev_fin_sup_d I ω H g := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨z, hz, zw⟩ := hw.1.1
  let φ : BinarySchema 1 := {code := closedₛ (ev_fin_sup_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  have sat i a : φ.denote ρ i a ↔ Ev_fin_sup_at_d I H i a := readₛ ev_fin_sup_at_sat_l I h.1 ..
  have funH f (hf : M.mem f H) := (hN f).mp (sub f hf)
  have le0 x (xw : M.mem x ω) : Ev_ord_le_d z x :=
    (o.compare_eq_l h.1 zw xw).elim Or.inr (fun q => q.elim Or.inl (fun h => (hz x h).elim))
  have value {i a} (ha : Ev_fin_sup_at_d I H i a) : M.mem a ω := ha.1.elim
    (fun ⟨f, hf, ia⟩ => (funH f hf).output_mem_of_pairMember ia) (fun zero =>
      (h.1.eq_of_same_members a z (fun x => iff_of_false (zero x) (hz x))).symm ▸ zw)
  have least {i a b} (ha : Ev_fin_sup_at_d I H i a) (hb : Ev_fin_sup_at_d I H i b) : Ev_ord_le_d a b :=
    ha.1.elim (fun ⟨f, hf, ia⟩ => hb.2 f hf a ia) (fun zero =>
      (h.1.eq_of_same_members a z (fun x => iff_of_false (zero x) (hz x))).symm ▸ le0 b (value hb))
  obtain ⟨g, gf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := ω) (by
    intro i iw
    let ψ : UnarySchema 2 := {code := closedₛ (ev_finite_values_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    obtain ⟨V, hV⟩ := ZF.separation_exists_d h ψ (ρ.push i) ω
    have spec a : M.mem a V ↔ Ev_finite_values_d I H i a := by
      have r : ψ.denote (ρ.push i) a ↔ Ev_finite_values_d I H i a := readₛ ev_finite_values_sat_l I ..
      exact (hV a).trans ((and_congr_right fun _ => r).trans ⟨And.right, fun ⟨f, hf, ia⟩ =>
        ⟨(funH f hf).output_mem_of_pairMember ia, f, hf, ia⟩⟩)
    let η : Env M 1 := ⟨fun _ => i, fun _ => i⟩
    let θ : BinarySchema 1 := {code := closedₛ (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 1))}
    have vals f a : θ.denote η f a ↔ M.PairMember I i a f := by
      simp only [schema_eval, θ, Formula.satisfies_orderedPairMem_iff I]
      rfl
    have vf := ZF.finite_defined_image_l I h hw fin θ η
      (fun f hf => ((funH f hf).2.2 i iw).imp fun a ha => (vals f a).mpr ha.2)
      (fun f hf a b ha hb => (funH f hf).1.2 i a b ((vals f a).mp ha) ((vals f b).mp hb))
      (fun a => (spec a).trans (exists_congr fun f => and_congr_right fun _ => (vals f a).symm))
    classical
    by_cases ne : ∃ a, M.mem a V
    · obtain ⟨a, av, max⟩ := ZF.finite_max_l I h hw o vf (fun x hx => ((hV x).mp hx).1) ne
      exact ⟨a, (sat i a).mpr ⟨Or.inl ((spec a).mp av), fun f hf b ib => max b ((spec b).mpr ⟨f, hf, ib⟩)⟩⟩
    · exact ⟨z, (sat i z).mpr ⟨Or.inr hz, fun f hf b ib => (ne ⟨b, (spec b).mpr ⟨f, hf, ib⟩⟩).elim⟩⟩)
    (fun i _ a b ha hb => by
      have ha := (sat i a).mp ha
      have hb := (sat i b).mp hb
      rcases least ha hb with ab | e
      · rcases least hb ha with ba | e
        · exact (KP.mem_irrefl_d K a ((o.mem (value ha)).transitive b ba a ab)).elim
        · exact e.symm
      · exact e)
    (fun i a _ ha => value ((sat i a).mp ha))
  exact ⟨g, gf, fun i a ia => (sat i a).mp ((read i a).mp ia).2⟩

/-- 取所有有限逐点最大值，仍保留原函数族的无限基数界。 -/
theorem ev_fin_sup_family_l (Z : M.Models ZFC) {ω N H μ} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (sub : M.MemberSubset H N)
    (μi : M.IsInfiniteCardinal I ω μ) (size : M.CardinalLessOrEqual I H μ) :
    ∃ Q, M.MemberSubset Q N ∧ M.CardinalLessOrEqual I Q μ ∧ ∀ J, M.MemberSubset J H → Finite_d I ω J →
      ∃ g, M.mem g Q ∧ Ev_fin_sup_d I ω J g := by
  let h := ZFC.models_zf_l Z
  obtain ⟨L, hL, ls⟩ := ZF.finite_family_space_l I h hw μi size
  let φ : BinarySchema 1 := {code := closedₛ (ev_fin_sup_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat J g : φ.denote ρ J g ↔ Ev_fin_sup_d I ω J g := readₛ ev_fin_sup_sat_l I h.1 ..
  obtain ⟨_, f, hf, read⟩ := ZFC.collect_choice_l I Z φ ρ L (fun J hj => by
    obtain ⟨sub', fin⟩ := (hL J).mp hj
    exact (ev_fin_sup_l I h hw hN (fun a ha => sub a (sub' a ha)) fin).imp fun g hg => (sat J g).mpr hg)
  obtain ⟨Q, hQ⟩ := ZF.exists_range_of_setFunction h I hf.1 hf.2.1
  have fq : M.IsSetFunctionFromTo I f L Q := ⟨hf.1, hf.2.1, fun J hj =>
    (hf.2.2 J hj).imp fun g hg => ⟨(hQ g).mpr ⟨J, hg.2⟩, hg.2⟩⟩
  exact ⟨Q, fun g hg => ((hQ g).mp hg).elim fun J jg => (hN g).mpr ((sat J g).mp (read J g jg)).1,
    ZF.ordinal_image_bound_l I h μi.1.1 ls fq (fun g hg => ((hQ g).mp hg).imp fun J jg =>
      ⟨fq.input_mem_of_pairMember jg, jg⟩), fun J sj fj =>
      (fq.2.2 J ((hL J).mpr ⟨sj, fj⟩)).imp fun g hg => ⟨hg.1, (sat J g).mp (read J g hg.2)⟩⟩

end YesMetaZFC.SetTheory.Combinatorics
