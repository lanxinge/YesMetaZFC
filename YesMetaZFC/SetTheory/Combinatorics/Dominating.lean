import YesMetaZFC.SetTheory.Combinatorics.Bounding
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 内部自然数函数的支配数 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_dom_d / ev_dom_m (ω N F) in M using I :=
  ⟪F ⊆ N ∧ ∀ f ∈ N, ∃ g ∈ F, Ev_le_d(ω, f, g)⟫

set_predicate Ev_dom_size_d / ev_dom_size_m (ω N κ) in M using I :=
  ⟪∃ F, Ev_dom_d(ω, N, F) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F, κ)⟫

set_predicate Ev_d_d / ev_d_m (ω N κ) in M using I :=
  ⟪Ev_dom_size_d(ω, N, κ) ∧ ∀ α ∈ κ, ¬ Ev_dom_size_d(ω, N, α)⟫

theoremₛ ev_le_refl_l {ω f} (hω : M.IsOmega ω) (hf : M.IsSetFunction I f) : Ev_le_d I ω f f := by
  obtain ⟨z, _, zw⟩ := hω.1.1
  exact ⟨z, zw, fun i _ _ a b ia ib => Or.inr (hf.2 i a b ia ib)⟩

/-- 已知的支配族提供最小序数搜索的起点，所得最小序数为基数。 -/
theoremₛ ev_d_exists_l (Z : M.Models ZFC) {ω N} (hω)
    (hN : M.IsFunctionSpace I N ω ω) : ∃ κ, M.IsCardinal I κ ∧ Ev_d_d I ω N κ := by
  let h := ZFC.models_zf_l Z
  obtain ⟨α, f, ao, hf, onto⟩ := ZFC.ordinal_enum_l Z I N
  have size := ZF.ordinal_image_bound_l I h ao (ZF.exists_inclusionInjection h I (fun _ => id)) hf onto
  let φ : UnarySchema 2 := {code := closedₛ (ev_dom_size_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push N
  have read a : φ.denote ρ a ↔ Ev_dom_size_d I ω N a := readₛ ev_dom_size_sat_l I h.1 ..
  obtain ⟨κ, ko, hk, min⟩ := ZF.ordinal_min_l h φ ρ ao ((read α).mpr
    ⟨N, ⟨fun _ h => h, fun f hf => ⟨f, hf, ev_le_refl_l I hω ((hN f).mp hf).1⟩⟩, size⟩)
  have hd : Ev_d_d I ω N κ := ⟨(read κ).mp hk, fun a ha hd => min a ha ((read a).mpr hd)⟩
  refine ⟨κ, ⟨ko, fun a ha eq => ?_⟩, hd⟩
  obtain ⟨F, dom, g, hg⟩ := hd.1
  obtain ⟨v, hv⟩ := eq.symm h I
  exact hd.2 a ha ⟨F, dom, ZF.exists_compositionInjection h I hg hv.1⟩

/-- 最小支配数给出按该基数编号的实际支配族。 -/
theoremₛ ev_dom_enum_l (h : M.Models ZF) {ω N d} (hN)
    (hd : Ev_d_d I ω N d) : ∃ F e, Ev_dom_d I ω N F ∧ M.IsSetFunctionFromTo I e d F ∧ M.IsSetSurjectiveOnto I e d F := by
  obtain ⟨F, dom, f, hf⟩ := hd.1
  obtainₛ x, hx := ⟪idₛ(ω)⟫ using I
  obtain ⟨g, hg, _⟩ := dom.2 x ((hN x).mpr hx.1.1)
  obtain ⟨e, he, back⟩ := ZF.injection_retract_l I h hf (fun _ h => h) hg
  exact ⟨F, e, dom, he, fun a ha => (hf.1.2.2 a ha).imp fun i hi => ⟨hi.1, back a i hi.2⟩⟩

theoremₛ ev_d_gt_omega_l (h) .. (hω hN)
    (dc : M.IsCardinal I d) (hd) : M.mem ω d := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  have uncountable (sub : M.MemberSubset d ω) : False := by
    obtain ⟨F, dom, f, hf⟩ := hd.1
    obtainₛ g, hg := ⟪d ↪ ω⟫ using I via sub
    obtain ⟨u, hu, bound⟩ := ev_countable_bound_l I h hω hN dom.1 (ZF.exists_compositionInjection h I hf hg)
    exact ev_space_unbound_l I h hω hN ⟨u, hu, fun x hx => by
      obtain ⟨v, hv, xv⟩ := dom.2 x hx
      exact ev_le_trans_l I K hω ((hN v).mp (dom.1 v hv)) ((hN u).mp hu) xv (bound v hv)⟩
  rcases KP.ordinal_trichotomy_l K o dc.1 with e | lt | lt
  · exact (uncountable (e ▸ fun _ h => h)).elim
  · exact lt
  · exact (uncountable (o.transitive d lt)).elim

/-- 自然数函数图由可数积的子集编码。 -/
theoremₛ ev_space_le_power_l (h) {ω N P} (hω hN) (hP : M.IsPowerSetOf P ω) : M.CardinalLessOrEqual I N P := by
  obtainₛ X, hX := ⟪ω × ω⟫ using I
  obtainₛ Q, hQ := ⟪𝒫(X)⟫
  have ww : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection h I (fun _ h => h)
  obtain ⟨k, hk⟩ := ZF.countable_product_l I h hω ww ww hX
  obtain ⟨g, hg⟩ := ZF.power_injection_l I h hQ hP hk
  obtainₛ f, hf := ⟪N ↪ Q⟫ using I via (fun f hf => (hQ f).mpr (by
    let ff := (hN f).mp hf
    intro p hp
    obtain ⟨i, j, ij⟩ := ff.1.1 p hp
    have pair : M.PairMember I i j f := ⟨p, ij, hp⟩
    exact (hX p).mpr ⟨i, ff.input_mem_of_pairMember pair, j, ff.output_mem_of_pairMember pair, ij⟩))
  balance [ZF.exists_compositionInjection]

theoremₛ ev_d_le_continuum_l (h) {ω N d P c} (hω hN hP) (hc : M.IsCardinalOf I c P)
    (dc hd) : M.CardinalLessOrEqual I d c := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP h) dc.1 hc.1.1 with eq | lt | lt
  · exact ZF.exists_inclusionInjection h I (eq ▸ fun _ h => h)
  · balance [ZF.exists_inclusionInjection, hc.1.1.transitive]
  · obtain ⟨f, hf⟩ := ev_space_le_power_l I h hω hN hP
    obtain ⟨g, hg⟩ := hc.2.symm h I
    exact (hd.2 c lt ⟨N, ⟨fun _ h => h, fun f hf => ⟨f, hf, ev_le_refl_l I hω ((hN f).mp hf).1⟩⟩,
      ZF.exists_compositionInjection h I hf hg.1⟩).elim

theoremₛ ev_not_dominating_l {ω N d F α} (hd) (ha : M.mem α d)
    (sub : M.MemberSubset F N) (size : M.CardinalLessOrEqual I F α) :
    ∃ f, M.mem f N ∧ ∀ g, M.mem g F → ¬ Ev_le_d I ω f g := by
  apply Classical.byContradiction
  intro hn
  exact hd.2 α ha ⟨F, ⟨sub, fun f hf => Classical.byContradiction (fun he => hn ⟨f, hf,
    fun g hg h => he ⟨g, hg, h⟩⟩)⟩, size⟩

/-- 支配族若有公共上界，该上界就支配整个函数空间。 -/
theoremₛ ev_b_le_d_l (h) {ω N b d} (hw hN) (bc : M.IsCardinal I b) (dc)
    (hb : Ev_b_d I ω N b) (hd) : b = d ∨ M.mem b d := by
  let K := ZF.modelsKP h
  rcases KP.ordinal_trichotomy_l K bc.1 dc.1 with eq | lt | lt
  · exact Or.inl eq
  · exact Or.inr lt
  · obtain ⟨F, dom, size⟩ := hd.1
    obtain ⟨g, gn, upper⟩ := ev_small_bound_l I hb lt dom.1 size
    exact (ev_space_unbound_l I h hw hN ⟨g, gn, fun f fn => by
      obtain ⟨k, kf, fk⟩ := dom.2 f fn
      exact ev_le_trans_l I K hw ((hN k).mp (dom.1 k kf)) ((hN g).mp gn) fk (upper k kf)⟩).elim

end YesMetaZFC.SetTheory.Combinatorics
