import YesMetaZFC.SetTheory.Combinatorics.Bounding
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 区间分裂论证中的自然数迭代 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_ord_le_d / ev_ord_le_m (a b) in M :=
  ⟪a ∈ b ∨ Formula.satisfies_extensionalEq_iff_eq(a, b)⟫

set_predicate Ev_incr_d / ev_incr_m (q) in M using I :=
  ⟪∀ i j a b, i ∈ j → Formula.satisfies_orderedPairMem_iff(i, a, q) →
    Formula.satisfies_orderedPairMem_iff(j, b, q) → a ∈ b⟫

set_predicate Ev_major_d / ev_major_m (ω q g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g, ω, ω) ∧ Ev_incr_d(g) ∧
    ∀ i a b, Formula.satisfies_orderedPairMem_iff(i, a, q) →
      Formula.satisfies_orderedPairMem_iff(i, b, g) → Ev_ord_le_d(a, b)⟫

private set_predicate Ev_rise_d / ev_rise_m (q i x y) in M using I :=
  ⟪x ∈ y ∧ ∀ j a, Formula.satisfies_isSuccessor_iff(j, i) →
    Formula.satisfies_orderedPairMem_iff(j, a, q) → a ∈ y⟫

/-- 每个自然数函数在内部有一个严格递增的逐点上界。 -/
theorem ev_major_l (Z : M.Models ZFC) {ω q} (hω : M.IsOmega ω)
    (hq : M.IsSetFunctionFromTo I q ω ω) : ∃ g, Ev_major_d I ω q g := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  obtain ⟨e, he, hew⟩ := hω.1.1
  obtain ⟨a, ha, hqa⟩ := hq.2.2 e hew
  let φ : UnarySchema 3 := {code := closedₛ (ev_rise_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => q, fun _ => q⟩
  have sat i x y : φ.denote ((ρ.push i).push x) y ↔ Ev_rise_d I q i x y :=
    readₛ ev_rise_sat_l I ..
  obtain ⟨g, hg, zero, step⟩ := ZFC.indexed_choice_l I Z φ ρ hω ha (by
    intro i x hi hx
    obtain ⟨j, hj, hjw⟩ := hω.1.2 i hi
    obtain ⟨b, hb, hqb⟩ := hq.2.2 j hjw
    have bound : ∃ v, M.mem v ω ∧ M.mem x v ∧ M.mem b v := by
      rcases o.compare_eq_l z.1 hx hb with rfl | h | h
      · obtain ⟨w, hw, hww⟩ := hω.1.2 x hx
        exact ⟨w, hww, hw.predecessor_mem, hw.predecessor_mem⟩
      · obtain ⟨w, hw, hww⟩ := hω.1.2 b hb
        exact ⟨w, hww, (hw x).mpr (Or.inl h), hw.predecessor_mem⟩
      · obtain ⟨w, hw, hww⟩ := hω.1.2 x hx
        exact ⟨w, hww, hw.predecessor_mem, (hw b).mpr (Or.inl h)⟩
    obtain ⟨v, hv, h1, h2⟩ := bound
    exact ⟨v, hv, (sat i x v).mpr ⟨h1, fun j' a h a' =>
      hq.1.2 j a b ((h.eq z.1 hj) ▸ a') hqb ▸ h2⟩⟩)
  let η : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have lt a b : (RelationSchema.membership : BinarySchema 0).denote η a b ↔ M.mem a b := by
    simp only [RelationSchema.membership, schema_eval, Formula.satisfies_mem_iff]
    rfl
  have inc i j a b (hij : M.mem i j) (hia : M.PairMember I i a g) (hjb : M.PairMember I j b g) :
      M.mem a b := (lt a b).mp (ZF.rel_chain_l I z RelationSchema.membership η hω hg
    (fun a b c _ _ hc ab bc => (lt a c).mpr ((o.mem hc).transitive b ((lt b c).mp bc) a ((lt a b).mp ab)))
    (fun i j a b hj hia hjb => (lt a b).mpr ((sat i a b).mp (step i j a b hj hia hjb)).1)
      i j a b hij hia hjb)
  refine ⟨g, hg, inc, fun i b c hib hic => ?_⟩
  classical
  have hi := hg.input_mem_of_pairMember hic
  by_cases ne : ∃ j, M.mem j i
  · obtain ⟨j, hj, h⟩ := hω.exists_predecessor_of_mem_of_nonempty z hi ne
    obtain ⟨d, _, hjd⟩ := hg.2.2 j hj
    exact Or.inl (((sat j d c).mp (step j i d c h hjd hic)).2 i b h hib)
  · have empty j (hj : M.mem j i) : False := ne ⟨j, hj⟩
    have ie := z.1.eq_of_same_members i e (fun x => iff_of_false (empty x) (he x))
    subst i
    exact Or.inr ((hq.1.2 e b a hib hqa).trans (hg.1.2 e c a hic (zero e he)).symm)

/-- 无界族可以选成同规模的严格递增函数族。 -/
theorem ev_incr_unbounded_l (Z : M.Models ZFC) {ω N κ} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hκ : M.IsOrdinal κ) (hb : Ev_b_d I ω N κ) :
    ∃ H, M.MemberSubset H N ∧ ¬ Ev_bound_d I ω N H ∧ M.CardinalLessOrEqual I H κ ∧
      ∀ q, M.mem q H → Ev_incr_d I q := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  obtain ⟨F, hF, hu, hFκ⟩ := hb.1
  let φ : BinarySchema 1 := {code := closedₛ (ev_major_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat q g : φ.denote ρ q g ↔ Ev_major_d I ω q g := readₛ ev_major_sat_l I z.1 ..
  obtain ⟨U, D, hD, hd⟩ := ZFC.collect_choice_l I Z φ ρ F (fun q hq =>
    (ev_major_l I Z hω ((hN q).mp (hF q hq))).imp fun g h => (sat q g).mpr h)
  obtain ⟨H, hH⟩ := ZF.exists_range_of_setFunction z I hD.1 hD.2.1
  have read q g (h : M.PairMember I q g D) := (sat q g).mp (hd q g h)
  have DH : M.IsSetFunctionFromTo I D F H := ⟨hD.1, hD.2.1, fun q hq =>
    (hD.2.2 q hq).imp fun g h => ⟨(hH g).mpr ⟨q, h.2⟩, h.2⟩⟩
  refine ⟨H, fun g hg => ((hH g).mp hg).elim fun q h => (hN g).mpr (read q g h).1,
    ?_, ZF.ordinal_image_bound_l I z hκ hFκ DH (fun g hg =>
      ((hH g).mp hg).imp fun q h => ⟨hD.input_mem_of_pairMember h, h⟩),
    fun g hg => ((hH g).mp hg).elim fun q h => (read q g h).2.1⟩
  rintro ⟨g, hg, h⟩
  apply hu
  refine ⟨g, hg, fun q hq => ?_⟩
  obtain ⟨r, hr, hqr⟩ := DH.2.2 q hq
  obtain ⟨rω, _, le⟩ := read q r hqr
  obtain ⟨e, _, he⟩ := hω.1.1
  exact ev_le_trans_l I K hω rω ((hN g).mp hg)
    ⟨e, he, fun i _ _ a b ha hb => le i a b ha hb⟩ (h r hr)


set_predicate Ev_nondec_d / ev_nondec_m (f) in M using I :=
  ⟪∀ i j a b, i ∈ j → Formula.satisfies_orderedPairMem_iff(i, a, f) →
    Formula.satisfies_orderedPairMem_iff(j, b, f) → Ev_ord_le_d(a, b)⟫

set_predicate Ev_step_small_d / ev_step_small_m (f q i) in M using I :=
  ⟪∀ j a b c, Formula.satisfies_isSuccessor_iff(j, i) →
    Formula.satisfies_orderedPairMem_iff(i, a, q) → Formula.satisfies_orderedPairMem_iff(j, b, q) →
    Formula.satisfies_orderedPairMem_iff(a, c, f) → b ∈ c⟫

private set_predicate Ev_orbit_d / ev_orbit_m (ω f n s) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(s, ω, ω) ∧
    (∀ e ∈ ω, Formula.satisfies_isEmpty_iff(e) → Formula.satisfies_orderedPairMem_iff(e, n, s)) ∧
    ∀ i j a b, Formula.satisfies_isSuccessor_iff(j, i) →
      Formula.satisfies_orderedPairMem_iff(i, a, s) → Formula.satisfies_orderedPairMem_iff(j, b, s) →
      Formula.satisfies_orderedPairMem_iff(a, b, f)⟫

private set_predicate Ev_iter_value_d / ev_iter_value_m (ω f n b) in M using I :=
  ⟪∃ s, Ev_orbit_d(ω, f, n, s) ∧ Formula.satisfies_orderedPairMem_iff(n, b, s)⟫

private set_predicate Ev_bad_d / ev_bad_m (q s t i) in M using I :=
  ⟪i ∉ t ∧ ∃ a b, Formula.satisfies_orderedPairMem_iff(i, a, q) ∧
    Formula.satisfies_orderedPairMem_iff(i, b, s) ∧ b ∈ a⟫

/-- 若 q 的相邻项最终总落在 f 给出的增长界下，n ↦ fⁿ(n) 最终支配 q。 -/
theorem ev_iter_dom_l (Z : M.Models ZFC) {ω N f} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hf : M.IsSetFunctionFromTo I f ω ω)
    (mono : Ev_nondec_d I f) (up : ∀ i a, M.PairMember I i a f → M.mem i a) :
    ∃ g, M.mem g N ∧ ∀ q, M.mem q N →
      (∃ t, M.mem t ω ∧ ∀ i, M.mem i ω → ¬ M.mem i t → Ev_step_small_d I f q i) → Ev_le_d I ω q g := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  let φ : BinarySchema 2 := {code := closedₛ (ev_iter_value_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push f
  have sat n b : φ.denote ρ n b ↔ Ev_iter_value_d I ω f n b := readₛ ev_iter_value_sat_l I z.1 ..
  obtain ⟨g, hg, hg'⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := ω) (by
    intro n hn
    obtain ⟨s, hs, hzero, he⟩ := ZFC.iterate_l I z hω hf hn
    obtain ⟨b, hb, hnb⟩ := hs.2.2 n hn
    exact ⟨b, hb, (sat n b).mpr ⟨s, ⟨hs, fun e _ he' => hzero e he', he⟩, hnb⟩⟩)
  refine ⟨g, (hN g).mpr hg, fun q hq ⟨t, ht, small⟩ => ?_⟩
  have qf := (hN q).mp hq
  obtain ⟨c, hc, htc⟩ := qf.2.2 t ht
  have bound : ∃ v, M.mem v ω ∧ M.MemberSubset t v ∧ M.MemberSubset c v := by
    rcases o.compare_eq_l z.1 ht hc with rfl | h | h
    · exact ⟨t, ht, fun _ h => h, fun _ h => h⟩
    · exact ⟨c, hc, (o.mem hc).transitive t h, fun _ h => h⟩
    · exact ⟨t, ht, fun _ h => h, (o.mem ht).transitive c h⟩
  obtain ⟨v, hv, htv, hcv⟩ := bound
  refine ⟨v, hv, fun n hn hn' a b hna hnb => ?_⟩
  have hnt (h : M.mem n t) : False := hn' (htv n h)
  have hnc (h : M.mem n c) : False := hn' (hcv n h)
  obtain ⟨s, ⟨sf, start, step⟩, snb⟩ := (sat n b).mp (hg' n b hnb)
  let η : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have lt x y : (RelationSchema.membership : BinarySchema 0).denote η x y ↔ M.mem x y := by
    simp only [RelationSchema.membership, schema_eval, Formula.satisfies_mem_iff]
    rfl
  have inc := ZF.rel_chain_l I z RelationSchema.membership η hω sf
    (fun x y u _ _ hu xy yu => (lt x u).mpr ((o.mem hu).transitive y ((lt y u).mp yu) x ((lt x y).mp xy)))
    (fun i j x y hj hi hj' => (lt x y).mpr (up x y (step i j x y hj hi hj')))
  obtain ⟨e, he, heω⟩ := hω.1.1
  have ge i y (hiy : M.PairMember I i y s) : Ev_ord_le_d n y := by
    have h0 := start e heω he
    rcases o.compare_eq_l z.1 heω (sf.input_mem_of_pairMember hiy) with rfl | h | h
    · exact Or.inr (sf.1.2 e n y h0 hiy)
    · exact Or.inl ((lt n y).mp (inc e i n y h h0 hiy))
    · exact (he i h).elim
  have no (hba : M.mem b a) : False := by
    let χ : UnarySchema 3 := {code := closedₛ (ev_bad_m (𝒞 := 𝒞)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
    let ξ := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push s).push t
    have read i : χ.denote ξ i ↔ Ev_bad_d I q s t i := readₛ ev_bad_sat_l I ..
    obtain ⟨i, oi, hi, least⟩ := ZF.ordinal_min_l z χ ξ (o.mem hn)
      ((read n).mpr ⟨hnt, a, b, hna, snb, hba⟩)
    obtain ⟨hit, x, y, hix, hiy, hyx⟩ := (read i).mp hi
    have hiω := qf.input_mem_of_pairMember hix
    rcases o.compare_eq_l z.1 ht hiω with rfl | hti | hti
    · have e := qf.1.2 t x c hix htc
      subst x
      exact (ge t y hiy).elim
        (fun h => hnc ((o.mem hc).transitive y hyx n h))
        (fun h => hnc (h.symm ▸ hyx))
    · obtain ⟨j, hj, hji⟩ := hω.exists_predecessor_of_mem_of_nonempty z hiω ⟨t, hti⟩
      have hjt (h : M.mem j t) : False :=
        ((hji t).mp hti).elim (fun h' => KP.mem_irrefl_d K t ((o.mem ht).transitive j h t h'))
          (fun e => KP.mem_irrefl_d K j ((z.1.eq_of_same_members t j e) ▸ h))
      obtain ⟨u, hu, hju⟩ := qf.2.2 j hj
      obtain ⟨w, hw, hjw⟩ := sf.2.2 j hj
      have le : Ev_ord_le_d u w := (o.compare_eq_l z.1 hu hw).elim Or.inr (fun h =>
        Or.inl (h.resolve_right (fun h' => least j hji.predecessor_mem ((read j).mpr ⟨hjt, u, w, hju, hjw, h'⟩))))
      obtain ⟨d, _, hud⟩ := hf.2.2 u hu
      have hwy := step j i w y hji hjw hiy
      have hxd := small j hj hjt i u x d hji hju hix hud
      have hyω := sf.output_mem_of_pairMember hiy
      have hxy : M.mem x y := le.elim
        (fun h => (mono u w d y h hud hwy).elim ((o.mem hyω).transitive d · x hxd) (fun e => e ▸ hxd))
        (fun e => hf.1.2 w d y (e ▸ hud) hwy ▸ hxd)
      exact KP.mem_irrefl_d K y ((o.mem hyω).transitive x hxy y hyx)
    · exact hit hti
  exact (o.compare_eq_l z.1 (qf.output_mem_of_pairMember hna) (hg.output_mem_of_pairMember hnb)).elim
    Or.inr (fun h => Or.inl (h.resolve_right no))


end YesMetaZFC.SetTheory.Combinatorics

