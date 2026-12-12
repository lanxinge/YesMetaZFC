import YesMetaZFC.SetTheory.Combinatorics.PacketSelection
import YesMetaZFC.SetTheory.Combinatorics.Pseudointersection
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! # 无界数以下的单点抽取 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fe_cof_d / fe_cof_m (ω V) in M :=
  ⟪∀ b ∈ ω, ∃ x ∈ V, x ∉ b⟫

private set_predicate Fe_meet_d / fe_meet_m (ω V e) in M :=
  ⟪∀ b ∈ ω, ∃ x ∈ V, x ∈ e ∧ x ∉ b⟫

private set_predicate Fe_row_d / fe_row_m (F V i A) in M using I :=
  ⟪∃ e, Formula.satisfies_orderedPairMem_iff(i, e, F) ∧ ∀ x, x ∈ A ↔ x ∈ V ∧ x ∈ e⟫

private set_predicate Fe_one_d / fe_one_m (V T) in M :=
  ⟪∃ x ∈ V, ∀ y, y ∈ T ↔ Formula.satisfies_extensionalEq_iff_eq(y, x)⟫

/-- 正集要么删去有限个无限交，要么在互异的无限交中按共同截断选点。 -/
theorem fe_point_extract_l (Z : M.Models ZFC) {ω P N E κ a V} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hb : Ev_b_d I ω N κ)
    (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a)
    (ad : Fe_ad_d I ω E) (hV : M.MemberSubset V ω)
    (pos : ∀ F, M.MemberSubset F E → Finite_d I ω F → ∀ b, M.mem b ω →
      ∃ x, M.mem x V ∧ ¬ M.mem x b ∧ ∀ e, M.mem e F → ¬ M.mem x e) :
    ∃ Q, M.MemberSubset Q V ∧ Fe_cof_d ω Q ∧ ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  classical
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  have meet e : Fe_meet_d ω V e ↔ ¬ Fe_orth_d I ω V e := by
    obtain ⟨A, hA⟩ := KP.intersection_exists_d K V e
    rw [fe_orth_iff_inter_l I z hA, fe_fin_iff_bound_l I z hω (fun x hx => hV x ((hA x).mp hx).1)]
    exact ⟨fun h ⟨b, hb, hsub⟩ => (h b hb).elim fun x ⟨hx, he, hn⟩ =>
      hn (hsub x ((hA x).mpr ⟨hx, he⟩)), fun h b hb => by
      apply Classical.byContradiction
      intro hn
      exact h ⟨b, hb, fun x hx => by
        obtain ⟨hv, he⟩ := (hA x).mp hx
        exact Classical.byContradiction (fun hxb => hn ⟨x, hv, he, hxb⟩)⟩⟩
  let φ : UnarySchema 2 := {code := closedₛ (fe_meet_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push V
  obtain ⟨H, hH⟩ := ZF.separation_exists_d z φ ρ E
  have hh e : M.mem e H ↔ M.mem e E ∧ Fe_meet_d ω V e :=
    (hH e).trans (and_congr_right fun _ => by exact readₛ fe_meet_sat_l _ _ _ _)
  by_cases fin : Finite_d I ω H
  · obtain ⟨U, hU⟩ := KP.exists_union K H
    obtain ⟨Q, hQ⟩ := KP.difference_exists_d K U V
    refine ⟨Q, fun x hx => ((hQ x).mp hx).1, fun b hb => ?_, fun e he => ?_⟩
    · obtain ⟨x, hx, hn, h⟩ := pos H (fun e he => ((hh e).mp he).1) fin b hb
      exact ⟨x, (hQ x).mpr ⟨hx, fun hu => ((hU x).mp hu).elim fun e ⟨he, hxe⟩ => h e he hxe⟩, hn⟩
    · by_cases h : M.mem e H
      · obtain ⟨O, hO⟩ := KP.exists_empty K
        exact ⟨O, ZF.finite_empty_l I z hω hO,
          fun x hx he => (((hQ x).mp hx).2 ((hU x).mpr ⟨e, h, he⟩)).elim⟩
      · obtain ⟨F, hF, h⟩ := Classical.byContradiction (fun nh => h ((hh e).mpr ⟨he, (meet e).mpr nh⟩))
        exact ⟨F, hF, fun x hx => h x ((hQ x).mp hx).1⟩
  · obtain ⟨μ, hμ, eq⟩ := ZFC.cardinal_rep_l I Z H
    have sub : M.MemberSubset ω μ := by
      rcases KP.ordinal_trichotomy_l K o hμ.1 with rfl | h | h
      · exact fun _ h => h
      · exact hμ.1.transitive ω h
      · obtain ⟨G, hg⟩ := eq.symm z I
        exact (fin ⟨μ, h, G, hg.1⟩).elim
    obtain ⟨G, hg⟩ := eq
    obtain ⟨_, hsub⟩ := ZF.exists_inclusionInjection z I sub
    obtain ⟨F, hf⟩ := ZF.exists_compositionInjection z I hsub hg.1
    let ψ : BinarySchema 2 := {code := closedₛ (fe_row_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => F, fun _ => F⟩ : Env M 1).push V
    have sat i A : ψ.denote η i A ↔ Fe_row_d I F V i A := readₛ fe_row_sat_l I _ _ _ _ _
    obtain ⟨C, hC, hc⟩ := ZFC.uniformize_formula_l I Z ψ η (X := ω) (Y := P) (by
      intro i hi
      obtain ⟨e, _, he⟩ := hf.1.2.2 i hi
      obtain ⟨A, hA⟩ := KP.intersection_exists_d K V e
      exact ⟨A, (hP A).mpr (fun x hx => hV x ((hA x).mp hx).1), (sat i A).mpr ⟨e, he, hA⟩⟩)
    let θ : UnarySchema 1 := {code := closedₛ (fe_one_m (.bound 1) .newest)}
    let ξ : Env M 1 := ⟨fun _ => V, fun _ => V⟩
    obtain ⟨D, hD⟩ := ZF.separation_exists_d z θ ξ P
    have dd T : M.mem T D ↔ M.mem T P ∧ Fe_one_d V T :=
      (hD T).trans (and_congr_right fun _ => by exact readₛ fe_one_sat_l z.1 _ _ _)
    obtain ⟨O, hO, hOω⟩ := hω.1.1
    have fo := ZF.finite_empty_l I z hω hO
    have size T (hT : M.mem T D) : Finite_d I ω T ∧ ∃ x, M.mem x T := by
      obtain ⟨_, x, _, h⟩ := (dd T).mp hT
      refine ⟨ZF.finite_insert_l I z hω (a := x) fo (fun y => (h y).trans ?_), x, (h x).mpr rfl⟩
      exact ⟨Or.inr, fun h => h.resolve_left (hO y)⟩
    have choose i A (hiA : M.PairMember I i A C) b (hb : M.mem b ω) :
        ∃ T, M.mem T D ∧ M.MemberSubset T A ∧ ∀ x, M.mem x T → ¬ M.mem x b := by
      obtain ⟨e, he, hA⟩ := (sat i A).mp (hc i A hiA)
      obtain ⟨x, hx, he, hn⟩ := ((hh e).mp (hf.1.output_mem_of_pairMember he)).2 b hb
      obtain ⟨T, hT⟩ := KP.exists_singleton K x
      exact ⟨T, (dd T).mpr ⟨(hP T).mpr (fun y hy => ((hT y).mp hy).symm ▸ hV x hx), x, hx, hT⟩,
        fun y hy => ((hT y).mp hy).symm ▸ (hA x).mpr ⟨hx, he⟩,
        fun y hy => ((hT y).mp hy).symm ▸ hn⟩
    have late e (he : M.mem e E) : ∃ n, M.mem n ω ∧
        ∀ i A, ¬ M.mem i n → M.PairMember I i A C → Fe_orth_d I ω A e := by
      have row i A (hiA : M.PairMember I i A C) (hn : ¬ M.PairMember I i e F) : Fe_orth_d I ω A e := by
        obtain ⟨f, hf', hass⟩ := (sat i A).mp (hc i A hiA)
        have hfe : f ≠ e := fun h => hn (h ▸ hf')
        obtain ⟨U, hU, h⟩ := ad.2 f ((hh f).mp (hf.1.output_mem_of_pairMember hf')).1 e he hfe
        exact ⟨U, hU, fun x hx => h x ((hass x).mp hx).2⟩
      by_cases hit : ∃ j, M.PairMember I j e F
      · obtain ⟨j, hj⟩ := hit
        obtain ⟨n, hnj, hn⟩ := hω.1.2 j (hf.1.input_mem_of_pairMember hj)
        exact ⟨n, hn, fun i A hini hiA => row i A hiA (fun h => hini (hf.2 j i e hj h ▸ hnj.predecessor_mem))⟩
      · exact ⟨O, hOω, fun i A _ hiA => row i A hiA (fun h => hit ⟨i, h⟩)⟩
    obtain ⟨Q, _, hu, hl, ho⟩ := fe_diag_select_l I Z hω hP hN hC hb hκ ha hE size choose late
    exact ⟨Q, fun x hx => by
      obtain ⟨T, hT, hxT⟩ := hu x hx
      obtain ⟨_, y, hy, h⟩ := (dd T).mp hT
      exact ((h x).mp hxT).symm ▸ hy,
      fun b hb => by
        obtain ⟨T, _, ht, x, hx, hn⟩ := hl b hb
        exact ⟨x, ht x hx, hn⟩, ho⟩


/-- 用有限集理想的正性直接调用逐点抽取。 -/
theorem fe_ideal_positive_orth_l (Z : M.Models ZFC) {ω P N E κ a V J} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hb : Ev_b_d I ω N κ)
    (ko : M.IsOrdinal κ) (ak : M.mem a κ) (size : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E)
    (vw : M.MemberSubset V ω) (jr : ∀ X, M.mem X J ↔ M.MemberSubset X ω ∧ Finite_d I ω X)
    (pos : ¬ Ideal.Id_fin_extend_d I ω ω J E V) :
    ∃ R, M.MemberSubset R V ∧ Fe_cof_d ω R ∧ ∀ e, M.mem e E → Fe_orth_d I ω R e := by
  let h := ZFC.models_zf_l Z
  refine_balance [fe_point_extract_l]
  intro F fE fin b bw
  apply Classical.byContradiction
  intro no
  have bj := (jr b).mpr ⟨hw.transitive (ZF.modelsKP h) b bw, b, bw, ZF.exists_inclusionInjection h I (fun _ => id)⟩
  refine pos ⟨vw, F, fin, fE, b, bj, fun x xv => ?_⟩
  exact Classical.byContradiction (fun h => no ⟨x, xv, fun xb => h (Or.inl xb),
    fun e he xe => h (Or.inr ⟨e, he, xe⟩)⟩)

/-- 小于无界数的无限 AD 族可添一个新的无限正交成员。 -/
theorem fe_ad_fresh_l (Z : M.Models ZFC) {ω P N E κ a} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hb : Ev_b_d I ω N κ)
    (ko : M.IsOrdinal κ) (ak : M.mem a κ) (size : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E)
    (inf : ¬ Finite_d I ω E) :
    ∃ R, M.MemberSubset R ω ∧ Fe_cof_d ω R ∧ ∀ e, M.mem e E → Fe_orth_d I ω R e := by
  classical
  let h := ZFC.models_zf_l Z
  obtain ⟨J, ideal, jr⟩ := fe_fin_ideal_l I h hw ω
  apply fe_ideal_positive_orth_l I Z hw hP hN hb ko ak size ad (fun _ => id) jr
  rintro ⟨_, F, ff, fe, V, vj, cover⟩
  obtain ⟨A, ae, af⟩ : ∃ A, M.mem A E ∧ ¬ M.mem A F :=
    Classical.byContradiction fun no => inf (ZF.finite_subset_l I h ff (fun A ae =>
      Classical.byContradiction (fun af => no ⟨A, ae, af⟩)))
  have aw := (ad.1 A ae).1
  obtain ⟨U, uj, traces⟩ := Ideal.id_trace_fin_l I h hw ideal ff (X := A) (fun B bf => by
    obtain ⟨T, tj, t⟩ := fe_orth_trace_l I h (fun T tw tf => (jr T).mpr ⟨tw, tf⟩)
      (ad.2 A ae B (fe B bf) (fun eq => af (eq.symm ▸ bf)))
    exact ⟨T, tj, fun x xa xb => t x (aw x xa) xa xb⟩)
  obtain ⟨D, dj, dd⟩ := ideal.2.2.2 V U vj uj
  exact (ad.1 A ae).2 (ZF.finite_subset_l I h ((jr D).mp dj).2 (fun x xa =>
    (dd x).mpr ((cover x (aw x xa)).imp_right (traces x xa))))

private set_predicate Fe_pos_row_d / fe_pos_row_m (ω Y E i Q) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i, A, Y) ∧ Q ⊆ A ∧ Fe_cof_d(ω, Q) ∧
    ∀ e ∈ E, Fe_orth_d(ω, Q, e)⟫

private set_predicate Fe_inter_row_d / fe_inter_row_m (Y R i T) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i, A, Y) ∧ ∀ x, x ∈ T ↔ x ∈ A ∧ x ∈ R⟫

/-- 引理 4.1 的有限集理想情形。先逐行取正交点集，再在共同截断内取伪交。 -/
theorem fe_pos_diag_extract_l (Z : M.Models ZFC) {ω P N Y E κ a J} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hY : M.IsSetFunctionFromTo I Y ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E)
    (hJ : ∀ X, M.mem X J ↔ M.MemberSubset X ω ∧ Finite_d I ω X)
    (pos : ∀ i A, M.PairMember I i A Y → ¬ Ideal.Id_fin_extend_d I ω ω J E A)
    (dec : ∀ i j A A', M.mem i j → M.PairMember I i A Y → M.PairMember I j A' Y → M.MemberSubset A' A) :
    ∃ Q, M.MemberSubset Q ω ∧ ¬ Finite_d I ω Q ∧
      (∀ i A, M.PairMember I i A Y → Fe_subset_d I ω Q A) ∧
      ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let φ : BinarySchema 3 := {code := closedₛ (fe_pos_row_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push Y).push E
  have sat i Q : φ.denote ρ i Q ↔ Fe_pos_row_d I ω Y E i Q := readₛ fe_pos_row_sat_l I z.1 ..
  obtain ⟨C, hC, hc⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := P) (by
    intro i hi
    obtain ⟨A, pA, hiA⟩ := hY.2.2 i hi
    have hA := (hP A).mp pA
    obtain ⟨Q, sub, cof, orth⟩ := fe_ideal_positive_orth_l I Z hω hP hN hb hκ ha hE ad hA hJ (pos i A hiA)
    exact ⟨Q, (hP Q).mpr (fun x hx => hA x (sub x hx)), (sat i Q).mpr ⟨A, hiA, sub, cof, orth⟩⟩)
  have row i Q (hiQ : M.PairMember I i Q C) := (sat i Q).mp (hc i Q hiQ)
  obtain ⟨_, R, _, hR, retain, orth⟩ := fe_diag_union_l I z hω hP hN hC hb hκ ha hE (by
    intro e he i Q hiQ
    obtain ⟨_, _, _, _, h⟩ := row i Q hiQ
    exact h e he)
  let ψ : BinarySchema 2 := {code := closedₛ (fe_inter_row_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => Y, fun _ => Y⟩ : Env M 1).push R
  have read i T : ψ.denote η i T ↔ Fe_inter_row_d I Y R i T := readₛ fe_inter_row_sat_l I ..
  obtain ⟨S, hS, hs⟩ := ZFC.uniformize_formula_l I Z ψ η (X := ω) (Y := P) (by
    intro i hi
    obtain ⟨A, pA, hiA⟩ := hY.2.2 i hi
    obtain ⟨T, hT⟩ := KP.intersection_exists_d K A R
    exact ⟨T, (hP T).mpr (fun x hx => (hP A).mp pA x ((hT x).mp hx).1), (read i T).mpr ⟨A, hiA, hT⟩⟩)
  have inter i T (hiT : M.PairMember I i T S) := (read i T).mp (hs i T hiT)
  have inf i T (hiT : M.PairMember I i T S) (hT : Finite_d I ω T) : False := by
    obtain ⟨A, hiA, ht⟩ := inter i T hiT
    obtain ⟨Q, hQ, hiQ⟩ := hC.2.2 i (hS.input_mem_of_pairMember hiT)
    obtain ⟨A', hiA', hsub, cof, _⟩ := row i Q hiQ
    have sub : M.MemberSubset Q A := hY.1.2 i A' A hiA' hiA ▸ hsub
    obtain ⟨F, hF, h⟩ := retain i Q hiQ
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K T F
    have hqu x (hx : M.mem x Q) := (hU x).mpr ((h x hx).imp_left (fun h => (ht x).mpr ⟨sub x hx, h⟩))
    have fin := ZF.finite_subset_l I z (ZF.finite_union_l I z hω hT hF hU) hqu
    obtain ⟨b, hb, bound⟩ := (fe_fin_iff_bound_l I z hω ((hP Q).mp hQ)).mp fin
    obtain ⟨x, hx, hn⟩ := cof b hb
    exact hn (bound x hx)
  have de i j A A' (hij : M.mem i j) (hiA : M.PairMember I i A S) (hjA' : M.PairMember I j A' S) :
      M.MemberSubset A' A := by
    obtain ⟨U, hu, hU⟩ := inter i A hiA
    obtain ⟨V, hv, hV⟩ := inter j A' hjA'
    exact fun x hx => (hU x).mpr (((hV x).mp hx).imp_left (dec i j U V hij hu hv x))
  obtain ⟨Q, hQ, hfin, q⟩ := fe_pseudointersection_l I z hω hP hS inf de
  obtain ⟨X, hX⟩ := KP.intersection_exists_d K Q R
  refine ⟨X, fun x hx => hQ x ((hX x).mp hx).1, ?_, fun i A hiA => ?_, fun e he => ?_⟩
  · intro fin
    obtain ⟨o, _, ho⟩ := hω.1.1
    obtain ⟨T, _, hoT⟩ := hS.2.2 o ho
    obtain ⟨_, _, ht⟩ := inter o T hoT
    obtain ⟨F, hF, h⟩ := q o T hoT
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K X F
    exact hfin (ZF.finite_subset_l I z (ZF.finite_union_l I z hω fin hF hU) (fun x hx =>
      (hU x).mpr ((h x hx).imp_left (fun ht' => (hX x).mpr ⟨hx, ((ht x).mp ht').2⟩))))
  · obtain ⟨T, _, hiT⟩ := hS.2.2 i (hY.input_mem_of_pairMember hiA)
    obtain ⟨A', hiA', ht⟩ := inter i T hiT
    obtain ⟨F, hF, h⟩ := q i T hiT
    exact ⟨F, hF, fun x hx => (h x ((hX x).mp hx).1).imp_left
      (fun ht' => hY.1.2 i A' A hiA' hiA ▸ ((ht x).mp ht').1)⟩
  · obtain ⟨F, hF, h⟩ := orth e he
    exact ⟨F, hF, fun x hx => h x ((hX x).mp hx).2⟩


end YesMetaZFC.SetTheory.Combinatorics

