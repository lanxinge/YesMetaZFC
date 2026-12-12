import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 内部自然数集的分裂数 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sp_split_d / sp_split_m (ω X A) in M using I :=
  ⟪¬ Fe_orth_d(ω, X, A) ∧ ¬ Fe_subset_d(ω, X, A)⟫

set_predicate Sp_family_d / sp_family_m (ω F) in M using I :=
  ⟪∀ X, X ⊆ ω → ¬ finite_sat_l(ω, X) → ∃ A ∈ F, Sp_split_d(ω, X, A)⟫

set_predicate Sp_size_d / sp_size_m (ω P κ) in M using I :=
  ⟪∃ F, F ⊆ P ∧ Sp_family_d(ω, F) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F, κ)⟫

set_predicate Sp_s_d / sp_s_m (ω P κ) in M using I :=
  ⟪Sp_size_d(ω, P, κ) ∧ ∀ a ∈ κ, ¬ Sp_size_d(ω, P, a)⟫

/-- 内部无限的自然数子集按自然顺序由 ω 枚举。 -/
theorem sp_increasing_enum_l (Z : M.Models ZF) {ω X} (hw : M.IsOmega ω) (xw : M.MemberSubset X ω)
    (xi : ¬ Finite_d I ω X) :
    ∃ f, M.IsSetBijectionFromTo I f ω X ∧
      ∀ i j x y, M.mem i j → M.PairMember I i x f → M.PairMember I j y f → M.mem x y := by
  let K := ZF.modelsKP Z
  let o := hw.isOrdinal K
  obtain ⟨r, a, read, hr, ht⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I o xw
  have ao := ht.isOrdinal Z I hr
  obtain ⟨g, collapse, range⟩ := ht
  have gg : M.IsSetBijectionFromTo I g X a :=
    ⟨⟨⟨collapse.1, collapse.2.1, fun x xx => ((collapse.2.1 x).mp xx).imp fun i xi =>
      ⟨(range i).mpr ⟨x, xi⟩, xi⟩⟩, collapse.isSetInjective Z I hr⟩,
      fun i ia => ((range i).mp ia).imp fun x xi => ⟨(collapse.2.1 x).mpr ⟨i, xi⟩, xi⟩⟩
  obtain ⟨f, ff, inv⟩ := ZF.exists_inverseBijectionWithPairs Z I gg
  have inc i j x y (ij : M.mem i j) (ix : M.PairMember I i x f) (jy : M.PairMember I j y f) : M.mem x y :=
    ((read x y).mp ((collapse.relation_iff_mem Z I hr ((inv i x).mp ix) ((inv j y).mp jy)).mpr ij)).2.2
  have eq : a = ω := by
    rcases KP.ordinal_trichotomy_l K ao o with eq | aw | wa
    · exact eq
    · exact (xi ⟨a, aw, g, gg.1⟩).elim
    · obtain ⟨x, xx, wx⟩ := ff.1.1.2.2 ω wa
      obtain ⟨f', hh⟩ := ZF.exists_restriction Z I f ω
      have hf := hh.isSetFunctionFromTo ff.1.1 (ao.transitive ω wa)
      have inj : M.IsSetInjectionFromTo I f' ω x := ⟨⟨hf.1, hf.2.1, fun n nw =>
        (hf.2.2 n nw).imp fun y ny => ⟨inc n ω y x nw ((hh.2 n y).mp ny.2).2 wx, ny.2⟩⟩,
        fun n m y ny my => ff.1.2 n m y ((hh.2 n y).mp ny).2 ((hh.2 m y).mp my).2⟩
      exact (ZF.omega_not_le_finite_l I Z hw x (xw x xx) ⟨f', inj⟩).elim
  exact ⟨f, eq ▸ ff, inc⟩

/-- 内部无限的自然数子集与 ω 等势。 -/
theorem sp_infinite_omega_l (Z : M.Models ZF) {ω X} (hw : M.IsOmega ω) (xw : M.MemberSubset X ω)
    (xi : ¬ Finite_d I ω X) : M.Equinumerous I ω X :=
  (sp_increasing_enum_l I Z hw xw xi).imp fun _ h => h.1

/-- 两个不同的行下标给出到 ω² 同一实际编码的两条不交行。 -/
private theorem sp_row_l (Z : M.Models ZF) {ω P a} (hP : M.IsCartesianProduct I P ω ω) (ha : M.mem a ω) :
    ∃ f, M.IsSetInjectionFromTo I f ω P ∧ ∀ i p, M.PairMember I i p f → I.Codes p a i := by
  let φ := BinarySchema.orderedPairWithLeft 𝒞
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have r i p : φ.denote ρ i p ↔ I.Codes p a i := Formula.denote_orderedPairWithLeft_iff I ρ i p
  obtain ⟨f, hf, h⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := P)
    (fun i _ => (I.total a i).imp (fun p hp => (r i p).mpr hp))
    (fun i _ p q hp hq => I.unique ((r i p).mp hp) ((r i q).mp hq))
    (fun i p hi hp => (hP p).mpr ⟨a, ha, i, hi, (r i p).mp hp⟩)
  have hp i p (hp : M.PairMember I i p f) : I.Codes p a i := (r i p).mp ((h i p).mp hp).2
  exact ⟨f, ⟨hf, fun i j p hi hj => (I.injective (hp i p hi) (hp j p hj)).2⟩, hp⟩

/-- 任意内部无限自然数集都能被一个内部自然数子集分裂。 -/
theorem sp_split_exists_l (Z : M.Models ZF) {ω X} (hω : M.IsOmega ω) (hX : M.MemberSubset X ω)
    (hi : ¬ Finite_d I ω X) : ∃ A, M.MemberSubset A ω ∧ Sp_split_d I ω X A := by
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I ω ω
  have le : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  obtain ⟨d, hd⟩ := ZF.countable_product_l I Z hω le le hP
  obtain ⟨f, hf⟩ := sp_infinite_omega_l I Z hω hX hi
  obtain ⟨g, hg, comp⟩ := ZF.exists_compositionFunction Z I hd.1 hf.1.1
  have ig : M.IsSetInjective I g := by
    intro p q x hp hq
    obtain ⟨_, i, hpi, hix⟩ := (comp p x).mp hp
    obtain ⟨_, j, hqj, hjx⟩ := (comp q x).mp hq
    exact hd.2 p q i hpi (hf.1.2 i j x hix hjx ▸ hqj)
  obtain ⟨a, ha, haω⟩ := hω.1.1
  obtain ⟨b, hb, hbω⟩ := hω.1.2 a haω
  have range c (hc : M.mem c ω) : ∃ T, M.MemberSubset T X ∧ ¬ Finite_d I ω T ∧
      ∀ x, M.mem x T ↔ ∃ p i, I.Codes p c i ∧ M.mem i ω ∧ M.PairMember I p x g := by
    obtain ⟨e, he, row⟩ := sp_row_l I Z hP hc
    obtain ⟨r, hr, map⟩ := ZF.exists_compositionFunction Z I he.1 hg
    obtain ⟨T, hT⟩ := ZF.exists_range_of_setFunction Z I hr.1 hr.2.1
    have rT x : M.mem x T ↔ ∃ p i, I.Codes p c i ∧ M.mem i ω ∧ M.PairMember I p x g := by
      refine (hT x).trans ⟨fun ⟨i, hi⟩ => ?_, fun ⟨p, i, hp, hi, hx⟩ => ?_⟩
      · obtain ⟨hiω, p, hp, hx⟩ := (map i x).mp hi
        exact ⟨p, i, row i p hp, hiω, hx⟩
      · obtain ⟨q, _, hq⟩ := he.1.2.2 i hi
        exact ⟨i, (map i x).mpr ⟨hi, p, I.unique (row i q hq) hp ▸ hq, hx⟩⟩
    have rt : M.IsSetFunctionFromTo I r ω T := ⟨hr.1, hr.2.1, fun i hi =>
      (hr.2.2 i hi).imp fun x hx => ⟨(hT x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
    have ri : M.IsSetInjective I r := by
      intro i j x hx hy
      obtain ⟨_, p, hp, hpx⟩ := (map i x).mp hx
      obtain ⟨_, q, hq, hqx⟩ := (map j x).mp hy
      exact he.2 i j p hp (ig p q x hpx hqx ▸ hq)
    exact ⟨T, fun x hx => ((hT x).mp hx).elim (fun _ h => hr.output_mem_of_pairMember h),
      fun ⟨n, hn, j, hj⟩ => ZF.omega_not_le_finite_l I Z hω n hn
        (ZF.exists_compositionInjection Z I ⟨rt, ri⟩ hj), rT⟩
  obtain ⟨A, hA, hnA, ar⟩ := range a haω
  obtain ⟨B, hB, hnB, br⟩ := range b hbω
  have dis x (hxb : M.mem x B) (hxa : M.mem x A) : False := by
    obtain ⟨p, _, hp, _, hpx⟩ := (ar x).mp hxa
    obtain ⟨q, _, hq, _, hqx⟩ := (br x).mp hxb
    have e := ig p q x hpx hqx
    subst q
    exact ha a ((I.injective hp hq).1.symm ▸ hb.predecessor_mem)
  refine ⟨A, fun x hx => hX x (hA x hx), ?_, ?_⟩
  · rintro ⟨U, hU, h⟩
    exact hnA (ZF.finite_subset_l I Z hU (fun x hx => h x (hA x hx) hx))
  · rintro ⟨U, hU, h⟩
    exact hnB (ZF.finite_subset_l I Z hU (fun x hx => (h x (hB x hx)).resolve_left (dis x hx)))

/-- 取能承载分裂族的最小内部序数，所得序数为基数。 -/
theorem sp_s_exists_l (Z : M.Models ZFC) {ω P} (hω : M.IsOmega ω) (hP : M.IsPowerSetOf P ω) :
    ∃ κ, M.IsCardinal I κ ∧ Sp_s_d I ω P κ ∧ M.CardinalLessOrEqual I κ P := by
  let z := ZFC.models_zf_l Z
  obtain ⟨α, f, o, hf, ho⟩ := ZFC.ordinal_enum_l Z I P
  have bound := ZF.ordinal_image_bound_l I z o (ZF.exists_inclusionInjection z I (fun _ h => h)) hf ho
  have split : Sp_family_d I ω P := fun X hx hi => by
    obtain ⟨A, ha, h⟩ := sp_split_exists_l I z hω hx hi
    exact ⟨A, (hP A).mpr ha, h⟩
  let φ : UnarySchema 2 := {code := closedₛ (sp_size_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push P
  have read a : φ.denote ρ a ↔ Sp_size_d I ω P a := readₛ sp_size_sat_l I Z.1 _ _ _ _
  obtain ⟨κ, hκ, h, hm⟩ := ZF.ordinal_min_l z φ ρ o ((read α).mpr ⟨P, fun _ h => h, split, bound⟩)
  have hmin a ha (h : Sp_size_d I ω P a) : False := hm a ha ((read a).mpr h)
  obtain ⟨F, hF, hs, hle⟩ := (read κ).mp h
  have hc : M.IsCardinal I κ := ⟨hκ, fun a ha e => by
    obtain ⟨j, hj⟩ := e.symm z I
    obtain ⟨i, hi⟩ := hle
    exact hmin a ha ⟨F, hF, hs, ZF.exists_compositionInjection z I hi hj.1⟩⟩
  refine ⟨κ, hc, ⟨⟨F, hF, hs, hle⟩, hmin⟩, ?_⟩
  obtain ⟨a, ha⟩ := ZFC.cardinal_rep_l I Z F
  have e := ha.2.symm z I
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) hκ ha.1.1 with rfl | h | h
  · obtain ⟨i, hi⟩ := ha.2
    obtain ⟨j, hj⟩ := ZF.exists_inclusionInjection z I hF
    exact ZF.exists_compositionInjection z I hi.1 hj
  · obtain ⟨i, hi⟩ := ha.2
    obtain ⟨j, hj⟩ := ZF.exists_inclusionInjection z I (ha.1.1.transitive κ h)
    obtain ⟨k, hk⟩ := ZF.exists_inclusionInjection z I hF
    obtain ⟨l, hl⟩ := ZF.exists_compositionInjection z I hj hi.1
    balance [ZF.exists_compositionInjection]
  · exact (hmin a h ⟨F, hF, hs, e.imp fun _ h => h.1⟩).elim

/-- 小于分裂数的族留下一个同时未被分裂的无限自然数集。 -/
theorem sp_small_unsplit_l {ω P κ F a} (hκ : Sp_s_d I ω P κ) (ha : M.mem a κ)
    (hF : M.MemberSubset F P) (hs : M.CardinalLessOrEqual I F a) :
    ∃ X, M.MemberSubset X ω ∧ ¬ Finite_d I ω X ∧ ∀ A, M.mem A F → ¬ Sp_split_d I ω X A := by
  classical
  by_cases h : ∃ X, M.MemberSubset X ω ∧ ¬ Finite_d I ω X ∧ ∀ A, M.mem A F → ¬ Sp_split_d I ω X A
  · exact h
  · exact (hκ.2 a ha ⟨F, hF, fun X hx hn => Classical.byContradiction (fun he =>
      h ⟨X, hx, hn, fun A ha hA => he ⟨A, ha, hA⟩⟩), hs⟩).elim

private set_predicate Sp_preimage_d / sp_preimage_m (f A B) in M using I :=
  ⟪∀ i, i ∈ B ↔ ∃ x ∈ A, Formula.satisfies_orderedPairMem_iff(i, x, f)⟫

private set_predicate Sp_preimages_d / sp_preimages_m (f F B) in M using I :=
  ⟪∃ A ∈ F, Sp_preimage_d(f, A, B)⟫

private theorem sp_image_l (Z : M.Models ZF) {ω X f Y} (hf : M.IsSetInjectionFromTo I f ω X)
    (hY : M.MemberSubset Y ω) : ∃ T, M.Equinumerous I Y T ∧
      ∀ x, M.mem x T ↔ ∃ i, M.mem i Y ∧ M.PairMember I i x f := by
  obtain ⟨g, hg⟩ := ZF.exists_restriction Z I f Y
  have gf := hg.isSetFunctionFromTo hf.1 hY
  obtain ⟨T, hT⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have tf : M.IsSetFunctionFromTo I g Y T := ⟨gf.1, gf.2.1, fun x hx =>
    (gf.2.2 x hx).imp fun y hy => ⟨(hT y).mpr ⟨x, hy.2⟩, hy.2⟩⟩
  exact ⟨T, ⟨g, ⟨tf, fun x y z hx hy => hf.2 x y z ((hg.2 x z).mp hx).2 ((hg.2 y z).mp hy).2⟩,
    fun y hy => ((hT y).mp hy).imp fun x hx => ⟨gf.input_mem_of_pairMember hx, hx⟩⟩,
    fun x => (hT x).trans (exists_congr fun i => hg.2 i x)⟩

/-- 小于分裂数的族在任意给定无限集内都留下共同未分裂集。 -/
theorem sp_small_unsplit_on_l (Z : M.Models ZF) {ω P κ F a X} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsOrdinal κ) (hs : Sp_s_d I ω P κ)
    (ha : M.mem a κ) (hsmall : M.CardinalLessOrEqual I F a)
    (hX : M.MemberSubset X ω) (hi : ¬ Finite_d I ω X) :
    ∃ Y, M.MemberSubset Y X ∧ ¬ Finite_d I ω Y ∧ ∀ A, M.mem A F → ¬ Sp_split_d I ω Y A := by
  let K := ZF.modelsKP Z
  obtain ⟨f, hf⟩ := sp_infinite_omega_l I Z hω hX hi
  let φ : UnarySchema 2 := {code := closedₛ (sp_preimages_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push F
  obtain ⟨G, hG⟩ := ZF.separation_exists_d Z φ ρ P
  have read B : M.mem B G ↔ M.mem B P ∧ Sp_preimages_d I f F B :=
    (hG B).trans (and_congr_right fun _ => by exact readₛ sp_preimages_sat_l I _ _ _ _)
  let ψ : BinarySchema 1 := {code := closedₛ (sp_preimage_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have sat A B : ψ.denote η A B ↔ Sp_preimage_d I f A B := readₛ sp_preimage_sat_l I _ _ _ _
  obtain ⟨g, hg, hgr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := F) (target := G) (by
    intro A _
    let θ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1)
      (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)))}
    let ρ := η.push A
    obtain ⟨B, hB⟩ := ZF.separation_exists_d Z θ ρ ω
    have r i : θ.denote ρ i ↔ ∃ x, M.mem x A ∧ M.PairMember I i x f := by
      simp only [θ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_orderedPairMem_iff I]
      rfl
    exact ⟨B, (sat A B).mpr (fun i => (hB i).trans ⟨fun h => (r i).mp h.2,
      fun ⟨x, hx, h⟩ => ⟨hf.1.1.input_mem_of_pairMember h, (r i).mpr ⟨x, hx, h⟩⟩⟩)⟩) (by
    intro A _ B D hB hD
    exact Z.1.eq_of_same_members B D (fun i => (((sat A B).mp hB) i).trans (((sat A D).mp hD) i).symm)) (by
    intro A B hA hB
    exact (read B).mpr ⟨(hP B).mpr (fun i hi => by
      obtain ⟨x, _, h⟩ := (((sat A B).mp hB) i).mp hi
      exact hf.1.1.input_mem_of_pairMember h), A, hA, (sat A B).mp hB⟩)
  have sur : M.IsSetSurjectiveOnto I g F G := fun B hB => by
    obtain ⟨_, A, hA, h⟩ := (read B).mp hB
    exact ⟨A, hA, (hgr A B).mpr ⟨hA, (sat A B).mpr h⟩⟩
  obtain ⟨U, hU, hu, hems⟩ := sp_small_unsplit_l I hs ha (fun B h => ((read B).mp h).1)
    (ZF.ordinal_image_bound_l I Z (hκ.mem ha) hsmall hg sur)
  obtain ⟨Y, e, hy⟩ := sp_image_l I Z hf.1 hU
  refine ⟨Y, fun y hy' => ((hy y).mp hy').elim (fun _ h => hf.1.1.output_mem_of_pairMember h.2),
    fun ⟨n, hn, d, hd⟩ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := e
    exact hu ⟨n, hn, ZF.exists_compositionInjection Z I hj.1 hd⟩
  · intro A hA hsplit
    obtain ⟨B, hB, hAB⟩ := hg.2.2 A hA
    have pre := (sat A B).mp ((hgr A B).mp hAB).2
    have eq i y (h : M.PairMember I i y f) : M.mem i B ↔ M.mem y A := by
      refine (pre i).trans ⟨fun ⟨x, hx, hx'⟩ => hf.1.1.1.2 i x y hx' h ▸ hx,
        fun hA => ⟨y, hA, h⟩⟩
    have image K' (hK : Finite_d I ω K') : ∃ T, Finite_d I ω T ∧ ∀ i y,
        M.mem i K' → M.PairMember I i y f → M.mem y T := by
      obtain ⟨D, hD⟩ := KP.intersection_exists_d K K' ω
      obtain ⟨T, h, tr⟩ := sp_image_l I Z hf.1 (fun x hx => ((hD x).mp hx).2)
      obtain ⟨n, hn, d, hd⟩ := ZF.finite_subset_l I Z hK (fun x hx => ((hD x).mp hx).1)
      obtain ⟨j, hj⟩ := h.symm Z I
      exact ⟨T, ⟨n, hn, ZF.exists_compositionInjection Z I hj.1 hd⟩, fun i y hi h =>
        (tr y).mpr ⟨i, (hD i).mpr ⟨hi, hf.1.1.input_mem_of_pairMember h⟩, h⟩⟩
    classical
    by_cases h : Fe_orth_d I ω U B
    · obtain ⟨D, hD, hd⟩ := h
      obtain ⟨T, hT, ht⟩ := image D hD
      exact hsplit.1 ⟨T, hT, fun y hY hA => by
        obtain ⟨i, hi, h⟩ := (hy y).mp hY
        exact ht i y (hd i hi ((eq i y h).mpr hA)) h⟩
    · have h' : Fe_subset_d I ω U B := Classical.byContradiction (fun h' => hems B hB ⟨h, h'⟩)
      obtain ⟨D, hD, hd⟩ := h'
      obtain ⟨T, hT, ht⟩ := image D hD
      exact hsplit.2 ⟨T, hT, fun y hY => by
        obtain ⟨i, hi, h⟩ := (hy y).mp hY
        exact (hd i hi).imp ((eq i y h).mp) (fun hi => ht i y hi h)⟩

end YesMetaZFC.SetTheory.Combinatorics
