import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 内部有限集合的可定义像与积

有限性始终由模型内的自然数界见证；像的编号取最小原像，不用选择公理。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}
  (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

theorem finite_image_l {ω X Y F} (hω : M.IsOmega ω) (hx : Finite_d I ω X)
    (hf : M.IsSetFunctionFromTo I F X Y) (onto : M.IsSetSurjectiveOnto I F X Y) :
    Finite_d I ω Y := by
  obtain_dep ⟨n, hn, hi⟩ := hx
  exact ⟨n, hn, ordinal_image_bound_l I hZF
    (hω.members_areOrdinals (ZF.modelsKP hZF) n hn) hi hf onto⟩

theorem finite_defined_image_l {ω X Y} (hω : M.IsOmega ω) (hx : Finite_d I ω X)
    {k} (φ : BinarySchema k) (ρ : Env M k)
    (total : ∀ x, M.mem x X → ∃ y, φ.denote ρ x y)
    (unique : ∀ x, M.mem x X → ∀ y z, φ.denote ρ x y → φ.denote ρ x z → y = z)
    (image : ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ φ.denote ρ x y) : Finite_d I ω Y := by
  obtain_dep ⟨f, hf, graph⟩ := exists_setFunctionFromTo_of_denote hZF I φ ρ total unique
    (fun x y hx hy => (image y).mpr ⟨x, hx, hy⟩)
  exact finite_image_l I hZF hω hx hf (fun y hy => by
    obtain_dep ⟨x, hx, hxy⟩ := (image y).mp hy
    exact ⟨x, hx, (graph x y).mpr ⟨hx, hxy⟩⟩)

/-- 两个内部有限指标集的积仍内部有限，包括非标准有限长度。 -/
theorem finite_product_l {ω X Y W} (hω : M.IsOmega ω)
    (hx : Finite_d I ω X) (hy : Finite_d I ω Y)
    (hw : M.IsCartesianProduct I W X Y) : Finite_d I ω W := by
  let ρ : Env M 2 := (⟨fun _ => Y, fun _ => Y⟩ : Env M 1).push ω
  let φ : UnarySchema 2 := {
    code := closedₛ .forallE (.imp (Formula.isCartesianProduct 𝒞 .newest (.bound 1) (.bound 3))
      (finite_m 𝒞 (.bound 2) .newest)) }
  have sat A : φ.denote ρ A ↔ ∀ P, M.IsCartesianProduct I P A Y → Finite_d I ω P := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isCartesianProduct_iff I, finite_sat_l I hZF.1]; rfl
  apply (sat X).mp (finite_ind_l I hZF hω φ ρ ?_ ?_ X hx) W hw
  · intro A empty
    exact (sat A).mpr (fun P hp => finite_empty_l I hZF hω (fun p hm => by
      obtain_dep ⟨a, ha, _⟩ := (hp p).mp hm
      exact empty a ha))
  · intro A a B _ ih insert
    apply (sat B).mpr
    intro P hp
    obtain ⟨D, hd⟩ := exists_cartesianProduct hZF I A Y
    obtain ⟨E, he⟩ := exists_cartesianRow hZF I a Y
    let η : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    have row := finite_defined_image_l I hZF hω hy (BinarySchema.orderedPairWithLeft 𝒞) η
      (fun y _ => (I.total a y).imp (fun _ h => (Formula.denote_orderedPairWithLeft_iff I η _ _).mpr h))
      (fun y _ p q h g => I.unique ((Formula.denote_orderedPairWithLeft_iff I η y p).mp h)
        ((Formula.denote_orderedPairWithLeft_iff I η y q).mp g))
      (fun p => (he p).trans (exists_congr fun y => and_congr_right fun _ =>
        (Formula.denote_orderedPairWithLeft_iff I η y p).symm))
    apply finite_union_l I hZF hω ((sat A).mp ih D hd) row
    intro p
    constructor
    · rintro hm
      obtain_dep ⟨x, hx, y, hy, code⟩ := (hp p).mp hm
      rcases (insert x).mp hx with hx | rfl
      · exact Or.inl ((hd p).mpr ⟨x, hx, y, hy, code⟩)
      · exact Or.inr ((he p).mpr ⟨y, hy, code⟩)
    · rintro (hm | hm)
      · obtain_dep ⟨x, hx, y, hy, code⟩ := (hd p).mp hm
        exact (hp p).mpr ⟨x, (insert x).mpr (Or.inl hx), y, hy, code⟩
      · obtain_dep ⟨y, hy, code⟩ := (he p).mp hm
        exact (hp p).mpr ⟨a, (insert a).mpr (Or.inr rfl), y, hy, code⟩

/-- 两个自然数大小界给出统一的并界，界的选择独立于被并集合。 -/
theorem finite_union_size_l {ω n m} (hω : M.IsOmega ω) (hn : M.mem n ω) (hm : M.mem m ω) :
    ∃ k, M.mem k ω ∧ ∀ X Y U, M.IsUnionOfTwo U X Y → M.CardinalLessOrEqual I X n →
      M.CardinalLessOrEqual I Y m → M.CardinalLessOrEqual I U k := by
  let K := ZF.modelsKP hZF
  obtain ⟨a, ha, haω⟩ := hω.1.1
  obtain ⟨b, hb, hbω⟩ := hω.1.2 a haω
  have hab : a ≠ b := fun h => ha a (h.symm ▸ hb.predecessor_mem)
  obtain ⟨D, hD⟩ := KP.exists_pair K a b
  have hd : Finite_d I ω D := by
    obtain ⟨s, hs⟩ := KP.exists_singleton K a
    have hf : Finite_d I ω s := ⟨b, hbω, exists_inclusionInjection hZF I
      (fun x hx => ((hs x).mp hx).symm ▸ hb.predecessor_mem)⟩
    exact finite_insert_l I hZF hω hf (fun x => (hD x).trans (or_congr (hs x).symm Iff.rfl))
  obtain ⟨N, hN⟩ := KP.exists_unionOfTwo K n m
  obtain ⟨P, hP⟩ := exists_cartesianProduct hZF I D N
  obtain ⟨k, hk, g, hg⟩ := finite_product_l I hZF hω hd
    (finite_union_l I hZF hω
      ⟨n, hn, exists_inclusionInjection hZF I (fun _ h => h)⟩
      ⟨m, hm, exists_inclusionInjection hZF I (fun _ h => h)⟩ hN) hP
  refine ⟨k, hk, fun X Y U hU ⟨f, hf⟩ ⟨e, he⟩ => ?_⟩
  let φ : BinarySchema 5 := {code := closedₛ .existsE (.disj
    (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 6))
      (𝒞.code (.bound 1) (.bound 4) .newest))
    (.conj (.neg (.mem (.bound 2) (.bound 7)))
      (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 5))
        (𝒞.code (.bound 1) (.bound 3) .newest))))}
  let ρ := ((((⟨fun _ => X, fun _ => X⟩ : Env M 1).push f).push e).push a).push b
  have read x p : φ.denote ρ x p ↔ ∃ i, (M.PairMember I x i f ∧ I.Codes p a i) ∨
      (¬ M.mem x X ∧ M.PairMember I x i e ∧ I.Codes p b i) := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  have same {t} (ht : t = a ∨ t = b) {i} (hi : M.mem i n ∨ M.mem i m) :
      ∀ p, I.Codes p t i → M.mem p P := fun p hp =>
    (hP p).mpr ⟨t, (hD t).mpr ht, i, (hN i).mpr hi, hp⟩
  obtain ⟨F, hF, h⟩ := exists_setFunctionFromTo_of_denote hZF I φ ρ (source := U) (target := P) (by
    intro x hx
    classical
    by_cases h : M.mem x X
    · obtain ⟨i, _, hxi⟩ := hf.1.2.2 x h
      obtain ⟨p, hp⟩ := I.total a i
      exact ⟨p, (read x p).mpr ⟨i, Or.inl ⟨hxi, hp⟩⟩⟩
    · obtain ⟨i, _, hxi⟩ := he.1.2.2 x (((hU x).mp hx).resolve_left h)
      obtain ⟨p, hp⟩ := I.total b i
      exact ⟨p, (read x p).mpr ⟨i, Or.inr ⟨h, hxi, hp⟩⟩⟩) (by
    intro x _ p q hp hq
    obtain ⟨i, hp⟩ := (read x p).mp hp
    obtain ⟨j, hq⟩ := (read x q).mp hq
    rcases hp with ⟨hi, hp⟩ | ⟨hx, hi, hp⟩ <;> rcases hq with ⟨hj, hq⟩ | ⟨hy, hj, hq⟩
    · exact I.unique hp (hf.1.1.2 x i j hi hj ▸ hq)
    · exact (hy (hf.1.input_mem_of_pairMember hi)).elim
    · exact (hx (hf.1.input_mem_of_pairMember hj)).elim
    · exact I.unique hp (he.1.1.2 x i j hi hj ▸ hq)) (by
    intro x p _ hp
    obtain ⟨i, h⟩ := (read x p).mp hp
    rcases h with ⟨hi, hp⟩ | ⟨_, hi, hp⟩
    · exact same (Or.inl rfl) (Or.inl (hf.1.output_mem_of_pairMember hi)) p hp
    · exact same (Or.inr rfl) (Or.inr (he.1.output_mem_of_pairMember hi)) p hp)
  refine exists_compositionInjection hZF I ⟨hF, ?_⟩ hg
  intro x y p hx hy
  obtain ⟨i, hx⟩ := (read x p).mp ((h x p).mp hx).2
  obtain ⟨j, hy⟩ := (read y p).mp ((h y p).mp hy).2
  rcases hx with ⟨hi, hx⟩ | ⟨_, hi, hx⟩ <;> rcases hy with ⟨hj, hy⟩ | ⟨_, hj, hy⟩
  · exact hf.2 x y i hi ((I.injective hx hy).2.symm ▸ hj)
  · exact (hab (I.injective hx hy).1).elim
  · exact (hab (I.injective hy hx).1).elim
  · exact he.2 x y i hi ((I.injective hx hy).2.symm ▸ hj)

end YesMetaZFC.SetTheory.ZF
