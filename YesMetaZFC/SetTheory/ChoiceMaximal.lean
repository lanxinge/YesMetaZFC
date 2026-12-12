import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 集合包含序中的内部极大扩张 -/

namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ch_chain_d / ch_chain_m (Q R) in M :=
  ⟪R ⊆ Q ∧ ∀ A ∈ R, ∀ B ∈ R, A ⊆ B ∨ B ⊆ A⟫

private set_predicate Ch_union_d / ch_union_m (F A) in M using I :=
  ⟪∀ x, x ∈ A ↔ ∃ i s, Formula.satisfies_orderedPairMem_iff(i, s, F) ∧ x ∈ s⟫

private set_predicate Ch_add_d / ch_add_m (Q e i A B) in M using I :=
  ⟪B ∈ Q ∧ ∃ a, Formula.satisfies_orderedPairMem_iff(i, a, e) ∧
    ∀ x, x ∈ B ↔ x ∈ A ∨ Formula.satisfies_extensionalEq_iff_eq(x, a)⟫

private set_predicate Ch_step_d / ch_step_m (Q e F B) in M using I :=
  ⟪∃ i A, Formula.satisfies_isDomain_iff(i, F) ∧ Ch_union_d(F, A) ∧
    (Ch_add_d(Q, e, i, A, B) ∨
      ((∀ T, ¬ Ch_add_d(Q, e, i, A, T)) ∧ Formula.satisfies_extensionalEq_iff_eq(B, A)))⟫

private set_predicate Ch_good_d / ch_good_m (Q F i) in M using I :=
  ⟪∀ B, Formula.satisfies_orderedPairMem_iff(i, B, F) → B ∈ Q⟫

private set_predicate Ch_good_at_d / ch_good_at_m (Q F κ i) in M using I :=
  ⟪i ∈ κ → Ch_good_d(Q, F, i)⟫

include I

/-- 沿内部序数枚举逐个尝试插入，得到对子集向下封闭的容许族中的极大元。 -/
theorem ch_max_subset_l (Z : M.Models ZFC) {X Q}
    (down : ∀ A B, M.mem B Q → M.MemberSubset A B → M.mem A Q)
    (chain : ∀ R B, Ch_chain_d Q R → M.IsUnionOf B R → M.mem B Q)
    (bounds : ∀ B, M.mem B Q → M.MemberSubset B X) :
    ∃ B, M.mem B Q ∧ ∀ T, M.mem T Q → M.MemberSubset B T → M.MemberSubset T B := by
  let h := models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨κ, e, ko, en, onto⟩ := ordinal_enum_l Z I X
  let φ : BinarySchema 2 := {code := closedₛ (ch_step_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push e
  have read F B : φ.denote ρ F B ↔ Ch_step_d I Q e F B := readₛ ch_step_sat_l I h.1 ..
  have union F i (hf : M.IsSetFunction I F) (hi : M.IsDomainOf I i F) : ∃ A, Ch_union_d I F A := by
    obtain ⟨R, hR⟩ := ZF.exists_range_of_setFunction h I hf hi
    obtain ⟨A, hA⟩ := KP.exists_union K R
    exact ⟨A, fun x => (hA x).trans ⟨fun ⟨s, hs, hx⟩ => by
      obtain ⟨j, hj⟩ := (hR s).mp hs
      exact ⟨j, s, hj, hx⟩,
      fun ⟨j, s, hj, hx⟩ => ⟨s, (hR s).mpr ⟨j, hj⟩, hx⟩⟩⟩
  have unique {F A B} (ha : Ch_union_d I F A) (hb : Ch_union_d I F B) : A = B :=
    h.1.eq_of_same_members A B (fun x => (ha x).trans (hb x).symm)
  have op : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    rintro F ⟨i, _, hf, hi⟩
    obtain ⟨A, hA⟩ := union F i hf hi
    have det B B' (hb : Ch_add_d I Q e i A B) (hb' : Ch_add_d I Q e i A B') : B = B' := by
      obtain ⟨_, a, ea, ha⟩ := hb
      obtain ⟨_, a', ea', ha'⟩ := hb'
      have eq := en.1.2 i a a' ea ea'
      subst a'
      exact h.1.eq_of_same_members B B' (fun x => (ha x).trans (ha' x).symm)
    classical
    have same B (hb : φ.denote ρ F B) : Ch_add_d I Q e i A B ∨
        (∀ T, ¬ Ch_add_d I Q e i A T) ∧ B = A := by
      obtain ⟨j, A', hj, ha', hb⟩ := (read F B).mp hb
      have eq := hj.eq h.1 hi
      subst j
      exact (unique ha' hA) ▸ hb
    by_cases he : ∃ B, Ch_add_d I Q e i A B
    · obtain ⟨B, hb⟩ := he
      exact ⟨B, (read F B).mpr ⟨i, A, hi, hA, Or.inl hb⟩, fun T ht =>
        (same T ht).elim (fun ht => det T B ht hb) (fun hn => (hn.1 B hb).elim)⟩
    · have hn T (ht : Ch_add_d I Q e i A T) : False := he ⟨T, ht⟩
      exact ⟨A, (read F A).mpr ⟨i, A, hi, hA, Or.inr ⟨hn, rfl⟩⟩, fun T ht =>
        (same T ht).elim (fun ht => (hn T ht).elim) And.right⟩
  obtain ⟨F, hf⟩ := ZF.recursiveSequence_exists h I ρ φ op ko
  have history {i B} (hi : M.mem i κ) (hb : M.PairMember I i B F) :
      ∃ A, (∀ x, M.mem x A ↔ ∃ j s, M.mem j i ∧ M.PairMember I j s F ∧ M.mem x s) ∧
        (Ch_add_d I Q e i A B ∨ (∀ T, ¬ Ch_add_d I Q e i A T) ∧ B = A) := by
    obtain ⟨r, hr, hrb⟩ := hf.2 i hi B hb
    obtain ⟨j, A, hj, ha, step⟩ := (read r B).mp hrb
    have eq := hj.eq h.1 (hr.isDomainOf hf.1.2.2 (ko.transitive i hi))
    subst j
    exact ⟨A, fun x => (ha x).trans ⟨fun ⟨j, s, hs, hx⟩ => by
      obtain ⟨hj, hs⟩ := (hr.2 j s).mp hs
      exact ⟨j, s, hj, hs, hx⟩,
      fun ⟨j, s, hj, hs, hx⟩ => ⟨j, s, (hr.2 j s).mpr ⟨hj, hs⟩, hx⟩⟩, step⟩
  have inc {i j A B} (hj : M.mem j κ) (ij : M.mem i j)
      (ha : M.PairMember I i A F) (hb : M.PairMember I j B F) : M.MemberSubset A B := by
    obtain ⟨T, ht, step⟩ := history hj hb
    intro x hx
    have hxt := (ht x).mpr ⟨i, A, ij, ha, hx⟩
    rcases step with ⟨_, _, _, add⟩ | ⟨_, rfl⟩
    · exact (add x).mpr (Or.inl hxt)
    · exact hxt
  have prior {i A} (hi : M.MemberSubset i κ)
      (readA : ∀ x, M.mem x A ↔ ∃ j s, M.mem j i ∧ M.PairMember I j s F ∧ M.mem x s)
      (good : ∀ j, M.mem j i → Ch_good_d I Q F j) : M.mem A Q := by
    obtain ⟨r, hr⟩ := ZF.exists_restriction h I F i
    obtain ⟨R, hR⟩ := ZF.exists_range_of_setFunction h I (hr.isSetFunction hf.1.2.1)
      (hr.isDomainOf hf.1.2.2 hi)
    have rows s : M.mem s R ↔ ∃ j, M.mem j i ∧ M.PairMember I j s F :=
      (hR s).trans (exists_congr fun j => hr.2 j s)
    refine chain R A ⟨fun s hs => by
      obtain ⟨j, hj, hjs⟩ := (rows s).mp hs
      exact good j hj s hjs, ?_⟩ (fun x => (readA x).trans ⟨
      fun ⟨j, s, hj, hs, hx⟩ => ⟨s, (rows s).mpr ⟨j, hj, hs⟩, hx⟩,
      fun ⟨s, hs, hx⟩ => by
        obtain ⟨j, hj, hs⟩ := (rows s).mp hs
        exact ⟨j, s, hj, hs, hx⟩⟩)
    intro A ha B hb
    obtain ⟨j, hj, hja⟩ := (rows A).mp ha
    obtain ⟨k, hk, hkb⟩ := (rows B).mp hb
    rcases ko.compare_eq_l h.1 (hi j hj) (hi k hk) with e | e | e
    · subst k
      have eq := hf.1.2.1.2 j A B hja hkb
      exact Or.inl (eq ▸ fun _ hx => hx)
    · exact Or.inl (inc (hi k hk) e hja hkb)
    · exact Or.inr (inc (hi j hj) e hkb hja)
  have good i (hi : M.mem i κ) : Ch_good_d I Q F i := by
    let ψ : UnarySchema 3 := {code := closedₛ (ch_good_at_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let σ := ((⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push F).push κ
    let pr j := M.mem j κ → Ch_good_d I Q F j
    have sat j : ψ.denote σ j ↔ pr j := readₛ ch_good_at_sat_l I ..
    have all : pr i := by
      apply (ko.mem hi).induction pr
      · obtain ⟨D, hD⟩ := ZF.separation_exists_d h ψ.neg σ i
        exact ⟨D, fun j => (hD j).trans (and_congr_right fun _ => (UnarySchema.denote_neg ..).trans (not_congr (sat j)))⟩
      · intro j _ ih hj B hb
        obtain ⟨A, ha, step⟩ := history hj hb
        rcases step with hB | ⟨_, rfl⟩
        · exact hB.1
        · exact prior (ko.transitive j hj) ha (fun k hk => ih k hk (ko.transitive j hj k hk))
    exact all hi
  obtain ⟨B, hb⟩ := union F κ hf.1.2.1 hf.1.2.2
  have hb' x : M.mem x B ↔ ∃ j s, M.mem j κ ∧ M.PairMember I j s F ∧ M.mem x s :=
    (hb x).trans ⟨fun ⟨j, s, hj, hx⟩ => ⟨j, s, (hf.1.2.2 j).mpr ⟨s, hj⟩, hj, hx⟩,
      fun ⟨j, s, _, hj, hx⟩ => ⟨j, s, hj, hx⟩⟩
  refine ⟨B, prior (fun _ hx => hx) hb' good, fun T ht sub x hx => ?_⟩
  obtain ⟨i, hi, eix⟩ := onto x (bounds T ht x hx)
  obtain ⟨R, hir⟩ := (hf.1.2.2 i).mp hi
  obtain ⟨A, ha, step⟩ := history hi hir
  rcases step with ⟨_, a, eia, hadd⟩ | ⟨hn, _⟩
  · have eq := en.1.2 i x a eix eia
    exact (hb' x).mpr ⟨i, R, hi, hir, (hadd x).mpr (Or.inr eq)⟩
  · obtain ⟨S, hs⟩ := KP.exists_insert K A x
    have hST y hy : M.mem y T := ((hs y).mp hy).elim (fun ha' => by
      obtain ⟨j, s, hj, hs, hy⟩ := (ha y).mp ha'
      exact sub y ((hb' y).mpr ⟨j, s, ko.transitive i hi j hj, hs, hy⟩)) (fun e => e.symm ▸ hx)
    exact (hn S ⟨down S T ht hST, x, eix, hs⟩).elim

end YesMetaZFC.SetTheory.ZFC
