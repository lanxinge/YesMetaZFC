import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.Notation

/-! # 幂集值域上的实际连续序数递归

后继运算是一张已经给出的 P(H)→P(H) 函数图。零步取 B，极限步取此前
值域的并；这个并仍是 H 的子集。全表由 ZF 序数递归生成，不输入好壳谓词。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Mc_follow_d / mc_follow_m (P B F x y) in M using I :=
  ⟪x ∈ P ∧ Formula.satisfies_orderedPairMem_iff(x, y, F) ∨ ¬ x ∈ P ∧
    Formula.satisfies_extensionalEq_iff_eq(y, B)⟫

set_predicate Mc_drive_d / mc_drive_m (P B F g y) in M using I :=
  ⟪Formula.satisfies_isZeroLengthSequence_iff(g) ∧
    Formula.satisfies_extensionalEq_iff_eq(y, B) ∨ (∃ x5, Formula.satisfies_isSuccessorLengthSequenceWithLast_iff(g, x5) ∧
    Mc_follow_d(P, B, F, x5, y)) ∨ Formula.satisfies_isLimitLengthSequenceWithUnion_iff(g, y)⟫

/-- 实际 κ 长连续表；无好壳、初等性或极限闭包附加字段。 -/
theorem mc_continuous_l (hZF : M.Models ZF) {κ H P B F : M.Domain}
    (hκ : M.IsOrdinal κ) (power : M.IsPowerSetOf P H) (hB : M.mem B P)
    (hF : M.IsSetFunctionFromTo I F P P) : ∃ C, M.IsSetFunctionFromTo I C κ P ∧
      (∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → M.PairMember I o B C) ∧
      (∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C → M.PairMember I X Y F) ∧
      ∀ j X, M.IsLimitOrdinal j → M.PairMember I j X C →
        ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ M.PairMember I i Y C ∧ M.mem x Y := by
  let φ : BinarySchema 3 := {
    code := closedₛ mc_drive_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 3 := ⟨Fin.cases F (Fin.cases B (fun _ => P)), fun _ => B⟩
  have sat g y : φ.denote ρ g y ↔ Mc_drive_d I P B F g y := readₛ mc_drive_sat_l I hZF.1 ..
  have follow x : ∃ y, Mc_follow_d I P B F x y ∧ ∀ z, Mc_follow_d I P B F x z → z = y := by
    by_cases hx : M.mem x P
    · obtain ⟨y, _, edge⟩ := hF.2.2 x hx
      exact ⟨y, .inl ⟨hx, edge⟩, fun z h => h.elim (fun h => hF.1.2 x z y h.2 edge) (fun h => (h.1 hx).elim)⟩
    · exact ⟨B, .inr ⟨hx, rfl⟩, fun z h => h.elim (fun h => (hx h.1).elim) And.right⟩
  have global := ZF.zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences hZF I
    (fun y => y = B) (Mc_follow_d I P B F) ⟨B, rfl, fun _ h => h⟩ follow
  have functional : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) κ P := by
    rintro g ⟨_, a, _, ordinal, fn⟩
    obtain ⟨y, hy, unique⟩ := global g ⟨a, ordinal, fn.1, fn.2.1⟩
    exact ⟨y, (sat g y).mpr hy, fun z hz => unique z ((sat g z).mp hz)⟩
  have into : M.MapsSequencesInBelowInto I (φ.denote ρ) κ P := by
    rintro g y ⟨_, a, _, _, fn⟩ hy
    rcases (sat g y).mp hy with ⟨_, rfl⟩ | ⟨x, last, next⟩ | ⟨_, _, _, T, range, union⟩
    · exact hB
    · obtain ⟨i, _, _, _, _, edge⟩ := last
      have hx := fn.output_mem_of_pairMember edge
      exact next.elim (fun h => hF.output_mem_of_pairMember h.2) (fun h => (h.1 hx).elim)
    · apply (power y).mpr
      intro x hx
      obtain ⟨A, hAT, hxA⟩ := (union x).mp hx
      obtain ⟨i, edge⟩ := (range A).mp hAT
      exact (power A).mp (fn.output_mem_of_pairMember edge) x hxA
  obtain ⟨C, run⟩ := ZF.recursiveSequenceIn_exists hZF I ρ φ hκ hκ (.inl rfl) functional into
  have fn := run.1.2
  have read j X (edge : M.PairMember I j X C) : ∃ g, M.IsRestrictionOf I g C j ∧
      M.IsSequenceOfLength I g j ∧ Mc_drive_d I P B F g X := by
    have hj := fn.input_mem_of_pairMember edge
    obtain ⟨g, cut, step⟩ := run.2 j hj X edge
    have fg := cut.isSetFunctionFromTo fn (hκ.transitive j hj)
    exact ⟨g, cut, ⟨hκ.mem hj, fg.1, fg.2.1⟩, (sat g X).mp step⟩
  refine ⟨C, fn, ?_, ?_, ?_⟩
  · intro o empty ho
    obtain ⟨X, _, edge⟩ := fn.2.2 o ho
    obtain ⟨g, _, shape, step⟩ := read o X edge
    have zero : M.IsZeroLengthSequence I g := ⟨o, shape, empty⟩
    rcases step with ⟨_, eq⟩ | ⟨Y, succ, _⟩ | lim
    · exact eq ▸ edge
    · exact (zero.not_successorLength hZF.1 succ).elim
    · exact (zero.not_limitLength hZF.1 lim).elim
  · intro i j X Y successor hiX hjY
    obtain ⟨g, cut, shape, step⟩ := read j Y hjY
    have last : M.IsSuccessorLengthSequenceWithLast I g X :=
      ⟨i, hκ.mem (fn.input_mem_of_pairMember hiX), j, successor, shape,
        (cut.2 i X).mpr ⟨successor.predecessor_mem, hiX⟩⟩
    rcases step with ⟨zero, _⟩ | ⟨Z, last', next⟩ | lim
    · exact (zero.not_successorLength hZF.1 last).elim
    · have eq := last'.last_eq hZF.1 last
      subst Z
      exact next.elim And.right (fun h => (h.1 (fn.output_mem_of_pairMember hiX)).elim)
    · exact (last.not_limitLength hZF.1 lim).elim
  · intro j X limit edge
    obtain ⟨g, cut, shape, step⟩ := read j X edge
    obtain ⟨U, hu⟩ := ZF.exists_limitLengthSequenceWithUnion hZF I shape limit
    rcases step with ⟨zero, _⟩ | ⟨Y, succ, _⟩ | ⟨_, _, _, T, range, union⟩
    · exact (zero.not_limitLength hZF.1 hu).elim
    · exact (succ.not_limitLength hZF.1 hu).elim
    · intro x
      refine (union x).trans ⟨?_, ?_⟩
      · rintro ⟨Y, hYT, hx⟩
        obtain ⟨i, edge⟩ := (range Y).mp hYT
        exact ⟨i, Y, ((cut.2 i Y).mp edge).1, ((cut.2 i Y).mp edge).2, hx⟩
      · rintro ⟨i, Y, hi, edge, hx⟩
        exact ⟨Y, (range Y).mpr ⟨i, (cut.2 i Y).mpr ⟨hi, edge⟩⟩, hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
