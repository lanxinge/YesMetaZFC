import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.LogicalAxiomEncode
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxCanonical
import YesMetaZFC.Tactic.ObtainDep

/-! # 实际逻辑公理解码器的编码规范性 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.LogicalAxiomEncode
open Nonlogical.BasicSetTheory NatPacket
set_option autoImplicit false

theoremₛ encode_of_decode (free : SetContext) (input : Tree) (result : LogicalAxiomDecode.Result free)
    (h : LogicalAxiomDecode.decode free input = some result) : encode result.2 = input := by
  cases input with
  | node tag fields =>
    cases fields with
    | nil =>
      change LogicalAxiomDecode.decode0 free tag = some result at h
      unfold LogicalAxiomDecode.decode0 at h
      split at h
      · cases h; rfl
      · cases h
    | cons a tail1 =>
      cases tail1 with
      | nil =>
        change LogicalAxiomDecode.decode1 free a tag = some result at h
        unfold LogicalAxiomDecode.decode1 at h
        split at h
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1]
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1]
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1]
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1]
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1]
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1]
        · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
          cases hRest1; simp only [LogicalAxiomDecode.pack, encode]
          rw [SyntaxDecode.term_encode_of_decode _ _ _ _ h1]
        · cases h
      | cons b tail2 =>
        cases tail2 with
        | nil =>
          change LogicalAxiomDecode.decode2 free a b tag = some result at h
          unfold LogicalAxiomDecode.decode2 at h
          split at h
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.term_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.term_encode_of_decode _ _ _ _ h2]
          · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
            obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
            cases hRest2; simp only [LogicalAxiomDecode.pack, encode]
            rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2]
          · cases h
        | cons c tail3 =>
          cases tail3 with
          | nil =>
            change LogicalAxiomDecode.decode3 free a b c tag = some result at h
            unfold LogicalAxiomDecode.decode3 at h
            split at h
            · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
              obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
              obtain_dep ⟨a3, h3, hRest3⟩ := Option.bind_eq_some_iff.mp hRest2
              cases hRest3; simp only [LogicalAxiomDecode.pack, encode]
              rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2, SyntaxDecode.formula_encode_of_decode _ _ _ _ h3]
            · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
              obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
              obtain_dep ⟨a3, h3, hRest3⟩ := Option.bind_eq_some_iff.mp hRest2
              cases hRest3; simp only [LogicalAxiomDecode.pack, encode]
              rw [SyntaxDecode.formula_encode_of_decode _ _ _ _ h1, SyntaxDecode.formula_encode_of_decode _ _ _ _ h2, SyntaxDecode.formula_encode_of_decode _ _ _ _ h3]
            · obtain_dep ⟨a1, h1, hRest1⟩ := Option.bind_eq_some_iff.mp h
              obtain_dep ⟨a2, h2, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
              obtain_dep ⟨a3, h3, hRest3⟩ := Option.bind_eq_some_iff.mp hRest2
              cases hRest3; simp only [LogicalAxiomDecode.pack, encode]
              rw [SyntaxDecode.term_encode_of_decode _ _ _ _ h1, SyntaxDecode.term_encode_of_decode _ _ _ _ h2, SyntaxDecode.formula_encode_of_decode _ _ _ _ h3]
            · cases h
          | cons _ _ =>
            cases h

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.LogicalAxiomEncode
