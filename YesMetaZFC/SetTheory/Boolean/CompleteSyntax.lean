import YesMetaZFC.SetTheory.Boolean.CompleteHom
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 完备代数及完全同态的原语言公式

用于把同一个内部集合图的性质沿初等模型反射；任意上确界始终量化模型对象。
-/
namespace YesMetaZFC.SetTheory.BooleanZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate imp_native_d / imp_m[𝒞] (B R a b c) in M using I satisfies imp_native_sat_l :=
  ⟪c ∈ B ∧ (∀ d ∈ B, Formula.satisfies_orderedPairMem_iff(d, c, R) ↔
    (∀ m, Meet_d(B, R, d, a, m) → Formula.satisfies_orderedPairMem_iff(m, b, R)))⟫

theorem imp_sat_l {n} (ρ : Env M n) (B R a b c : Term n) :
    Formula.satisfies ρ (imp_m 𝒞 B R a b c) ↔ Imp_d I (B.eval ρ) (R.eval ρ) (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  simp only [imp_m,Imp_d,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_orderedPairMem_iff I,meet_sat_d I,Definitional.Term.eval_weaken]
  rfl

set_predicate bsup_native_d / bsup_m[𝒞] (B R A a) in M using I satisfies bsup_native_sat_l :=
  ⟪a ∈ B ∧ (∀ x ∈ A, Formula.satisfies_orderedPairMem_iff(x, a, R)) ∧
    (∀ b ∈ B, (∀ x ∈ A, Formula.satisfies_orderedPairMem_iff(x, b, R)) → Formula.satisfies_orderedPairMem_iff(a, b, R))⟫

theorem bsup_sat_l {n} (ρ : Env M n) (B R A a : Term n) :
    Formula.satisfies ρ (bsup_m 𝒞 B R A a) ↔ Bsup_d I (B.eval ρ) (R.eval ρ) (A.eval ρ) (a.eval ρ) := by
  simp only [bsup_m,Bsup_d,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_orderedPairMem_iff I,
    Definitional.Term.eval_weaken]
  rfl

set_predicate cba_native_d / cba_m[𝒞] (B R z) in M using I satisfies cba_native_sat_l :=
  ⟪(∀ a ∈ B, Formula.satisfies_orderedPairMem_iff(a, a, R)) ∧
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
    Formula.satisfies_orderedPairMem_iff(a, b, R) → Formula.satisfies_orderedPairMem_iff(b, c, R) → Formula.satisfies_orderedPairMem_iff(a, c, R)) ∧
    (∀ a ∈ B, ∀ b ∈ B,
    Formula.satisfies_orderedPairMem_iff(a, b, R) → Formula.satisfies_orderedPairMem_iff(b, a, R) → Formula.satisfies_extensionalEq_iff_eq(a, b)) ∧
    z ∈ B ∧ (∀ a ∈ B, Formula.satisfies_orderedPairMem_iff(z, a, R)) ∧
    (∀ a ∈ B, ∀ b ∈ B, ∃ c, Meet_d(B, R, a, b, c)) ∧
    (∀ a ∈ B, ∀ b ∈ B, ∃ c, imp_sat_l(B, R, a, b, c)) ∧
    (∀ a ∈ B, ∀ b, ∀ c, imp_sat_l(B, R, a, z, b) →
    imp_sat_l(B, R, b, z, c) → Formula.satisfies_extensionalEq_iff_eq(c, a)) ∧
    (∀ A, A ⊆ B → ∃ a, bsup_sat_l(B, R, A, a))⟫

theorem cba_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z : Term n) :
    Formula.satisfies ρ (cba_m 𝒞 B R z) ↔ Cba_d I (B.eval ρ) (R.eval ρ) (z.eval ρ) := by
  simp only [cba_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq hE,Formula.satisfies_subset_iff,
    Formula.satisfies_orderedPairMem_iff I,meet_sat_d I,imp_sat_l I,bsup_sat_l I,Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨refl,tr,anti,hz,bot,meet,imp,neg,sup⟩
    exact ⟨⟨⟨refl,(fun a b c ha hb hc => tr a ha b hb c hc),
      (fun a b ha hb => anti a ha b hb)⟩,hz,bot,(fun a b ha hb => meet a ha b hb),
      (fun a b ha hb => imp a ha b hb),(fun a b c ha => neg a ha b c)⟩,sup⟩
  · intro h
    exact_pack ⟨h.order.refl,(fun a ha b hb c hc => h.order.trans a b c ha hb hc),
      (fun a ha b hb => h.order.antisymm a b ha hb),h.bot_mem,h.bot_le,
      (fun a ha b hb => h.meet a b ha hb),(fun a ha b hb => h.imp a b ha hb),
      (fun a ha b c => h.double_neg a b c ha),h.sup⟩

set_predicate cbh_native_d / cbh_m[𝒞] (B R z C S w F) in M using I satisfies cbh_native_sat_l :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F, B, C) ∧ Formula.satisfies_orderedPairMem_iff(z, w, F) ∧
    (∀ a, ∀ b, ∀ c, ∀ x, ∀ y, ∀ v,
    Formula.satisfies_orderedPairMem_iff(a, x, F) → Formula.satisfies_orderedPairMem_iff(b, y, F) →
    Formula.satisfies_orderedPairMem_iff(c, v, F) → Meet_d(B, R, a, b, c) → Meet_d(C, S, x, y, v)) ∧
    (∀ a, ∀ b, ∀ x, ∀ y,
    Formula.satisfies_orderedPairMem_iff(a, x, F) → Formula.satisfies_orderedPairMem_iff(b, y, F) →
    imp_sat_l(B, R, a, z, b) → imp_sat_l(C, S, x, w, y)) ∧
    (∀ A, ∀ a, ∀ x, A ⊆ B → bsup_sat_l(B, R, A, a) →
    Formula.satisfies_orderedPairMem_iff(a, x, F) →
    (∀ b ∈ A, ∀ y, Formula.satisfies_orderedPairMem_iff(b, y, F) → Formula.satisfies_orderedPairMem_iff(y, x, S)) ∧
    (∀ d ∈ C, (∀ b ∈ A, ∀ y, Formula.satisfies_orderedPairMem_iff(b, y, F) → Formula.satisfies_orderedPairMem_iff(y, d, S)) →
    Formula.satisfies_orderedPairMem_iff(x, d, S)))⟫

theorem cbh_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z C S w F : Term n) :
    Formula.satisfies ρ (cbh_m 𝒞 B R z C S w F) ↔
      Cbh_d I (B.eval ρ) (R.eval ρ) (z.eval ρ) (C.eval ρ) (S.eval ρ) (w.eval ρ) (F.eval ρ) := by
  simp only [cbh_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,Formula.satisfies_isFunctionFromTo_iff I hE,
    Formula.satisfies_orderedPairMem_iff I,meet_sat_d I,imp_sat_l I,bsup_sat_l I,Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨fn,zero,meet,neg,sup⟩
    exact ⟨⟨fn,zero,meet,neg⟩,fun A a x sub h ax =>
      ⟨fun b y hb by' => (sup A a x sub h ax).1 b hb y by',
       fun d hd bound => (sup A a x sub h ax).2 d hd (fun b hb y by' => bound b y hb by')⟩⟩
  · intro h
    exact ⟨h.function,h.zero,h.meet,h.neg,fun A a x sub sup ax =>
      ⟨fun b hb y by' => (h.sup A a x sub sup ax).1 b y hb by',
       fun d hd bound => (h.sup A a x sub sup ax).2 d hd (fun b y hb by' => bound b hb y by')⟩⟩

end YesMetaZFC.SetTheory.BooleanZF
