import YesMetaZFC.Logic.Arithmetic.Effective.Syntax

/-! # 内在 Hilbert 公理的有限证书 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing
open PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l)
set_option autoImplicit false
local notation "s" => sort_m.num
variable {F : Type} {d : F → List sort_m} (C : Symbols F)

abbrev Logical (d : F → List sort_m) (Δ : List sort_m) :=
  Σ p : OpenFormula (sig_m d) Δ, HilbertBaseAxiom (sig_m d) p

def logical_code {Δ : List sort_m} {p : OpenFormula (sig_m d) Δ} : HilbertBaseAxiom (sig_m d) p → Nat
  | .implication_distribution p q r => node_l 0 (pair_l (fm_code C p) (pair_l (fm_code C q) (fm_code C r)))
  | .self_implication p => node_l 1 (fm_code C p)
  | .weakening p q => node_l 2 (pair_l (fm_code C p) (fm_code C q))
  | .contradiction p q => node_l 3 (pair_l (fm_code C p) (fm_code C q))
  | .classical p => node_l 4 (fm_code C p)
  | .explosion p q => node_l 5 (pair_l (fm_code C p) (fm_code C q))
  | .case_analysis p q => node_l 6 (pair_l (fm_code C p) (fm_code C q))
  | .truth_intro => node_l 7 0
  | .falsum_elimination p => node_l 8 (fm_code C p)
  | .negation_intro p => node_l 9 (fm_code C p)
  | .negation_elimination p => node_l 10 (fm_code C p)
  | .conjunction_intro p q => node_l 11 (pair_l (fm_code C p) (fm_code C q))
  | .conjunction_elim_left p q => node_l 12 (pair_l (fm_code C p) (fm_code C q))
  | .conjunction_elim_right p q => node_l 13 (pair_l (fm_code C p) (fm_code C q))
  | .disjunction_intro_left p q => node_l 14 (pair_l (fm_code C p) (fm_code C q))
  | .disjunction_intro_right p q => node_l 15 (pair_l (fm_code C p) (fm_code C q))
  | .disjunction_elimination p q r => node_l 16 (pair_l (fm_code C p) (pair_l (fm_code C q) (fm_code C r)))
  | .biconditional_intro p q => node_l 17 (pair_l (fm_code C p) (fm_code C q))
  | .biconditional_elim_left p q => node_l 18 (pair_l (fm_code C p) (fm_code C q))
  | .biconditional_elim_right p q => node_l 19 (pair_l (fm_code C p) (fm_code C q))
  | .forall_specialization _ p t => node_l 20 (pair_l (fm_code C p) (tm_code C t))
  | .forall_distribution _ p q => node_l 21 (pair_l (fm_code C p) (fm_code C q))
  | .vacuous_forall _ p => node_l 22 (fm_code C p)
  | .exists_introduction _ p t => node_l 23 (pair_l (fm_code C p) (tm_code C t))
  | .exists_elimination _ p q => node_l 24 (pair_l (fm_code C p) (fm_code C q))
  | .equality_substitution _ t u p => node_l 25 (pair_l (tm_code C t) (pair_l (tm_code C u) (fm_code C p)))
  | .equality_reflexivity t => node_l 26 (tm_code C t)

def logical_at (Δ : List sort_m) (n : Nat) : Option (Logical d Δ) :=
  let v := data_l n
  let f := fm_at C [] Δ
  let t := tm_at C [] Δ
  let b := fm_at C [s] Δ
  let u := fm_at C [] (s::Δ)
  let one k := (f v).map k
  let two k := do
    let p ← f (fst_l v)
    let q ← f (snd_l v)
    return k p q
  let three k := do
    let p ← f (fst_l v)
    let q ← f (fst_l (snd_l v))
    let r ← f (snd_l (snd_l v))
    return k p q r
  if n = 0 then none else
  match tag_l n with
  | 0 => three (fun p q r => ⟨_,.implication_distribution p q r⟩)
  | 1 => one (fun p => ⟨_,.self_implication p⟩)
  | 2 => two (fun p q => ⟨_,.weakening p q⟩)
  | 3 => two (fun p q => ⟨_,.contradiction p q⟩)
  | 4 => one (fun p => ⟨_,.classical p⟩)
  | 5 => two (fun p q => ⟨_,.explosion p q⟩)
  | 6 => two (fun p q => ⟨_,.case_analysis p q⟩)
  | 7 => some ⟨_,.truth_intro⟩
  | 8 => one (fun p => ⟨_,.falsum_elimination p⟩)
  | 9 => one (fun p => ⟨_,.negation_intro p⟩)
  | 10 => one (fun p => ⟨_,.negation_elimination p⟩)
  | 11 => two (fun p q => ⟨_,.conjunction_intro p q⟩)
  | 12 => two (fun p q => ⟨_,.conjunction_elim_left p q⟩)
  | 13 => two (fun p q => ⟨_,.conjunction_elim_right p q⟩)
  | 14 => two (fun p q => ⟨_,.disjunction_intro_left p q⟩)
  | 15 => two (fun p q => ⟨_,.disjunction_intro_right p q⟩)
  | 16 => three (fun p q r => ⟨_,.disjunction_elimination p q r⟩)
  | 17 => two (fun p q => ⟨_,.biconditional_intro p q⟩)
  | 18 => two (fun p q => ⟨_,.biconditional_elim_left p q⟩)
  | 19 => two (fun p q => ⟨_,.biconditional_elim_right p q⟩)
  | 20 => do
    let p ← b (fst_l v)
    let x ← t (snd_l v)
    return ⟨_,.forall_specialization s p x⟩
  | 21 => do
    let p ← u (fst_l v)
    let q ← u (snd_l v)
    return ⟨_,.forall_distribution s p q⟩
  | 22 => one (fun p => ⟨_,.vacuous_forall s p⟩)
  | 23 => do
    let p ← b (fst_l v)
    let x ← t (snd_l v)
    return ⟨_,.exists_introduction s p x⟩
  | 24 => do
    let p ← u (fst_l v)
    let q ← f (snd_l v)
    return ⟨_,.exists_elimination s p q⟩
  | 25 => do
    let x ← t (fst_l v)
    let y ← t (fst_l (snd_l v))
    let p ← b (snd_l (snd_l v))
    return ⟨_,.equality_substitution s x y p⟩
  | 26 => (t v).map (fun x => ⟨_,.equality_reflexivity x⟩)
  | _+27 => none

@[simp] theorem logical_roundtrip {Δ : List sort_m} {p : OpenFormula (sig_m d) Δ}
    (h : HilbertBaseAxiom (sig_m d) p) : logical_at C Δ (logical_code C h) = some ⟨p,h⟩ := by
  cases h with
  | forall_specialization a p t | forall_distribution a p t => cases a <;> simp [logical_at,logical_code]
  | exists_introduction a p t | exists_elimination a p t => cases a <;> simp [logical_at,logical_code]
  | vacuous_forall a p => cases a <;> simp [logical_at,logical_code]
  | equality_substitution a t u p => cases a <;> simp [logical_at,logical_code]
  | @equality_reflexivity a t => cases a <;> simp [logical_at,logical_code]
  | _ => simp [logical_at,logical_code]

end YesMetaZFC.Logic.Arithmetic.Effective
