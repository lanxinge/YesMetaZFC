import YesMetaZFC.Model.Arithmetic.RCA0.NumericTuple
import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Logic.Arithmetic.RCA0.SigmaComprehension

/-! # Σ⁰₁ 理解下有界真值集、布尔运算与存在投影 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.SigmaComp
open Logic FirstOrder Logic.Arithmetic.RCA0 NumericTuple
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
variable {L : Structure.{0,0,0,u} τ} {Δ : SortContext τ} {k : Nat}
local notation "D" => Z2.num_l L
local notation "M" => Z2.reduct_m L

theorem positive_set_m (h : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m)
    (φ : OpenFormula τ (N :: Δ)) (hp : Positive_m φ) (η : Env L [] Δ) :
    ∃ X : Z2.set_l L, ∀ n, Z2.mem_l n X ↔ φ.satisfies (η.pushFree n) := by
  have hi : Theory.Models L ParamInd.theory_m := fun θ ht => h θ (.base (ParamInd.rca_extends_m ht))
  obtain ⟨p, _, hσ, _, e⟩ := internal_normal_forms_m.{u} hp
  obtain ⟨X, hx⟩ := (Z2.comprehension_sat_m p η).mp
    ((Automation.ModelClosure.forall_close_iff _).mp (h _ (.collect p hσ)) η)
  exact ⟨X, fun n => (hx n).trans ((e L hi _).1)⟩

def Represents_d (R : Assignment L (slots_m k) → Prop) : Prop :=
  ∃ X : Z2.set_l L, ∀ (a : Assignment L (slots_m k)) (z : D),
    Codes_d L k (fun i => a (coord_m k i)) z → (Z2.mem_l z X ↔ R a)

theorem congr_m {R T : Assignment L (slots_m k) → Prop} (r : Represents_d R) (eq : ∀ a, R a ↔ T a) : Represents_d T := by
  obtain ⟨X, hx⟩ := r
  exact ⟨X, fun a z hz => (hx a z hz).trans (eq a)⟩

variable (h : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m)
include h

theorem bounded_m (φ : Formula τ (slots_m k) Δ) (hp : Bounded_m φ) (η : Env L [] Δ) :
    Represents_d (fun a : Assignment L (slots_m k) => φ.satisfies ⟨a, η.freeVal⟩) := by
  let enc : Formula τ (slots_m k) (N :: Δ) := code_m k (fun i => .bvar (coord_m k i)) (.fvar .here)
  let test := close_m k (.conj enc (φ.weakenFree N))
  obtain ⟨X, hx⟩ := positive_set_m h test (close_positive_m _ _ (.conj (positive_m _ _ _) (.bounded hp.weaken_m))) η
  have read (z : D) : test.satisfies (η.pushFree z) ↔ ∃ b : Assignment L (slots_m k),
      Codes_d L k (fun i => b (coord_m k i)) z ∧ φ.satisfies ⟨b, η.freeVal⟩ := by
    apply (close_sat_m _ _ _).trans
    apply exists_congr
    intro b
    let ν : Env L (slots_m k) Δ := ⟨b, η.freeVal⟩
    exact and_congr (sat_m k (ν.pushFree z) _ _) (Formula.satisfies_weakenFree ν z φ)
  refine ⟨X, fun a z hz => ((hx z).trans (read z)).trans ⟨?_, fun ha => ⟨a, hz, ha⟩⟩⟩
  rintro ⟨b, hb, truth⟩
  have hD := ISigma1.delta_m (ISigma1.reduct_of_rca_m (fun θ ht => h θ (.base ht)))
  have same : @b = @a := assignment_ext_m (values_m hD hb hz)
  exact same ▸ truth

abbrev left_m : OpenFormula τ [N,S,S] := Logic.Arithmetic.Z2.mem_m (.fvar .here) (.fvar (.there .here))
abbrev right_m : OpenFormula τ [N,S,S] := Logic.Arithmetic.Z2.mem_m (.fvar .here) (.fvar (.there (.there .here)))

/-- 布尔运算只对两个已存在的集合逐点进行。 -/
theorem boolean_m {R T : Assignment L (slots_m k) → Prop} (a : Represents_d R) (b : Represents_d T)
    (F : Prop → Prop → Prop) (p : OpenFormula τ [N,S,S]) (hp : Bounded_m p)
    (read : ∀ (X Y : Z2.set_l L) (n : D), p.satisfies (((Env.empty.pushFree Y).pushFree X).pushFree n) ↔ F (Z2.mem_l n X) (Z2.mem_l n Y)) :
    Represents_d (fun v => F (R v) (T v)) := by
  obtain ⟨X, hx⟩ := a
  obtain ⟨Y, hy⟩ := b
  obtain ⟨Z, hz⟩ := positive_set_m h p (.bounded hp) ((Env.empty.pushFree Y).pushFree X)
  refine ⟨Z, fun v z hv => ?_⟩
  exact ((hz z).trans (read X Y z)).trans (Iff.of_eq (congr (congrArg F (propext (hx v z hv))) (propext (hy v z hv))))

theorem neg_m {R : Assignment L (slots_m k) → Prop} (r : Represents_d R) : Represents_d (fun v => ¬ R v) :=
  boolean_m h r r (fun a _ => ¬a) (.neg left_m) (.neg (.mem _ _)) (fun _ _ _ => Iff.rfl)

theorem project_m {R : Assignment L (slots_m (k+1)) → Prop} (r : Represents_d R) :
    Represents_d (fun a : Assignment L (slots_m k) => ∃ x : D, R (Assignment.push x a)) := by
  obtain ⟨Y, hy⟩ := r
  let p : OpenFormula τ [N,S] := .existsE N (.existsE N (.conj
    (pair_m (.bvar (.there .here)) (.fvar .here) (.bvar .here))
    (Logic.Arithmetic.Z2.mem_m (.bvar .here) (.fvar (.there .here)))))
  let η : Env L [] [S] := Env.empty.pushFree Y
  obtain ⟨X, hx⟩ := positive_set_m h p (.ex (.ex (.bounded (.conj (pair_bound_m _ _ _) (.mem _ _))))) η
  have read (z : D) : p.satisfies (η.pushFree z) ↔ ∃ x w : D, Pairing.graph_l (ℳ := M) x z w ∧ Z2.mem_l w Y := by
    simp only [p, Formula.satisfies, Z2.Pairing.graph_m]; rfl
  refine ⟨X, fun a z ha => ((hx z).trans (read z)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, w, hc, hw⟩
    exact ⟨x, (hy (Assignment.push x a) w ⟨z, hc, ha⟩).mp hw⟩
  · rintro ⟨x, hr⟩
    obtain ⟨w, hw⟩ := Pairing.total_m (ℳ := M) x z
    exact ⟨x, w, hw, (hy (Assignment.push x a) w ⟨z, hw, ha⟩).mpr hr⟩

end YesMetaZFC.Model.Arithmetic.RCA0.SigmaComp
