import YesMetaZFC.Logic.Arithmetic.RCA0.Pairing
import YesMetaZFC.Model.Arithmetic.Z2.Pairing
import YesMetaZFC.Model.Arithmetic.PA.PairingBounds
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Logic.Arithmetic.RCA0.SigmaComprehension

section _merged_0_NumericTuple
/-! # 用一个数表示任意固定元数的数赋值

空元组以零表示。添加首坐标时，用同一个平方分层配对关系连接首项与尾码。
元数由外部公式的绑定深度决定，各坐标和编码都取自整个模型数域。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.NumericTuple
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {Γ Δ : SortContext τ}

noncomputable def slots_m : Nat → SortContext τ
  | 0 => []
  | k+1 => N :: slots_m k

noncomputable def coord_m : (k : Nat) → Fin k → Variable (slots_m k) N
  | 0, i => Fin.elim0 i
  | k+1, i => Fin.cases .here (fun j => .there (coord_m k j)) i

private theorem covers_m (k : Nat) {s} (v : Variable (slots_m k) s) :
    ∃ (e : s = N) (i : Fin k), (e ▸ v) = coord_m k i := by
  induction k generalizing s with
  | zero => cases v
  | succ k ih =>
    cases v with
    | here => exact ⟨rfl, 0, rfl⟩
    | there v =>
      obtain ⟨rfl, i, e⟩ := ih v
      exact ⟨rfl, i.succ, congrArg Variable.there e⟩

theorem assignment_ext_m {L : Structure.{0,0,0,u} τ} {k : Nat} {a b : Assignment L (slots_m k)}
    (h : ∀ i : Fin k, a (coord_m k i) = b (coord_m k i)) : @a = @b := by
  funext s v
  obtain ⟨rfl, i, rfl⟩ := covers_m k v
  exact h i

theorem no_set_m (k : Nat) (v : Variable (slots_m k) Logic.Arithmetic.Z2.sort_m.set) : False := by
  obtain_dep ⟨e, _⟩ := covers_m k v
  cases e

noncomputable def code_m : (k : Nat) → {Γ Δ : SortContext τ} → (Fin k → Term τ Γ Δ N) → Term τ Γ Δ N → Formula τ Γ Δ
  | 0, _, _, _, z => .equal z Logic.Arithmetic.Z2.zero_m
  | k+1, _, _, a, z => .existsE N (.conj (pair_m ((a 0).weakenBound N) (.bvar .here) (z.weakenBound N))
      (code_m k (fun i => (a i.succ).weakenBound N) (.bvar .here)))

theorem positive_m (k : Nat) (a : Fin k → Term τ Γ Δ N) (z : Term τ Γ Δ N) : Positive_m (code_m k a z) := by
  induction k generalizing Γ Δ with
  | zero => exact .bounded (.eq _ _)
  | succ k ih => exact .ex (.conj (.bounded (pair_bound_m _ _ _)) (ih _ _))

variable {L : Structure.{0,0,0,u} τ}
local_alias "D" => Z2.num_l L
local_alias "M" => Z2.reduct_m L

noncomputable def Codes_d (L : Structure.{0,0,0,u} τ) : (k : Nat) → (Fin k → Z2.num_l L) → Z2.num_l L → Prop
  | 0, _, z => z = Z2.zero_l L
  | k+1, a, z => ∃ w : Z2.num_l L, Pairing.graph_l (ℳ := Z2.reduct_m L) (a 0) w z ∧ Codes_d L k (fun i => a i.succ) w

theorem sat_m (k : Nat) (η : Env L Γ Δ) (a : Fin k → Term τ Γ Δ N) (z : Term τ Γ Δ N) :
    (code_m k a z).satisfies η ↔ Codes_d L k (fun i => (a i).eval η) (z.eval η) := by
  induction k generalizing Γ Δ with
  | zero => exact Iff.rfl
  | succ k ih =>
    simp only [code_m, Codes_d, Formula.satisfies, Z2.Pairing.graph_m, Term.eval_weakenBound, ih]
    rfl

theorem total_m (k : Nat) (a : Fin k → D) : ∃ z : D, Codes_d L k a z := by
  induction k with
  | zero => exact ⟨Z2.zero_l L, rfl⟩
  | succ k ih =>
    obtain_dep ⟨w, hw⟩ := ih (fun i => a i.succ)
    obtain_dep ⟨z, hz⟩ := Pairing.total_m (ℳ := M) (a 0) w
    exact ⟨z, w, hz, hw⟩

theorem values_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m)
    {k : Nat} {a b : Fin k → D} {z : D} (ha : Codes_d L k a z) (hb : Codes_d L k b z) : ∀ i, a i = b i := by
  induction k generalizing z with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    obtain_dep ⟨w, hw, h₁⟩ := ha
    obtain_dep ⟨v, hv, h₂⟩ := hb
    obtain ⟨head, rfl⟩ := PA.Pairing.injective_m hD _ _ _ _ hw hv
    exact Fin.cases head (ih h₁ h₂)

noncomputable def close_m : (k : Nat) → Formula τ (slots_m k) Δ → OpenFormula τ Δ
  | 0, φ => φ
  | k+1, φ => close_m k (.existsE N φ)

theorem close_positive_m (k : Nat) (p : Formula τ (slots_m k) Δ) (hp : Positive_m p) : Positive_m (close_m k p) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact ih _ (.ex hp)

theorem close_sat_m (k : Nat) (η : Env L [] Δ) (p : Formula τ (slots_m k) Δ) :
    (close_m k p).satisfies η ↔ ∃ a : Assignment L (slots_m k), p.satisfies ⟨a, η.freeVal⟩ := by
  induction k with
  | zero =>
    have eq (a : Assignment L []) : (⟨a, η.freeVal⟩ : Env L [] Δ) = η := Env.ext (fun i => nomatch i) (fun _ => rfl)
    exact ⟨fun h => ⟨η.boundVal, h⟩, fun ⟨a, h⟩ => eq a ▸ h⟩
  | succ k ih =>
    rw [close_m, ih]
    constructor
    · rintro ⟨a, x, hx⟩
      exact ⟨Assignment.push x a, hx⟩
    · rintro ⟨b, hb⟩
      let a : Assignment L (slots_m k) := fun i => b (.there i)
      refine ⟨a, b .here, ?_⟩
      have e : @Eq (Assignment L (N :: slots_m k)) (Assignment.push (b .here) a) (@b) := by
        funext s i; cases i <;> rfl
      change p.satisfies ⟨Assignment.push (b .here) a, η.freeVal⟩
      rw [e]
      exact hb

end YesMetaZFC.Model.Arithmetic.RCA0.NumericTuple
end _merged_0_NumericTuple

section _merged_1_SigmaSections
/-! # Σ⁰₁ 理解下有界真值集、布尔运算与存在投影 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.SigmaComp
open Logic FirstOrder Logic.Arithmetic.RCA0 NumericTuple
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {L : Structure.{0,0,0,u} τ} {Δ : SortContext τ} {k : Nat}
local_alias "D" => Z2.num_l L
local_alias "M" => Z2.reduct_m L

theorem positive_set_m (h : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m)
    (φ : OpenFormula τ (N :: Δ)) (hp : Positive_m φ) (η : Env L [] Δ) :
    ∃ X : Z2.set_l L, ∀ n, Z2.mem_l n X ↔ φ.satisfies (η.pushFree n) := by
  have hi : Theory.Models L ParamInd.theory_m := fun θ ht => h θ (.base (ParamInd.rca_extends_m ht))
  obtain_dep ⟨p, _, hσ, _, e⟩ := internal_normal_forms_m.{u} hp
  obtain_dep ⟨X, hx⟩ := (Z2.comprehension_sat_m p η).mp
    ((Automation.ModelClosure.forall_close_iff _).mp (h _ (.collect p hσ)) η)
  exact ⟨X, fun n => (hx n).trans ((e L hi _).1)⟩

noncomputable def Represents_d (R : Assignment L (slots_m k) → Prop) : Prop :=
  ∃ X : Z2.set_l L, ∀ (a : Assignment L (slots_m k)) (z : D),
    Codes_d L k (fun i => a (coord_m k i)) z → (Z2.mem_l z X ↔ R a)

theorem congr_m {R T : Assignment L (slots_m k) → Prop} (r : Represents_d R) (eq : ∀ a, R a ↔ T a) : Represents_d T := by
  obtain_dep ⟨X, hx⟩ := r
  exact ⟨X, fun a z hz => (hx a z hz).trans (eq a)⟩

variable (h : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m)
include h

theorem bounded_m (φ : Formula τ (slots_m k) Δ) (hp : Bounded_m φ) (η : Env L [] Δ) :
    Represents_d (fun a : Assignment L (slots_m k) => φ.satisfies ⟨a, η.freeVal⟩) := by
  let enc : Formula τ (slots_m k) (N :: Δ) := code_m k (fun i => .bvar (coord_m k i)) (.fvar .here)
  let test := close_m k (.conj enc (φ.weakenFree N))
  obtain_dep ⟨X, hx⟩ := positive_set_m h test (close_positive_m _ _ (.conj (positive_m _ _ _) (.bounded hp.weaken_m))) η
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

noncomputable abbrev left_m : OpenFormula τ [N,S,S] := Logic.Arithmetic.Z2.mem_m (.fvar .here) (.fvar (.there .here))
noncomputable abbrev right_m : OpenFormula τ [N,S,S] := Logic.Arithmetic.Z2.mem_m (.fvar .here) (.fvar (.there (.there .here)))

/-- 布尔运算只对两个已存在的集合逐点进行。 -/
theorem boolean_m {R T : Assignment L (slots_m k) → Prop} (a : Represents_d R) (b : Represents_d T)
    (F : Prop → Prop → Prop) (p : OpenFormula τ [N,S,S]) (hp : Bounded_m p)
    (read : ∀ (X Y : Z2.set_l L) (n : D), p.satisfies (((Env.empty.pushFree Y).pushFree X).pushFree n) ↔ F (Z2.mem_l n X) (Z2.mem_l n Y)) :
    Represents_d (fun v => F (R v) (T v)) := by
  obtain_dep ⟨X, hx⟩ := a
  obtain_dep ⟨Y, hy⟩ := b
  obtain_dep ⟨Z, hz⟩ := positive_set_m h p (.bounded hp) ((Env.empty.pushFree Y).pushFree X)
  refine ⟨Z, fun v z hv => ?_⟩
  exact ((hz z).trans (read X Y z)).trans (Iff.of_eq (congr (congrArg F (propext (hx v z hv))) (propext (hy v z hv))))

theorem neg_m {R : Assignment L (slots_m k) → Prop} (r : Represents_d R) : Represents_d (fun v => ¬ R v) :=
  boolean_m h r r (fun a _ => ¬a) (.neg left_m) (.neg (.mem _ _)) (fun _ _ _ => Iff.rfl)

theorem project_m {R : Assignment L (slots_m (k+1)) → Prop} (r : Represents_d R) :
    Represents_d (fun a : Assignment L (slots_m k) => ∃ x : D, R (Assignment.push x a)) := by
  obtain_dep ⟨Y, hy⟩ := r
  let p : OpenFormula τ [N,S] := .existsE N (.existsE N (.conj
    (pair_m (.bvar (.there .here)) (.fvar .here) (.bvar .here))
    (Logic.Arithmetic.Z2.mem_m (.bvar .here) (.fvar (.there .here)))))
  let η : Env L [] [S] := Env.empty.pushFree Y
  obtain_dep ⟨X, hx⟩ := positive_set_m h p (.ex (.ex (.bounded (.conj (pair_bound_m _ _ _) (.mem _ _))))) η
  have read (z : D) : p.satisfies (η.pushFree z) ↔ ∃ x w : D, Pairing.graph_l (ℳ := M) x z w ∧ Z2.mem_l w Y := by
    simp only [p, Formula.satisfies, Z2.Pairing.graph_m]; rfl
  refine ⟨X, fun a z ha => ((hx z).trans (read z)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, w, hc, hw⟩
    exact ⟨x, (hy (Assignment.push x a) w ⟨z, hc, ha⟩).mp hw⟩
  · rintro ⟨x, hr⟩
    obtain_dep ⟨w, hw⟩ := Pairing.total_m (ℳ := M) x z
    exact ⟨x, w, hw, (hy (Assignment.push x a) w ⟨z, hw, ha⟩).mpr hr⟩

end YesMetaZFC.Model.Arithmetic.RCA0.SigmaComp
end _merged_1_SigmaSections
