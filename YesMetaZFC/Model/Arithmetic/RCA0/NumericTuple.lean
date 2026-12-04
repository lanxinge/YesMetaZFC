import YesMetaZFC.Logic.Arithmetic.RCA0.Pairing
import YesMetaZFC.Model.Arithmetic.Z2.Pairing
import YesMetaZFC.Model.Arithmetic.PA.PairingBounds

/-! # 用一个数表示任意固定元数的数赋值

空元组以零表示。添加首坐标时，用同一个平方分层配对关系连接首项与尾码。
元数由外部公式的绑定深度决定，各坐标和编码都取自整个模型数域。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.NumericTuple
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {Γ Δ : SortContext τ}

def slots_m : Nat → SortContext τ
  | 0 => []
  | k+1 => N :: slots_m k

def coord_m : (k : Nat) → Fin k → Variable (slots_m k) N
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
  obtain ⟨e, _⟩ := covers_m k v
  cases e

def code_m : (k : Nat) → {Γ Δ : SortContext τ} → (Fin k → Term τ Γ Δ N) → Term τ Γ Δ N → Formula τ Γ Δ
  | 0, _, _, _, z => .equal z Logic.Arithmetic.Z2.zero_m
  | k+1, _, _, a, z => .existsE N (.conj (pair_m ((a 0).weakenBound N) (.bvar .here) (z.weakenBound N))
      (code_m k (fun i => (a i.succ).weakenBound N) (.bvar .here)))

theorem positive_m (k : Nat) (a : Fin k → Term τ Γ Δ N) (z : Term τ Γ Δ N) : Positive_m (code_m k a z) := by
  induction k generalizing Γ Δ with
  | zero => exact .bounded (.eq _ _)
  | succ k ih => exact .ex (.conj (.bounded (pair_bound_m _ _ _)) (ih _ _))

variable {L : Structure.{0,0,0,u} τ}
local notation "D" => Z2.num_l L
local notation "M" => Z2.reduct_m L

def Codes_d (L : Structure.{0,0,0,u} τ) : (k : Nat) → (Fin k → Z2.num_l L) → Z2.num_l L → Prop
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
    obtain ⟨w, hw⟩ := ih (fun i => a i.succ)
    obtain ⟨z, hz⟩ := Pairing.total_m (ℳ := M) (a 0) w
    exact ⟨z, w, hz, hw⟩

theorem values_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m)
    {k : Nat} {a b : Fin k → D} {z : D} (ha : Codes_d L k a z) (hb : Codes_d L k b z) : ∀ i, a i = b i := by
  induction k generalizing z with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    obtain ⟨w, hw, h₁⟩ := ha
    obtain ⟨v, hv, h₂⟩ := hb
    obtain ⟨head, rfl⟩ := PA.Pairing.injective_m hD _ _ _ _ hw hv
    exact Fin.cases head (ih h₁ h₂)

def close_m : (k : Nat) → Formula τ (slots_m k) Δ → OpenFormula τ Δ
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
