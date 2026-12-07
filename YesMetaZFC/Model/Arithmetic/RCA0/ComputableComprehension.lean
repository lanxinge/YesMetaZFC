import YesMetaZFC.Model.Arithmetic.RCA0.OracleRepresentation
import YesMetaZFC.Logic.Arithmetic.Recursive.OraclePredicates

/-! # 从计算证书到 RCA₀ 理解

把可枚举性的见证直接代入验证器的图。正反两种验证器分别给出 Σ⁰₁ 和 Π⁰₁ 定义；
在标准数域上，Δ⁰₁ 理解因而包含 oracle 的每个全递归布尔归约。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.Recursive.Oracle
open Logic.Arithmetic.NatPairing OracleFormula
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Δ : SortContext τ}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC

noncomputable def Defines_d (φ : OpenFormula τ [N,S]) (X : Nat → Bool) (P : Nat → Prop) : Prop :=
  ∀ {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} (A : Z2.set_l (Z2.set_structure_l standard_m C hC)),
    (∀ i, A.val i ↔ X i = true) → ∀ n : Nat,
      φ.satisfies (((Env.empty (M := Z2.set_structure_l standard_m C hC)).pushFree A).pushFree
        (show Z2.num_l (Z2.set_structure_l standard_m C hC) from n)) ↔ P n

/-- 每个相对可枚举的谓词有一个统一使用单个集参数的正存在定义。 -/
theorem ce_formula_m {X : Nat → Bool} {P : Nat → Prop} (h : Ce_d X P) :
    ∃ φ : (OpenFormula τ [N, S]), Positive_m φ ∧ Defines_d φ X P := by
  obtain_dep ⟨v, hv, ev⟩ := h
  obtain_dep ⟨g, hg, eg⟩ := represent_m hv
  refine ⟨.existsE N (.existsE N (.conj (pair_m (.fvar .here) (.bvar (.there .here)) (.bvar .here))
      (call_m g (.fvar (.there .here)) (.bvar .here) one_m))),
    .ex (.ex (.conj (.bounded (pair_bound_m _ _ _)) (call_pos_m hg _ _ _))), ?_⟩
  intro C hC A hA n
  simp only [Formula.satisfies, pair_sat_m, call_sat_m]
  change (∃ t k : Nat, pair_l n t = k ∧ Holds_d (hC := hC) g A k 1) ↔ _
  constructor
  · rintro ⟨t, _, rfl, e⟩
    exact (ev n).mpr ⟨t, (eg A hA _ _).mp e⟩
  · intro e
    obtain_dep ⟨t, ht⟩ := (ev n).mp e
    exact ⟨t, pair_l n t, rfl, (eg A hA _ _).mpr ht⟩

theorem ce_sigma_m {X : Nat → Bool} {P : Nat → Prop} (h : Ce_d X P) :
    ∃ p : (OpenFormula τ [N,S]), Sigma1_m p ∧ Defines_d p X P := by
  obtain_dep ⟨φ, hφ, eφ⟩ := ce_formula_m h
  obtain_dep ⟨p, _, hp, _, ep⟩ := normal_forms_m hφ
  exact ⟨p, hp, fun {C hC} A hA n => (ep C hC _).1.trans (eφ A hA n)⟩

/-- 在具体参数赋值下，等价的 Σ⁰₁、Π⁰₁ 定义把同一谓词放入集域。 -/
theorem delta_set_m (hR : Theory.Models 𝒩 theory_m) (η : Env 𝒩 [] Δ) {P : Nat → Prop}
    {φ ψ : OpenFormula τ (N :: Δ)} (hp : Sigma1_m φ) (hq : Pi1_m ψ)
    (ep : ∀ n : Nat, φ.satisfies (η.pushFree (show Z2.num_l 𝒩 from n)) ↔ P n)
    (eq : ∀ n : Nat, ψ.satisfies (η.pushFree (show Z2.num_l 𝒩 from n)) ↔ P n) : C P := by
  have δ := (Automation.ModelClosure.forall_close_iff (delta_m φ ψ)).mp
    (hR _ (.comprehension φ ψ hp hq)) η
  obtain_dep ⟨A, hA⟩ := (Z2.comprehension_sat_m φ η).mp (δ
    ((Formula.satisfies_forallFreeTop η (.iff φ ψ)).mpr (fun n => (ep n).trans (eq n).symm)))
  have e : A.val = P := funext (fun n => propext ((hA n).trans (ep n)))
  exact e ▸ A.property

theorem computable_set_m (hR : Theory.Models 𝒩 theory_m) {X : Nat → Bool} (A : Z2.set_l 𝒩)
    (hA : ∀ i, A.val i ↔ X i = true) {P : Nat → Prop} (pos : Ce_d X P) (neg : Ce_d X (fun n => ¬P n)) :
    C P := by
  obtain_dep ⟨φ, hφ, eφ⟩ := ce_formula_m pos
  obtain_dep ⟨ψ, hψ, eψ⟩ := ce_formula_m neg
  obtain_dep ⟨p, _, hp, _, ep⟩ := normal_forms_m hφ
  obtain_dep ⟨_, q, _, hq, eq⟩ := normal_forms_m hψ
  let η := (Env.empty (M := 𝒩)).pushFree A
  apply delta_set_m hR η hp hq
  · exact fun n => (ep C hC _).1.trans (eφ A hA n)
  · intro n
    exact (eq C hC _).2.trans ((not_congr (eψ A hA n)).trans (by simp))

theorem reduction_set_m (hR : Theory.Models 𝒩 theory_m) {X Y : Nat → Bool} (A : Z2.set_l 𝒩)
    (hA : ∀ i, A.val i ↔ X i = true) (h : Rec_d X (bit_l Y)) : C (fun i => Y i = true) := by
  apply computable_set_m hR A hA
  · exact (h.fiber_m 1).congr_m (fun i => by cases e : Y i <;> simp [bit_l, e])
  · exact (h.fiber_m 0).congr_m (fun i => by cases e : Y i <;> simp [bit_l, e])

end YesMetaZFC.Model.Arithmetic.RCA0
