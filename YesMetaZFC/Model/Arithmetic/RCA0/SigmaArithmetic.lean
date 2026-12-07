import YesMetaZFC.Model.Arithmetic.RCA0.SigmaSections
import YesMetaZFC.Model.Arithmetic.Z2.TheoryEquivalence

/-! # 由 Σ⁰₁ 理解得到任意算术理解

给每个算术子公式赋予一个数集，记录它在全部内部数赋值下的真值。
加一个数存在量词就是投影编码元组的首坐标，数全称由补集与存在投影给出。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.SigmaComp
open Logic FirstOrder Logic.Arithmetic.RCA0 NumericTuple
open Logic.Arithmetic.ACA0 (arith_m)
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {L : Structure.{0,0,0,u} τ} {Γ Δ : SortContext τ}
local_alias "M" => Z2.reduct_m L
local_alias "D" => Z2.num_l L

private theorem set_slot_m {k} (t : Term τ (slots_m k) Δ S) : ∃ i : Variable Δ S, t = .fvar i := by
  match t with
  | .bvar v => exact (no_set_m k v).elim
  | .fvar v => exact ⟨v, rfl⟩

private theorem subst_arith_m {Γ Δ A B : SortContext τ} (φ : Formula τ Γ Δ) (ok : arith_m φ)
    (b : VariableSubstitution τ Γ A B) (f : VariableSubstitution τ Δ A B) : arith_m (φ.substituteMapped b f) := by
  induction φ generalizing A B with
  | falsum | truth | rel | equal => rfl
  | neg _ ih => exact ih ok _ _
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    obtain_dep ⟨a, c⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨ih a _ _, jh c _ _⟩
  | forallE s _ ih | existsE s _ ih => cases s with | num => exact ih ok _ _ | set => cases ok

variable (h : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m)
include h

private theorem truth_set_m {Γ Δ : SortContext τ} (φ : Formula τ Γ Δ) (ok : arith_m φ) :
    ∀ (k : Nat) (e : Γ = slots_m k) (η : Env L [] Δ),
      Represents_d (fun a : Assignment L (slots_m k) => (e ▸ φ).satisfies ⟨a, η.freeVal⟩) := by
  induction φ with
  | falsum =>
    rintro k rfl η
    exact bounded_m h .falsum .falsum η
  | truth =>
    rintro k rfl η
    exact bounded_m h .truth .truth η
  | rel r ts =>
    rintro k rfl η
    match r, ts with
    | .mem, .cons t (.cons X .nil) => exact bounded_m h _ (.mem t X) η
  | @equal _ _ s t v =>
    rintro k rfl η
    cases s with
    | num => exact bounded_m h _ (.eq t v) η
    | set =>
      obtain ⟨i, rfl⟩ := set_slot_m t
      obtain ⟨j, rfl⟩ := set_slot_m v
      by_cases e : η.freeVal i = η.freeVal j
      · exact congr_m (bounded_m (k := k) h .truth .truth η) (fun _ => iff_of_true trivial e)
      · exact congr_m (bounded_m (k := k) h .falsum .falsum η) (fun _ => iff_of_false id e)
  | neg _ ih =>
    rintro k rfl η
    exact neg_m h (ih ok k rfl η)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    rintro k rfl η
    obtain_dep ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    have r := ih a k rfl η
    have t := jh b k rfl η
    first
    | exact boolean_m h r t And (.conj left_m right_m) (.conj (.mem _ _) (.mem _ _)) (fun _ _ _ => Iff.rfl)
    | exact boolean_m h r t Or (.disj left_m right_m) (.disj (.mem _ _) (.mem _ _)) (fun _ _ _ => Iff.rfl)
    | exact boolean_m h r t (fun a b => a → b) (.imp left_m right_m) (.imp (.mem _ _) (.mem _ _)) (fun _ _ _ => Iff.rfl)
    | exact boolean_m h r t Iff (.iff left_m right_m) (.iff (.mem _ _) (.mem _ _)) (fun _ _ _ => Iff.rfl)
  | existsE s p ih =>
    cases s with
    | set => cases ok
    | num =>
      rintro k rfl η
      exact project_m h (ih ok (k+1) rfl η)
  | forallE s p ih =>
    cases s with
    | set => cases ok
    | num =>
      rintro k rfl η
      apply congr_m (neg_m h (project_m h (neg_m h (ih ok (k+1) rfl η))))
      intro a
      exact Classical.not_exists_not

theorem comprehension_m (φ : OpenFormula τ (N :: Δ)) (ok : arith_m φ) (η : Env L [] Δ) :
    ∃ X : Z2.set_l L, ∀ n, Z2.mem_l n X ↔ φ.satisfies (η.pushFree n) := by
  obtain_dep ⟨Y, hy⟩ := truth_set_m h φ.abstractFreeTop (subst_arith_m φ ok _ _) 1 rfl η
  let p : OpenFormula τ [N,S] := .existsE N (.conj
    (pair_m (.fvar .here) Logic.Arithmetic.Z2.zero_m (.bvar .here))
    (Logic.Arithmetic.Z2.mem_m (.bvar .here) (.fvar (.there .here))))
  let ν : Env L [] [S] := Env.empty.pushFree Y
  obtain_dep ⟨X, hx⟩ := positive_set_m h p (.ex (.bounded (.conj (pair_bound_m _ _ _) (.mem _ _)))) ν
  refine ⟨X, fun n => (hx n).trans ?_⟩
  have read : p.satisfies (ν.pushFree n) ↔ ∃ z : D, Pairing.graph_l (ℳ := M) n (Z2.zero_l L) z ∧ Z2.mem_l z Y := by
    simp only [p, Formula.satisfies, Z2.Pairing.graph_m]; rfl
  apply read.trans
  let a : Assignment L (slots_m 1) := Assignment.push n η.boundVal
  have bit (z : D) (hz : Pairing.graph_l (ℳ := M) n (Z2.zero_l L) z) : Z2.mem_l z Y ↔ φ.satisfies (η.pushFree n) :=
    (hy a z ⟨Z2.zero_l L, hz, rfl⟩).trans (Formula.satisfies_abstractFreeTop η n φ)
  constructor
  · rintro ⟨z, hz, hY⟩; exact (bit z hz).mp hY
  · intro ht
    obtain_dep ⟨z, hz⟩ := Pairing.total_m (ℳ := M) n (Z2.zero_l L)
    exact ⟨z, hz, (bit z hz).mpr ht⟩

omit h in
/-- 加入 Σ⁰₁ 理解后，每个模型都满足全部算术理解及集合归纳。 -/
theorem models_iff_m : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m ↔ Theory.Models L Logic.Arithmetic.ACA0.theory_m := by
  constructor
  · intro hs θ ht
    cases ht with
    | number k => exact hs _ (.base (.number k))
    | extensionality => exact hs _ (.base .extensionality)
    | set_induction =>
      have hR : Theory.Models L Logic.Arithmetic.RCA0.theory_m := fun p hp => hs p (.base hp)
      exact set_induction_derives_m.sound hR Env.empty
    | comprehension φ hp =>
      apply (Automation.ModelClosure.forall_close_iff _).mpr
      exact fun η => (Z2.comprehension_sat_m φ η).mpr (comprehension_m hs φ hp η)
  · intro ha θ ht
    exact (Logic.Arithmetic.RCA0.SigmaComp.aca_derives_m ht).sound ha Env.empty

omit h in
theorem derives_iff_m {Γ : Context τ Δ} {φ : OpenFormula τ Δ} :
    Derives Logic.Arithmetic.RCA0.SigmaComp.theory_m Γ φ ↔ Derives Logic.Arithmetic.ACA0.theory_m Γ φ :=
  Z2.derives_iff_models_m (fun _ => models_iff_m)

end YesMetaZFC.Model.Arithmetic.RCA0.SigmaComp
