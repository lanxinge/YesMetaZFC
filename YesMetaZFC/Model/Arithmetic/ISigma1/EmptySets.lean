import YesMetaZFC.Logic.Arithmetic.ISigma1.Order
import YesMetaZFC.Model.Arithmetic.RCA0.InternalOrder
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain
import YesMetaZFC.Tactic.ObtainDep

/-! # 任意 IΣ₁ 数域的单元素集域扩张

唯一的集合是空集。混合有界公式中的成员原子都为假，数量词和数项逐项保留。
因此原来的一阶归纳恰能解释此扩张的每个带参数 Σ⁰₁ 归纳实例。
-/
namespace YesMetaZFC.Model.Arithmetic.ISigma1.EmptySets
open Logic FirstOrder
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num
local_alias "N₂" => Logic.Arithmetic.Z2.sort_m.num

noncomputable abbrev structure_l (M : Structure.{0,0,0,u} σ) :=
  Z2.set_structure_l M (fun X => ∀ n, ¬ X n) ⟨⟨fun _ => False, fun _ h => h⟩⟩

noncomputable abbrev ctx_m (Γ : SortContext τ) : SortContext σ := Γ.map (fun _ => N)

noncomputable def var_m {Γ : SortContext τ} {s} : Variable Γ s → Variable (ctx_m Γ) N
  | .here => .here
  | .there v => .there (var_m v)

noncomputable def term_m {Γ Δ : SortContext τ} : {s : Logic.Arithmetic.Z2.sort_m} → Term τ Γ Δ s → Term σ (ctx_m Γ) (ctx_m Δ) N
  | _, .bvar v => .bvar (var_m v)
  | _, .fvar v => .fvar (var_m v)
  | _, .app Logic.Arithmetic.func_m.zero .nil => Logic.Arithmetic.zero_m
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) => Logic.Arithmetic.succ_m (term_m t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons s .nil)) => Logic.Arithmetic.add_m (term_m t) (term_m s)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons s .nil)) => Logic.Arithmetic.mul_m (term_m t) (term_m s)

variable {M : Structure.{0,0,0,u} σ} {Γ Δ : SortContext τ}
local_alias "L" => structure_l M

private noncomputable def Match_d (η : Env L Γ Δ) (ν : Env M (ctx_m Γ) (ctx_m Δ)) : Prop :=
  (∀ v : Variable Γ N₂, ν.boundVal (var_m v) = η.boundVal v) ∧
  (∀ v : Variable Δ N₂, ν.freeVal (var_m v) = η.freeVal v)

private theorem bound_m {η : Env L Γ Δ} {ν : Env M (ctx_m Γ) (ctx_m Δ)} (h : Match_d η ν) (n : num_l M) :
    Match_d (η.pushBound (show (L).Carrier N₂ from n)) (ν.pushBound (show M.Carrier N from n)) := by
  refine ⟨?_, h.2⟩
  intro v; cases v with | here => rfl | there v => exact h.1 v

private theorem term_eval_m {η : Env L Γ Δ} {ν : Env M (ctx_m Γ) (ctx_m Δ)} (h : Match_d η ν) :
    ∀ {s} (t : Term τ Γ Δ s), match s, t with
      | .num, t => (term_m t).eval ν = t.eval η
      | .set, _ => True
  | .num, .bvar v => h.1 v
  | .num, .fvar v => h.2 v
  | .set, .bvar _ | .set, .fvar _ => trivial
  | _, .app Logic.Arithmetic.func_m.zero .nil => rfl
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) => congrArg (succ_l (ℳ := M)) (term_eval_m h t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons s .nil)) => congr (congrArg (add_l (ℳ := M)) (term_eval_m h t)) (term_eval_m h s)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons s .nil)) => congr (congrArg (mul_l (ℳ := M)) (term_eval_m h t)) (term_eval_m h s)

private noncomputable def Represents_d (M : Structure.{0,0,0,u} σ) (φ : Formula τ Γ Δ) (p : Formula σ (ctx_m Γ) (ctx_m Δ)) : Prop :=
  ∀ η ν, Match_d (M := M) η ν → (p.satisfies ν ↔ φ.satisfies η)

private theorem bounded_m {φ : Formula τ Γ Δ} (h : Logic.Arithmetic.RCA0.Bounded_m φ) :
    ∃ p, Logic.Arithmetic.ISigma1.Bounded_m p ∧ Represents_d M φ p := by
  induction h with
  | falsum => exact ⟨.falsum, .falsum, fun _ _ _ => Iff.rfl⟩
  | truth => exact ⟨.truth, .truth, fun _ _ _ => Iff.rfl⟩
  | eq t s =>
    refine ⟨.equal (term_m t) (term_m s), .eq _ _, fun η ν e => ?_⟩
    change (term_m t).eval ν = (term_m s).eval ν ↔ t.eval η = s.eval η
    exact Iff.of_eq (congr (congrArg Eq (term_eval_m e t)) (term_eval_m e s))
  | le t s =>
    refine ⟨Logic.Arithmetic.le_m (term_m t) (term_m s), ?_, fun η ν e => ?_⟩
    · exact Logic.Arithmetic.ISigma1.le_bounded_m _ _
    · rw [Arithmetic.le_sat_m, Z2.le_sat_m, show (term_m t).eval ν = t.eval η from term_eval_m e t, show (term_m s).eval ν = s.eval η from term_eval_m e s]; rfl
  | lt t s =>
    refine ⟨Logic.Arithmetic.lt_m (term_m t) (term_m s), ?_, fun η ν e => ?_⟩
    · exact Logic.Arithmetic.ISigma1.lt_bounded_m _ _
    · rw [Arithmetic.lt_sat_m, Z2.lt_sat_m, show (term_m t).eval ν = t.eval η from term_eval_m e t, show (term_m s).eval ν = s.eval η from term_eval_m e s]; rfl
  | mem t X => exact ⟨.falsum, .falsum, fun η _ _ => ⟨False.elim, (X.eval η).property (t.eval η)⟩⟩
  | neg _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    exact ⟨.neg p, .neg hp, fun η ν e => not_congr (ep η ν e)⟩
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    obtain_dep ⟨q, hq, eq⟩ := jh
    first
    | exact ⟨.conj p q, .conj hp hq, fun η ν e => and_congr (ep η ν e) (eq η ν e)⟩
    | exact ⟨.disj p q, .disj hp hq, fun η ν e => or_congr (ep η ν e) (eq η ν e)⟩
    | exact ⟨.imp p q, .imp hp hq, fun η ν e => imp_congr (ep η ν e) (eq η ν e)⟩
    | exact ⟨.iff p q, .iff hp hq, fun η ν e => iff_congr (ep η ν e) (eq η ν e)⟩
  | all t _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    refine ⟨Logic.Arithmetic.ISigma1.all_lt_m (term_m t) p, ?_, fun η ν e => ?_⟩
    · exact Logic.Arithmetic.ISigma1.all_bounded_m _ hp
    · simp only [ISigma1.all_sat_m,
        RCA0.Internal.all_m, show (term_m t).eval ν = t.eval η from term_eval_m e t]
      exact forall_congr' (fun n => imp_congr Iff.rfl (ep _ _ (bound_m e n)))
  | ex t _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    refine ⟨Logic.Arithmetic.ISigma1.ex_lt_m (term_m t) p, ?_, fun η ν e => ?_⟩
    · exact Logic.Arithmetic.ISigma1.ex_bounded_m _ hp
    · simp only [ISigma1.ex_sat_m,
        RCA0.Internal.ex_m, show (term_m t).eval ν = t.eval η from term_eval_m e t]
      exact exists_congr (fun n => and_congr Iff.rfl (ep _ _ (bound_m e n)))

private theorem prefix_m {q : Bool} {φ : Formula τ Γ Δ} (h : Logic.Arithmetic.RCA0.Prefix_m q φ) :
    ∃ p, Logic.Arithmetic.RCA0.Prefix_m q (Logic.Arithmetic.PA.Translation.formula_m p) ∧ Represents_d M φ p := by
  induction h with
  | bounded h => obtain_dep ⟨p, hp, e⟩ := bounded_m (M := M) h; exact ⟨p, .bounded hp, e⟩
  | ex _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    exact ⟨.existsE N p, .ex hp, fun _ _ e => exists_congr (fun n => ep _ _ (bound_m e n))⟩
  | all _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    exact ⟨.forallE N p, .all hp, fun _ _ e => forall_congr' (fun n => ep _ _ (bound_m e n))⟩

private theorem names_m {Δ : SortContext τ} (v : Assignment L Δ) :
    ∃ f : Assignment M (ctx_m Δ), ∀ i : Variable Δ N₂, f (var_m i) = v i := by
  induction Δ with
  | nil => exact ⟨Assignment.empty, fun i => nomatch i⟩
  | cons s Δ ih =>
    obtain_dep ⟨f, hf⟩ := ih (fun i => v (.there i))
    cases s with
    | num =>
      refine ⟨Assignment.push (M := M) (show M.Carrier N from v .here) f, ?_⟩
      intro i; cases i with | here => rfl | there i => exact hf i
    | set =>
      refine ⟨Assignment.push (zero_l M) f, ?_⟩
      intro i; cases i with | there i => exact hf i

/-- 每个带混合参数的前缀截面都由同极性的一阶公式和有限数参数表示。 -/
theorem section_m {Δ : SortContext τ} {q : Bool} {φ : OpenFormula τ (N₂ :: Δ)}
    (h : Logic.Arithmetic.RCA0.Prefix_m q φ) (η : Env L [] Δ) :
    ∃ (p : OpenFormula σ (N :: ctx_m Δ)) (ν : Env M [] (ctx_m Δ)),
      Logic.Arithmetic.RCA0.Prefix_m q (Logic.Arithmetic.PA.Translation.formula_m p) ∧
      ∀ n : num_l M, p.satisfies (ν.pushFree n) ↔ φ.satisfies (η.pushFree (show (L).Carrier N₂ from n)) := by
  obtain_dep ⟨p, hp, ep⟩ := prefix_m (M := M) h
  obtain_dep ⟨f, hf⟩ := names_m η.freeVal
  refine ⟨p, ⟨Assignment.empty, f⟩, hp, fun n => ep _ _ ?_⟩
  constructor
  · intro i; cases i
  · intro i; cases i with | here => rfl | there i => exact hf i

theorem models_m (h : Theory.Models M Logic.Arithmetic.ISigma1.theory_m) :
    Theory.Models L Logic.Arithmetic.RCA0.ParamInd.theory_m := by
  intro θ ht
  cases ht with
  | number k =>
    rw [←Logic.Arithmetic.PA.Translation.number_image_m]
    exact (Z2.set_image_true_m M _).mpr (h _ (.number (.base k)))
  | induction φ hφ =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    apply (Z2.induction_sat_m φ η).mpr
    intro step
    obtain_dep ⟨p, ν, hp, ep⟩ := section_m hφ η
    exact Fragment.induct_m h p hp ν _ ep step.1 step.2

end YesMetaZFC.Model.Arithmetic.ISigma1.EmptySets
