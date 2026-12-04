import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms

/-! # 有界矩阵的代入和正的存在公式

有界量词的界独立于新变量。代入经过量词时同时抬升已有绑定变量和自由项，
因此保留这一条件。正片段只在有界全称与正联结词下引入无界数存在量词。
-/
namespace YesMetaZFC.Logic.Arithmetic.RCA0
open FirstOrder
set_option autoImplicit false
local notation "τ" => Z2.signature_m
local notation "N" => Z2.sort_m.num
variable {Γ Δ A B : SortContext τ}

private theorem le_binder_m (s t : Term τ Γ Δ N) : Z2.le_m s t =
    .existsE N (.equal (Z2.add_m (s.weakenBound N) (.bvar .here)) (t.weakenBound N)) := by
  unfold Z2.le_m Formula.existsFreeTop
  apply congrArg (Formula.existsE (σ := τ) (bound := Γ) (free := Δ) N)
  change (Formula.equal (Z2.add_m (s.weakenFree N) (.fvar .here)) (t.weakenFree N)).substituteMapped
    (VariableSubstitution.abstractBound (σ := τ) (bound := Γ) (free := Δ) N)
    (VariableSubstitution.abstractFreeTop (σ := τ) (bound := Γ) (free := Δ) (sort := N)) = _
  simp only [Formula.substituteMapped, Z2.add_m, Term.substituteMapped, Arguments.substituteMapped,
    Term.substituteMapped_abstractFreeTop_weakenFree]
  rfl

variable (b : VariableSubstitution τ Γ A B) (f : VariableSubstitution τ Δ A B)

private theorem le_sub_m (s t : Term τ Γ Δ N) : (Z2.le_m s t).substituteMapped b f =
    Z2.le_m (s.substituteMapped b f) (t.substituteMapped b f) := by
  rw [le_binder_m, le_binder_m]
  simp only [Formula.substituteMapped, Z2.add_m, Term.substituteMapped, Arguments.substituteMapped,
    Term.substituteMapped_weakenBound]
  rfl

private theorem lt_sub_m (s t : Term τ Γ Δ N) : (Z2.lt_m s t).substituteMapped b f =
    Z2.lt_m (s.substituteMapped b f) (t.substituteMapped b f) := le_sub_m b f _ _

private theorem all_sub_m (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) :
    (all_lt_m t φ).substituteMapped b f = all_lt_m (t.substituteMapped b f)
      (φ.substituteMapped (VariableSubstitution.liftBound N b) (VariableSubstitution.weakenBound N f)) := by
  simp only [all_lt_m, Formula.substituteMapped, lt_sub_m, Term.substituteMapped_weakenBound]
  rfl

private theorem ex_sub_m (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) :
    (ex_lt_m t φ).substituteMapped b f = ex_lt_m (t.substituteMapped b f)
      (φ.substituteMapped (VariableSubstitution.liftBound N b) (VariableSubstitution.weakenBound N f)) := by
  simp only [ex_lt_m, Formula.substituteMapped, lt_sub_m, Term.substituteMapped_weakenBound]
  rfl

theorem Bounded_m.subst_m {φ : Formula τ Γ Δ} (h : Bounded_m φ) :
    Bounded_m (φ.substituteMapped b f) := by
  induction h generalizing A B with
  | falsum => exact .falsum
  | truth => exact .truth
  | eq _ _ => exact .eq _ _
  | mem _ _ => exact .mem _ _
  | le s t => rw [le_sub_m]; exact .le _ _
  | lt s t => rw [lt_sub_m]; exact .lt _ _
  | neg _ ih => exact .neg (ih _ _)
  | conj _ _ ih jh => exact .conj (ih _ _) (jh _ _)
  | disj _ _ ih jh => exact .disj (ih _ _) (jh _ _)
  | imp _ _ ih jh => exact .imp (ih _ _) (jh _ _)
  | iff _ _ ih jh => exact .iff (ih _ _) (jh _ _)
  | all t _ ih => rw [all_sub_m]; exact .all _ (ih _ _)
  | ex t _ ih => rw [ex_sub_m]; exact .ex _ (ih _ _)

theorem Bounded_m.weaken_m {φ : Formula τ Γ Δ} (h : Bounded_m φ) :
    Bounded_m (φ.weakenFree N) := by
  change Bounded_m (φ.renameMapped VariableRenaming.id (VariableRenaming.weaken N))
  rw [Formula.renameMapped_eq_substituteMapped]
  exact h.subst_m _ _

theorem Bounded_m.abstract_m {φ : Formula τ Γ (N :: Δ)} (h : Bounded_m φ) :
    Bounded_m φ.abstractFreeTop := h.subst_m _ _

inductive Positive_m : {Γ Δ : SortContext τ} → Formula τ Γ Δ → Prop where
  | bounded {Γ Δ : SortContext τ} {φ : Formula τ Γ Δ} : Bounded_m φ → Positive_m φ
  | conj {Γ Δ : SortContext τ} {φ ψ : Formula τ Γ Δ} : Positive_m φ → Positive_m ψ → Positive_m (.conj φ ψ)
  | disj {Γ Δ : SortContext τ} {φ ψ : Formula τ Γ Δ} : Positive_m φ → Positive_m ψ → Positive_m (.disj φ ψ)
  | ex {Γ Δ : SortContext τ} {φ : Formula τ (N :: Γ) Δ} : Positive_m φ → Positive_m (.existsE N φ)
  | all {Γ Δ : SortContext τ} (t : Term τ Γ Δ N) {φ} : Positive_m φ → Positive_m (all_lt_m t φ)

theorem Positive_m.arith {φ : Formula τ Γ Δ} (h : Positive_m φ) : ACA0.arith_m φ := by
  induction h with
  | bounded h => exact h.arith
  | conj _ _ ih jh | disj _ _ ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih, jh⟩
  | ex _ ih => exact ih
  | all _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨rfl, ih⟩

theorem sigma_positive_m {Γ Δ : SortContext τ} {φ : Formula τ Γ Δ} : Sigma1_m φ → Positive_m φ
  | .bounded h => .bounded h
  | .ex h => .ex (sigma_positive_m h)

theorem Positive_m.subst_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    Positive_m (φ.substituteMapped b f) := by
  induction h generalizing A B with
  | bounded h => exact .bounded (h.subst_m _ _)
  | conj _ _ ih jh => exact .conj (ih _ _) (jh _ _)
  | disj _ _ ih jh => exact .disj (ih _ _) (jh _ _)
  | ex _ ih => exact .ex (ih _ _)
  | all t _ ih => rw [all_sub_m]; exact .all _ (ih _ _)

theorem Positive_m.rename_free_m {φ : OpenFormula τ Δ} (h : Positive_m φ) (r : VariableRenaming Δ B) :
    Positive_m (φ.renameFree r) := by
  change Positive_m (φ.renameMapped VariableRenaming.id r)
  rw [Formula.renameMapped_eq_substituteMapped]
  exact h.subst_m _ _

theorem Positive_m.exists_free_m {φ : Formula τ Γ (N :: Δ)} (h : Positive_m φ) :
    Positive_m (φ.existsFreeTop N) := .ex (h.subst_m _ _)

end YesMetaZFC.Logic.Arithmetic.RCA0
