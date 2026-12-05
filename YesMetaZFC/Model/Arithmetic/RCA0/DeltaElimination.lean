import YesMetaZFC.Model.Arithmetic.RCA0.DeltaParameters

/-! # Δ₁ 集参数下的正反公式翻译

有界公式同时得到真、假两种正存在表示。成员原子使用实际集合的两个定义，
有界全称保留为有界全称；其反面只需一个失败索引。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {M : Structure.{0,0,0,u} σ} {C F : (num_l M → Prop) → Prop} {hC : Nonempty {X // C X}} {hF : Nonempty {X // F X}}
local notation "B" => Z2.set_structure_l M C hC
local notation "A" => Z2.set_structure_l M F hF
variable {P Γ Δ : SortContext τ} {b : Params_m Γ P} {f : Params_m Δ P}

private def Pos (R : Env A Γ Δ → Prop) (b : Params_m Γ P) (f : Params_m Δ P) : Prop :=
  ∃ p : OpenFormula τ P, Positive_m p ∧ ∀ (η : Env A Γ Δ) (ν : Env B [] P), Env_d η ν b f → (p.satisfies ν ↔ R η)

private abbrev Both (R : Env A Γ Δ → Prop) (b : Params_m Γ P) (f : Params_m Δ P) :=
  Pos (hC := hC) (hF := hF) R b f ∧ Pos (hC := hC) (hF := hF) (fun η => ¬ R η) b f

variable {R T : Env (Z2.set_structure_l M F hF) Γ Δ → Prop}

private theorem congr_m (a : Pos (hC := hC) (hF := hF) R b f) (e : ∀ η, R η ↔ T η) : Pos (hC := hC) (hF := hF) T b f := by
  obtain ⟨p, hp, ep⟩ := a
  exact ⟨p, hp, fun η ν h => (ep η ν h).trans (e η)⟩

private theorem and_m (a : Pos (hC := hC) (hF := hF) R b f) (c : Pos (hC := hC) (hF := hF) T b f) :
    Pos (hC := hC) (hF := hF) (fun η => R η ∧ T η) b f := by
  obtain ⟨p, hp, ep⟩ := a; obtain ⟨q, hq, eq⟩ := c
  exact ⟨.conj p q, .conj hp hq, fun η ν h => and_congr (ep η ν h) (eq η ν h)⟩

private theorem or_m (a : Pos (hC := hC) (hF := hF) R b f) (c : Pos (hC := hC) (hF := hF) T b f) :
    Pos (hC := hC) (hF := hF) (fun η => R η ∨ T η) b f := by
  obtain ⟨p, hp, ep⟩ := a; obtain ⟨q, hq, eq⟩ := c
  exact ⟨.disj p q, .disj hp hq, fun η ν h => or_congr (ep η ν h) (eq η ν h)⟩

private theorem atom_m (p : OpenFormula τ P) (hp : Bounded_m p)
    (e : ∀ (η : Env A Γ Δ) (ν : Env B [] P), Env_d η ν b f → (p.satisfies ν ↔ R η)) : Both (hC := hC) (hF := hF) R b f :=
  ⟨⟨p, .bounded hp, e⟩, ⟨.neg p, .bounded (.neg hp), fun η ν h => not_congr (e η ν h)⟩⟩

private theorem ex_m {U : Env A (N :: Γ) Δ → Prop} (a : Pos (hC := hC) (hF := hF) U (lift_m b) (wk_m f)) :
    Pos (hC := hC) (hF := hF) (fun η => ∃ n : num_l M, U (η.pushBound (show (A).Carrier N from n))) b f := by
  obtain ⟨p, hp, ep⟩ := a
  exact ⟨p.existsFreeTop N, hp.exists_free_m, fun η ν h =>
    (Formula.satisfies_existsFreeTop ν p).trans (exists_congr (fun n => ep _ _ (bound_m h n)))⟩

private theorem all_bound_m (t : Term τ Γ Δ N) {U : Env A (N :: Γ) Δ → Prop}
    (a : Pos (hC := hC) (hF := hF) U (lift_m b) (wk_m f)) :
    Pos (hC := hC) (hF := hF) (fun η => ∀ n : num_l M, Z2.lt_l (ℳ := A) n (t.eval η) → U (η.pushBound (show (A).Carrier N from n))) b f := by
  obtain ⟨p, hp, ep⟩ := a
  refine ⟨all_lt_m (term_m b f t) p.abstractFreeTop, .all _ (hp.subst_m _ _), fun η ν h => ?_⟩
  rw [Internal.all_m, show (term_m b f t).eval ν = t.eval η from term_holds_m h t]
  exact forall_congr' (fun n => imp_congr Iff.rfl ((Formula.satisfies_abstractFreeTop ν n p).trans (ep _ _ (bound_m h n))))

private theorem ex_bound_m (t : Term τ Γ Δ N) {U : Env A (N :: Γ) Δ → Prop}
    (a : Pos (hC := hC) (hF := hF) U (lift_m b) (wk_m f)) :
    Pos (hC := hC) (hF := hF) (fun η => ∃ n : num_l M, Z2.lt_l (ℳ := A) n (t.eval η) ∧ U (η.pushBound (show (A).Carrier N from n))) b f := by
  obtain ⟨p, hp, ep⟩ := a
  refine ⟨ex_lt_m (term_m b f t) p.abstractFreeTop, .ex (.conj (.bounded (.lt _ _)) (hp.subst_m _ _)), fun η ν h => ?_⟩
  rw [Internal.ex_m, show (term_m b f t).eval ν = t.eval η from term_holds_m h t]
  exact exists_congr (fun n => and_congr Iff.rfl ((Formula.satisfies_abstractFreeTop ν n p).trans (ep _ _ (bound_m h n))))

private theorem bounded_m {φ : Formula τ Γ Δ} (hφ : Bounded_m φ) (b : Params_m Γ P) (f : Params_m Δ P) :
    Both (hC := hC) (hF := hF) (fun η : Env A Γ Δ => φ.satisfies η) b f := by
  classical
  induction hφ generalizing P with
  | falsum => exact atom_m .falsum .falsum (fun _ _ _ => Iff.rfl)
  | truth => exact atom_m .truth .truth (fun _ _ _ => Iff.rfl)
  | eq t s =>
    apply atom_m (.equal (term_m b f t) (term_m b f s)) (.eq _ _)
    intro η ν e
    exact Iff.of_eq (congr (congrArg Eq (term_holds_m e t)) (term_holds_m e s))
  | le t s =>
    apply atom_m (Logic.Arithmetic.Z2.le_m (term_m b f t) (term_m b f s)) (.le _ _)
    intro η ν e
    simp only [Z2.le_sat_m, show (term_m b f t).eval ν = t.eval η from term_holds_m e t,
      show (term_m b f s).eval ν = s.eval η from term_holds_m e s] <;> rfl
  | lt t s =>
    apply atom_m (Logic.Arithmetic.Z2.lt_m (term_m b f t) (term_m b f s)) (.lt _ _)
    intro η ν e
    simp only [Z2.lt_sat_m, show (term_m b f t).eval ν = t.eval η from term_holds_m e t,
      show (term_m b f s).eval ν = s.eval η from term_holds_m e s] <;> rfl
  | mem t X =>
    let c := term_m b f X
    let z := term_m b f t
    refine ⟨⟨c.pos.instantiateFreeTop z, c.pos_m.subst_m _ _, fun η ν e => ?_⟩,
      ⟨c.neg.instantiateFreeTop z, c.neg_m.subst_m _ _, fun η ν e => ?_⟩⟩
    · rw [Formula.satisfies_instantiateFreeTop, show z.eval ν = t.eval η from term_holds_m e t]
      exact (term_holds_m e X (t.eval η)).1
    · rw [Formula.satisfies_instantiateFreeTop, show z.eval ν = t.eval η from term_holds_m e t]
      exact (term_holds_m e X (t.eval η)).2
  | neg _ ih =>
    obtain ⟨a, na⟩ := ih b f
    exact ⟨na, congr_m a (fun _ => Classical.not_not.symm)⟩
  | conj _ _ ih jh =>
    obtain ⟨a, na⟩ := ih b f; obtain ⟨c, nc⟩ := jh b f
    exact ⟨and_m a c, congr_m (or_m na nc) (fun _ => Classical.not_and_iff_not_or_not.symm)⟩
  | disj _ _ ih jh =>
    obtain ⟨a, na⟩ := ih b f; obtain ⟨c, nc⟩ := jh b f
    exact ⟨or_m a c, congr_m (and_m na nc) (fun _ => not_or.symm)⟩
  | @imp _ _ p q _ _ ih jh =>
    obtain ⟨a, na⟩ := ih b f; obtain ⟨c, nc⟩ := jh b f
    exact ⟨congr_m (or_m na c) (fun η => by by_cases h : p.satisfies η <;> simp [Formula.satisfies, h]),
      congr_m (and_m a nc) (fun _ => Classical.not_imp.symm)⟩
  | @iff _ _ p q _ _ ih jh =>
    obtain ⟨a, na⟩ := ih b f; obtain ⟨c, nc⟩ := jh b f
    exact ⟨congr_m (or_m (and_m a c) (and_m na nc)) (fun η => by by_cases h : p.satisfies η <;> simp [Formula.satisfies, h]),
      congr_m (or_m (and_m a nc) (and_m na c)) (fun η => by by_cases h : p.satisfies η <;> simp [Formula.satisfies, h])⟩
  | all t _ ih =>
    obtain ⟨a, na⟩ := ih (lift_m b) (wk_m f)
    refine ⟨congr_m (all_bound_m t a) (fun η => (Internal.all_m η t _).symm),
      congr_m (ex_bound_m t na) (fun η => ?_)⟩
    refine Iff.trans ?_ (not_congr (Internal.all_m η t _)).symm
    refine Iff.trans ?_ Classical.not_forall.symm
    exact exists_congr (fun _ => Classical.not_imp.symm)
  | ex t _ ih =>
    obtain ⟨a, na⟩ := ih (lift_m b) (wk_m f)
    refine ⟨congr_m (ex_bound_m t a) (fun η => (Internal.ex_m η t _).symm),
      congr_m (all_bound_m t na) (fun η => ?_)⟩
    refine Iff.trans ?_ (not_congr (Internal.ex_m η t _)).symm
    simp only [not_exists, not_and] <;> rfl

/-- Σ⁰₁ 取真定义，Π⁰₁ 取假定义，两者都能用旧集域中的一个正存在公式表示。 -/
theorem prefix_m {q : Bool} {φ : Formula τ Γ Δ} (hφ : Prefix_m q φ) (b : Params_m Γ P) (f : Params_m Δ P) :
    ∃ p : OpenFormula τ P, Positive_m p ∧ ∀ (η : Env A Γ Δ) (ν : Env B [] P),
      Env_d η ν b f → (p.satisfies ν ↔ if q then φ.satisfies η else ¬φ.satisfies η) := by
  change Pos (hC := hC) (hF := hF) _ b f
  induction hφ generalizing P with
  | @bounded _ _ q _ h => cases q with | true => exact (bounded_m h b f).1 | false => exact (bounded_m h b f).2
  | ex _ ih => exact ex_m (ih (lift_m b) (wk_m f))
  | all _ ih =>
    apply congr_m (ex_m (ih (lift_m b) (wk_m f)))
    intro η
    simp only [Bool.false_eq_true, ite_false, Formula.satisfies, Classical.not_forall] <;> rfl

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
