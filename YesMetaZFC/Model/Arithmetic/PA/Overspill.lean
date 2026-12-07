import YesMetaZFC.Model.Arithmetic.PA.Minimum
import YesMetaZFC.Model.Arithmetic.Numeral
import YesMetaZFC.Model.Nonstandard.CutSpill

/-! # PA 任意真截面上的强溢流与欠留 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
open Nonstandard Nonstandard.Cut
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}

private theorem insert_sat_m {Δ : SortContext signature_m}
    (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ) (a x : num_l A) :
    (φ.renameFree (VariableRenaming.lift (VariableRenaming.weaken sort_m.num))).satisfies
      ((ρ.pushFree a).pushFree x) ↔ φ.satisfies (ρ.pushFree x) := by
  unfold Formula.renameFree
  rw [Formula.satisfies_rename]
  apply Iff.of_eq
  apply congrArg (fun η => φ.satisfies η)
  apply Env.ext
  · intro s v; cases v
  · intro s v; cases v <;> rfl

private theorem min_above_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ)
    (a : num_l A) : Min_d lt_l (fun x => lt_l a x ∧ φ.satisfies (ρ.pushFree x)) := by
  let ψ : Formula signature_m [] (.num :: .num :: Δ) :=
    .conj (lt_m (.fvar (.there .here)) (.fvar .here))
      (φ.renameFree (VariableRenaming.lift (VariableRenaming.weaken sort_m.num)))
  refine Min_d.congr_l (minimum_m h ψ (ρ.pushFree a)) (fun x => ?_)
  simp only [ψ, Formula.satisfies, lt_sat_m, Term.eval, insert_sat_m]
  rfl

private theorem min_stop_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ)
    (b : num_l A) : Min_d lt_l (fun a => ∀ x, lt_l a x → lt_l x b → ¬ φ.satisfies (ρ.pushFree x)) := by
  -- 自由变量依次是见证、候选极小点和上界，其余参数来自 ρ。
  let ι : VariableRenaming Δ (.num :: Δ) := VariableRenaming.weaken sort_m.num
  let ψ := φ.renameFree (VariableRenaming.lift ι)
  let χ : Formula signature_m [] (.num :: .num :: .num :: Δ) :=
    .imp (lt_m (.fvar (.there .here)) (.fvar .here))
      (.imp (lt_m (.fvar .here) (.fvar (.there (.there .here))))
        (.neg (ψ.renameFree (VariableRenaming.lift (VariableRenaming.weaken sort_m.num)))))
  refine Min_d.congr_l (minimum_m h (χ.forallFreeTop sort_m.num) (ρ.pushFree b)) (fun a => ?_)
  simp only [Formula.satisfies_forallFreeTop, χ, Formula.satisfies, lt_sat_m, Term.eval,
    insert_sat_m, ψ, ι]
  rfl

/-- 任意外部真截面上的共尾性与共初性等价，公式参数遍历整个数域。 -/
theorem cut_spill_iff_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {I : num_l A → Prop} (down : ∀ ⦃a b⦄, lt_l a b → I b → I a)
    (zero : I (zero_l A)) (succ : ∀ a, I a → I (succ_l a)) (proper : ∃ b, ¬ I b)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ) :
    Cof_d lt_l I (fun a => φ.satisfies (ρ.pushFree a)) ↔
      Coi_d lt_l I (fun a => φ.satisfies (ρ.pushFree a)) := by
  have cross ⦃a b⦄ (ha : I a) (hb : ¬ I b) : lt_l a b :=
    (le_cases_m (PA.qf_models_m h) (le_of_not_lt_m (PA.delta_models_m h) (fun gt => hb (down gt ha)))).resolve_left
      (fun e => hb (e ▸ ha))
  have prev (b : num_l A) (hb : ¬ I b) : ∃ a, ¬ I a ∧ lt_l a b := by
    rcases Q.predecessor_m (q_models_m h) b with e | ⟨a, rfl⟩
    · exact (hb (e.symm ▸ zero)).elim
    · exact ⟨a, fun ha => hb (succ a ha), (lt_succ_m (PA.qf_models_m h)).mpr (le_refl_m (PA.q_models_m h) a)⟩
  exact ⟨Cut.overspill_l cross down prev (fun b _ => min_stop_m h φ ρ b),
    Cut.underspill_l cross proper (fun a _ => min_above_m h φ ρ a)⟩

/-- 外部有限数码组成上述真截面的标准实例。 -/
theorem std_spill_iff_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (proper : ∃ b : num_l A, ¬ Numeral.Std_d b)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ) :
    Cof_d lt_l Numeral.Std_d (fun a => φ.satisfies (ρ.pushFree a)) ↔
      Coi_d lt_l Numeral.Std_d (fun a => φ.satisfies (ρ.pushFree a)) := by
  refine cut_spill_iff_m h (I := Numeral.Std_d) ?_ ⟨0, rfl⟩ ?_ proper φ ρ
  · rintro a _ hab ⟨k, rfl⟩
    obtain ⟨j, e⟩ := (Numeral.lt_value_m h k).mp hab
    exact ⟨j.val, e⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k+1, rfl⟩

/-- 全部标准数满足公式时，公式在一个延入非标准侧的初段上处处成立。 -/
theorem std_overspill_initial_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (proper : ∃ b : num_l A, ¬ Numeral.Std_d b)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ)
    (hs : ∀ k, φ.satisfies (ρ.pushFree (Numeral.value_l k))) :
    ∃ b : num_l A, ¬ Numeral.Std_d b ∧ ∀ a, lt_l a b → φ.satisfies (ρ.pushFree a) :=
  Cut.initial_l (std_spill_iff_m h proper (.neg φ) ρ).mpr
    ⟨zero_l A, 0, rfl⟩ (fun _ ⟨k, e⟩ => e.symm ▸ hs k)

/-- 全部非标准数满足公式时，公式已在某个标准数之上的整段成立。 -/
theorem std_underspill_final_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (proper : ∃ b : num_l A, ¬ Numeral.Std_d b)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ)
    (hs : ∀ b : num_l A, ¬ Numeral.Std_d b → φ.satisfies (ρ.pushFree b)) :
    ∃ a : num_l A, Numeral.Std_d a ∧ ∀ b, lt_l a b → φ.satisfies (ρ.pushFree b) :=
  Cut.final_l (std_spill_iff_m h proper (.neg φ) ρ).mp proper hs

/-- 全部标准数满足公式时，强溢流给出非标准见证。 -/
theorem overspill_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (hn : ∃ a : num_l A, ∀ k, a ≠ Numeral.value_l k)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ)
    (hs : ∀ k, φ.satisfies (ρ.pushFree (Numeral.value_l k))) :
    ∃ a : num_l A, (∀ k, a ≠ Numeral.value_l k) ∧ φ.satisfies (ρ.pushFree a) := by
  obtain ⟨b, hb⟩ := hn
  have nb : ¬ Numeral.Std_d b := fun ⟨k, e⟩ => hb k e
  have cof : Cof_d lt_l Numeral.Std_d (fun a => φ.satisfies (ρ.pushFree a)) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨Numeral.value_l (k+1), ⟨k+1, rfl⟩, (Numeral.lt_m h k (k+1)).mpr (Nat.lt_succ_self k), hs _⟩
  obtain_dep ⟨a, ha, _, hp⟩ := (std_spill_iff_m h ⟨b, nb⟩ φ ρ).mp cof b nb
  exact ⟨a, fun k e => ha ⟨k, e⟩, hp⟩

end YesMetaZFC.Model.Arithmetic.PA
