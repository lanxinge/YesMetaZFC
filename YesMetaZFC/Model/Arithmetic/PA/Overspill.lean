import YesMetaZFC.Model.Arithmetic.PA.Minimum
import YesMetaZFC.Model.Arithmetic.Numeral

/-! # 非标准 PA 模型中带参数公式的溢出 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}

/-- 若有最小反例，它必为非标准数；其前驱仍非标准且满足原公式。 -/
theorem overspill_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (hn : ∃ a : num_l A, ∀ k, a ≠ Numeral.value_l k)
    {Δ : SortContext signature_m} (φ : Formula signature_m [] (.num :: Δ)) (ρ : Env A [] Δ)
    (hs : ∀ k, φ.satisfies (ρ.pushFree (Numeral.value_l k))) :
    ∃ a : num_l A, (∀ k, a ≠ Numeral.value_l k) ∧ φ.satisfies (ρ.pushFree a) := by
  classical
  by_cases e : ∃ a : num_l A, ¬ φ.satisfies (ρ.pushFree a)
  · obtain ⟨a, ha, hmin⟩ := minimum_m h (.neg φ) ρ e
    have n (k : Nat) : a ≠ Numeral.value_l k := fun e => ha (e.symm ▸ hs k)
    rcases Q.predecessor_m (q_models_m h) a with e | ⟨b, rfl⟩
    · exact (n 0 e).elim
    · exact ⟨b, fun k e => n (k + 1) (congrArg succ_l e),
        Classical.byContradiction (hmin b ((lt_succ_m h).mpr (le_refl_m h b)))⟩
  · obtain ⟨a, ha⟩ := hn
    exact ⟨a, ha, Classical.byContradiction (fun t => e ⟨a, t⟩)⟩

end YesMetaZFC.Model.Arithmetic.PA
