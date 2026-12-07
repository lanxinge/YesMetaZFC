import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! # 纯成员公式的阶段提升与环境一致性

仅扩大允许定义原子的阶段号，公式自身保持纯成员语法。
-/
namespace YesMetaZFC.SetTheory.Definitional.Project
universe u

/-- 只提高可用定义原子的层号；原公式仍逐字只有纯成员语言。 -/
noncomputable def pure_raise_m : {n : Nat} → Formula 0 n → Formula 1 n
  | _, .truth => .truth
  | _, .falsum => .falsum
  | _, .mem x y => .mem x y
  | _, .atom _ h _ => False.elim (Nat.not_lt_zero _ h)
  | _, .neg φ => .neg (pure_raise_m φ)
  | _, .conj φ ψ => .conj (pure_raise_m φ) (pure_raise_m ψ)
  | _, .disj φ ψ => .disj (pure_raise_m φ) (pure_raise_m ψ)
  | _, .imp φ ψ => .imp (pure_raise_m φ) (pure_raise_m ψ)
  | _, .iff φ ψ => .iff (pure_raise_m φ) (pure_raise_m ψ)
  | _, .forallE φ => .forallE (pure_raise_m φ)
  | _, .existsE φ => .existsE (pure_raise_m φ)

theorem pure_raise_closed_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed) : (pure_raise_m φ).FreeClosed := by
  induction φ <;> simp only [pure_raise_m, Definitional.Formula.FreeClosed] at hφ ⊢
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih => exact ih hφ
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh => exact ⟨ih hφ.1, jh hφ.2⟩
  case forallE φ ih | existsE φ ih => exact ih hφ
  all_goals assumption

theorem pure_raise_sat_l {M : Structure.{u}} {n : Nat} (φ : Formula 0 n) (ρ : Env M n) :
    Formula.satisfies ρ (pure_raise_m φ) ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  induction φ <;> simp only [pure_raise_m, Formula.satisfies, Definitional.Semantics.satisfies]
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih => exact not_congr (ih ρ)
  case conj φ ψ ih jh => exact and_congr (ih ρ) (jh ρ)
  case disj φ ψ ih jh => exact or_congr (ih ρ) (jh ρ)
  case imp φ ψ ih jh => exact imp_congr (ih ρ) (jh ρ)
  case iff φ ψ ih jh => exact iff_congr (ih ρ) (jh ρ)
  case forallE φ ih => exact forall_congr' (fun x => ih (ρ.push x))
  case existsE φ ih => exact exists_congr (fun x => ih (ρ.push x))
  all_goals rfl

theorem pure_closed_env_l {M : Structure.{u}} {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    {ρ η : Env M n} (he : ρ.bound = η.bound) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation η φ :=
  (pure_raise_sat_l φ ρ).symm.trans
    ((Formula.closed_env_l _ (pure_raise_closed_l φ hφ) he).trans (pure_raise_sat_l φ η))

end YesMetaZFC.SetTheory.Definitional.Project
