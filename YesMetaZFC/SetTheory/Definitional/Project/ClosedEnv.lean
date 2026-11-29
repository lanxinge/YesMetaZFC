import YesMetaZFC.SetTheory.Definitional.Project

/-! # 自由闭合原公式只依赖绑定赋值 -/

namespace YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

theorem term_closed_env_l {n} (t : Term n) (ht : t.freeSupport = []) {ρ η : Env M n}
    (he : ρ.bound = η.bound) : t.eval ρ = t.eval η := by
  cases t with
  | bound i => exact congrFun he i
  | free i => cases ht

theorem Formula.closed_env_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) {ρ η : Env M n}
    (he : ρ.bound = η.bound) : Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum => simp only [Formula.satisfies_falsum_iff]
  case truth => simp only [Formula.satisfies_truth_iff]
  case mem x y => simp only [Formula.satisfies_mem_iff, term_closed_env_l x hφ.1 he, term_closed_env_l y hφ.2 he]
  case atom s _ a =>
    have ha : a.eval ρ = a.eval η := funext fun i => term_closed_env_l (a.get i) (hφ i) he
    cases s <;> simp only [Formula.satisfies, Definitional.Semantics.satisfies, Semantics.interpretation, ha]
  case neg φ ih => simpa only [Formula.satisfies_neg_iff] using not_congr (ih hφ he)
  case conj φ ψ ih jh => simpa only [Formula.satisfies_conj_iff] using and_congr (ih hφ.1 he) (jh hφ.2 he)
  case disj φ ψ ih jh => simpa only [Formula.satisfies_disj_iff] using or_congr (ih hφ.1 he) (jh hφ.2 he)
  case imp φ ψ ih jh => simpa only [Formula.satisfies_imp_iff] using imp_congr (ih hφ.1 he) (jh hφ.2 he)
  case iff φ ψ ih jh => simpa only [Formula.satisfies_iff_iff] using iff_congr (ih hφ.1 he) (jh hφ.2 he)
  case forallE φ ih =>
    simp only [Formula.satisfies_forall_iff]
    exact forall_congr' fun x => ih hφ (funext (Fin.cases rfl (congrFun he)))
  case existsE φ ih =>
    simp only [Formula.satisfies_exists_iff]
    exact exists_congr fun x => ih hφ (funext (Fin.cases rfl (congrFun he)))

/-- 闭公式的两次代入只需逐项参数相同，不要求外围赋值的维数相同。 -/
theorem Formula.bind_congr_l {n a b} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M a) (η : Env M b) (s : Fin n → Term a) (t : Fin n → Term b)
    (same : ∀ i, (s i).eval ρ = (t i).eval η) :
    Formula.satisfies ρ (φ.bind s) ↔ Formula.satisfies η (φ.bind t) :=
  (Formula.satisfies_bind ρ s φ).trans
    ((Formula.closed_env_l φ hφ (funext same)).trans (Formula.satisfies_bind η t φ).symm)

/-- 已闭公式代入实际坐标后，自由赋值可取任一指定模型元素。 -/
theorem Formula.satisfies_bind_closed_l {n d} (φ : {body : Formula 1 n // body.FreeClosed})
    (ρ : Env M d) (x : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (φ.val.bind v) ↔
      Formula.satisfies ⟨fun i => (v i).eval ρ, fun _ => x.eval ρ⟩ φ.val :=
  (Formula.satisfies_bind ρ v φ.val).trans (Formula.closed_env_l φ.val φ.property rfl)


/-- 闭句可在任意绑定深度下使用，其真值与外围赋值无关。 -/
theorem Formula.satisfies_sentence_l {d} (φ : {body : Formula 1 0 // body.FreeClosed}) (ρ : Env M d) :
    Formula.satisfies ρ (φ.val.rename Fin.elim0) ↔ ∀ η : Env M 0, Formula.satisfies η φ.val := by
  rw [Formula.satisfies_rename]
  exact ⟨fun h η => (Formula.closed_env_l φ.val φ.property (funext (fun i => i.elim0))).mp h, fun h => h _⟩

end YesMetaZFC.SetTheory.Definitional.Project
