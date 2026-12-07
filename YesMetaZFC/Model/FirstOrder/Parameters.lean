import YesMetaZFC.Model.FirstOrder.SubstitutionSemantics
import YesMetaZFC.Tactic.ObtainDep

/-! # 有限自由参数的合并与重命名 -/
namespace YesMetaZFC.Logic.FirstOrder.Env
set_option autoImplicit false
universe u v w x
variable {σ : Signature.{u,v,w}} {M : Structure.{u,v,w,x} σ} {P Q : SortContext σ}

/-- 两个有限赋值可以在一个共同上下文中同时命名。 -/
theorem merge_m {P : SortContext σ} (η : Env M [] P) (ν : Env M [] Q) :
    ∃ (R : SortContext σ) (a : Env M [] R) (i : VariableRenaming P R) (j : VariableRenaming Q R),
      (∀ {s} (v : Variable P s), a.freeVal (i v) = η.freeVal v) ∧
      (∀ {s} (v : Variable Q s), a.freeVal (j v) = ν.freeVal v) := by
  induction P with
  | nil => exact_pack ⟨Q, ν, VariableRenaming.empty, VariableRenaming.id, (fun v => nomatch v), fun _ => rfl⟩
  | cons s P ih =>
    let η' : Env M [] P := ⟨η.boundVal, fun v => η.freeVal (.there v)⟩
    obtain_dep ⟨R, a, i, j, hi, hj⟩ := ih η'
    refine_pack ⟨s :: R, a.pushFree (η.freeVal .here), VariableRenaming.lift i, fun v => .there (j v), ?_, fun v => hj v⟩
    intro t v; cases v with | here => rfl | there v => exact hi v

variable (r : VariableRenaming P Q) (η : Env M [] P) (ν : Env M [] Q)
  (h : ∀ {s} (v : Variable P s), ν.freeVal (r v) = η.freeVal v)

include h

theorem term_rename_m {s} (t : OpenTerm σ P s) : (t.renameFree r).eval ν = t.eval η := by
  change (t.rename (.map VariableRenaming.id r)).eval ν = _
  rw [Term.eval_rename]
  exact congrArg (fun a => t.eval a) (Env.ext (fun v => nomatch v) h)

theorem predicate_rename_m {s} (φ : OpenFormula σ (s :: P)) (n : M.Carrier s) :
    (φ.renameFree (VariableRenaming.lift r)).satisfies (ν.pushFree n) ↔ φ.satisfies (η.pushFree n) := by
  rw [Formula.renameFree, Formula.satisfies_rename]
  apply Iff.of_eq
  apply congrArg (fun a => φ.satisfies a)
  apply Env.ext
  · intro t v; cases v
  · intro t v; cases v with | here => rfl | there v => exact h v

end YesMetaZFC.Logic.FirstOrder.Env
