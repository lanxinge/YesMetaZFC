import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaForm

/-! # 实参列上的一级真值关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {c X B R : M.Domain}

variable {I : kpair_convention_l.Interpretation M} (model : Spred_d I c X B R)
local_alias "N" => smdl_structure_l I (R := R) model.1.2.1
variable {n : Nat} {φ : Formula 1 n}

/-- 在载体的实际对象上解释一个公式。赋值仍属于带谓词的结构。 -/
def Rs_sat_d (φ : Formula 1 n) (v : Fin n → M.Domain) : Prop :=
  ∃ ρ : Env N n, (∀ i, (ρ.bound i).val = v i) ∧ Formula.satisfies ρ φ

theoremₛ rs_sat_iff_l (cl : φ.FreeClosed) (ρ : Env N n) :
    Rs_sat_d model φ (fun i => (ρ.bound i).val) ↔ Formula.satisfies ρ φ := by
  refine ⟨?_,fun h => ⟨ρ,fun _ => rfl,h⟩⟩
  rintro ⟨η,eq,h⟩
  exact (Formula.closed_env_l φ cl (funext fun i => Subtype.ext (eq i))).mp h

/-- 释放全部实参，不需要在模型外挑一个额外参数。 -/
theoremₛ rs_sat_def_l (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed) :
    Rs_def_d model (Rs_sat_d model φ) := by
  haveₛ⟨x,xx⟩ := model.1.2.1
  let η : Env N 0 := ⟨Fin.elim0,fun _ => ⟨x,xx⟩⟩
  let inc : Fin n → Fin (0+n) := fun i => ⟨i.val,by omega⟩
  refine ⟨0,η,φ.rename inc,pr.bind_l (fun i => .bound (inc i)),
    (Definitional.Formula.freeClosed_rename inc φ).mpr cl,fun v => ?_⟩
  rw [Formula.satisfies_rename]
  let ρ : Env N n := ⟨v,η.free⟩
  exact (Formula.closed_env_l φ cl (ρ := Env.reindex (rt_push_d η n v) inc) (η := ρ)
    (funext fun i => rt_push_new_l η v i)).trans (rs_sat_iff_l model cl ρ).symm

end YesMetaZFC.SetTheory.InnerModel
