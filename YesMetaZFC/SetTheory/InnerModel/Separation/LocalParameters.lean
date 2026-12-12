import YesMetaZFC.SetTheory.InnerModel.Separation.Definable

/-! # Rudimentary 闭集中的局部定义集

在传递界上构造真值表，再取给定参数的纤维。闭集只需包含界和实际参数，
因此也可以取为嵌入的值域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rt_definable_params_l (k : M.Models KP) {C U : M.Domain} (cl : Rd_closed_d C)
    (uC : M.mem U C) (tr : M.TransitiveSet U) (d : {x // M.mem x U}) (dC : M.mem d.val C)
    {n} (φ : UnarySchema n) (ρ : Env (rt_model_l U ⟨d⟩) n) (par : ∀ i, M.mem (ρ.bound i).val C) :
    ∃ T, M.mem T C ∧ ∀ x, M.mem x T ↔ ∃ hx : M.mem x U, φ.denote ρ ⟨x,hx⟩ := by
  let e : Rt_env U n := Fin.lastCases d (fun i => ρ.bound i)
  have read i : e i.castSucc = ρ.bound i := Fin.lastCases_castSucc i
  have last : e (Fin.last n) = d := Fin.lastCases_last
  have inside i : M.mem (e i).val C :=
    Fin.lastCases (by rw [last]; exact dC) (fun j => by rw [read]; exact par j) i
  obtain_dep ⟨T,tC,ht⟩ := rt_formula_l k cl uC tr ⟨d⟩ φ.code.erase φ.code.closed Fin.castSucc
  obtain_dep ⟨q,qC,hq⟩ := rt_tuple_closed_l k cl (fun i => (e i).val) inside
  obtain_dep ⟨R,rC,hr⟩ := cl.exists_l k .fiber tC qC qC
  refine ⟨R,rC,fun x => ((ht.fiber_l k e hq).mp hr x).trans ?_⟩
  apply exists_congr
  intro hx
  apply (Definitional.ClosedFormula.denote_iff φ.code _).symm.trans
  apply Iff.of_eq
  apply congrArg (Definitional.ClosedFormula.denote (M := rt_model_l U ⟨d⟩) φ.code)
  exact funext (Fin.cases rfl read)

end YesMetaZFC.SetTheory.InnerModel
