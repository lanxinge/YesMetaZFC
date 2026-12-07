import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SimultaneousHomogeneity
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! # 从一条内部公式生成全部实际着色 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

theorem mh_defined_colors_l (z : M.Models ZF) {J S P : M.Domain} (power : M.IsPowerSetOf P S)
    {n : Nat} (φ : BinarySchema n) (σ : Env M n) :
    ∃ F, Fn0_d J P F ∧ ∀ j C, Rd_entry_d j C F ↔ M.mem j J ∧
      ∀ s, M.mem s C ↔ M.mem s S ∧ φ.denote σ j s := by
  let I := kp_pair_l (ZF.modelsKP z)
  let a : Fin (n+2) → Term (n+1+2+1) := Fin.cases .newest (Fin.cases (.bound 2) (fun i => .bound i.succ.succ.succ.succ))
  let ψ : BinarySchema (n+1) := {
    code := closedₛ[⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_bind_iff_of_closed a
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) _).mpr φ.code.closed⟩⟩] .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 3)) (φ.code.erase.bind a))) }
  have read j C : ψ.denote (σ.push S) j C ↔ ∀ s, M.mem s C ↔ M.mem s S ∧ φ.denote σ j s := by
    simp only [ψ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_mem_iff]
    apply forall_congr'
    intro s
    have tr : Formula.satisfies ((((σ.push S).push j).push C).push s) (φ.code.erase.bind a) ↔
        Formula.satisfies ((σ.push j).push s) φ.code.erase :=
      (Formula.satisfies_bind (((σ.push S).push j).push C |>.push s) a φ.code.erase).trans
        (Formula.closed_env_l φ.code.erase φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
    exact iff_congr Iff.rfl (and_congr Iff.rfl tr)
  obtain_dep ⟨F,ff,spec⟩ := ZF.exists_setFunctionFromTo_of_denote z I ψ (σ.push S) (source := J) (target := P)
    (fun j _ => by
      let χ : UnarySchema (n+1) := ⟨φ.code⟩
      obtain ⟨C,sep⟩ := ZF.separation_exists_d z χ (σ.push j) S
      exact ⟨C,(read j C).mpr sep⟩)
    (fun j _ C D hC hD => z.1.eq_of_same_members C D
      (fun s => ((read j C).mp hC s).trans (((read j D).mp hD s).symm)))
    (fun j C _ hc => (power C).mpr (fun s hs => (((read j C).mp hc s).mp hs).1))
  exact ⟨F,fn0_of_function_l (ZF.modelsKP z) ff,fun j C => (spec j C).trans (and_congr_right fun _ => read j C)⟩

end YesMetaZFC.SetTheory.LargeCardinal
