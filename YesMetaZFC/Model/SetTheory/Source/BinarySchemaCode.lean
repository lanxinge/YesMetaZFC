import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! # 二元原公式与实际程序的两个更新槽位 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 良基背景中的任意实际二元程序，由同一组有限参数给出原模式的两个实参。 -/
theoremₛ sbin_schema_l (wf : WellFounded M.mem) {ω c X R E F n r i j f}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (ext : Rf_ext_d I X R)
    (space : M.IsFunctionSpace I E ω X) (program : Sfm_d I ω n F) (hr : M.mem r n)
    (hi : M.mem i ω) (hj : M.mem j ω) (hf : M.mem f E) :
    ∃ (m : Nat) (ψ : BinarySchema m) (ρ : Env (smdl_structure_l I (R := R) src.2.1) m),
      ∀ x y, Sbin_d I X R E F n r i j f x.val y.val ↔ ψ.denote ρ x y := by
  classical
  let L := smdl_structure_l I (R := R) src.2.1
  obtain_dep ⟨m,v,φ,_,vw,closed,read⟩ := sfm_decompile_l Z wf hw program hr
  have fn := (space f).mp hf
  obtain_dep ⟨a,values⟩ := Classical.axiomOfChoice (fun k : Fin m => fn.2.2 (v k) (vw k))
  obtain_dep ⟨b,bX⟩ := src.2.1
  let ρ : Env L m := ⟨fun k => ⟨a k,(values k).1⟩,fun _ => ⟨b,bX⟩⟩
  let s (k : Fin m) : Term (m+2) := if v k = j then .newest else if v k = i then .bound 1 else .bound k.succ.succ
  have cs k : (s k).freeSupport = [] := by
    change (if v k = j then (Term.newest : Term (m+2)) else if v k = i then .bound 1 else .bound k.succ.succ).freeSupport = []
    by_cases ej : v k = j
    · rw [ite_eq_left ej]; rfl
    · by_cases ei : v k = i
      · rw [ite_eq_right ej,ite_eq_left ei]; rfl
      · rw [ite_eq_right ej,ite_eq_right ei]; rfl
  let ψ : BinarySchema m := {
    code := closedₛ[(Definitional.Formula.freeClosed_bind_iff_of_closed s cs φ).mpr closed] φ.bind s }
  refine ⟨m,ψ,ρ,fun x y => ?_⟩
  obtain_dep ⟨g,u,fg⟩ := senv_update_exists_l I Z fn hi x.property
  obtain_dep ⟨h,w,fh⟩ := senv_update_exists_l I Z fg hj y.property
  refine (sbin_value_l I Z.1 u w).trans ?_
  simp only [schema_read, ψ]
  rw [Formula.satisfies_bind]
  refine_balance [read, ((space h).mpr fh)]
  intro k
  by_cases ej : v k = j
  · simp only [Definitional.Env.substitute,s,ite_eq_left ej]
    exact (w.2 _ _).mpr (Or.inl ⟨ej,rfl⟩)
  · by_cases ei : v k = i
    · simp only [Definitional.Env.substitute,s,ite_eq_right ej,ite_eq_left ei]
      exact (w.2 _ _).mpr (Or.inr ⟨ej,(u.2 _ _).mpr (Or.inl ⟨ei,rfl⟩)⟩)
    · simp only [Definitional.Env.substitute,s,ite_eq_right ej,ite_eq_right ei]
      exact (w.2 _ _).mpr (Or.inr ⟨ej,(u.2 _ _).mpr (Or.inr ⟨ei,(values k).2⟩)⟩)

/-- 编译一个原二元模式，保留参数赋值且指定两个实际可更新的位置。 -/
theoremₛ sbin_compile_l .. (hw src space)
    {m} (ψ : BinarySchema m) (ρ : Env (smdl_structure_l I (R := R) src.2.1) m) :
    ∃ F n r i j f, Sfm_d I ω n F ∧ M.mem r n ∧ M.mem i ω ∧ M.mem j ω ∧ i ≠ j ∧ M.mem f E ∧
      ∀ x y, Sbin_d I X R E F n r i j f x.val y.val ↔ ψ.denote ρ x y := by
  let L := smdl_structure_l I (R := R) src.2.1
  obtain_dep ⟨_,n,F,r,v,program,num,read⟩ := source_compile_l I Z hw ψ.code.erase ψ.code.closed
  have inj : Function.Injective v := fun i j eq => Fin.ext (num_injective_l K (num i) (eq.symm ▸ num j))
  have vw k := num_mem_l Z.1 hw (num k)
  let i := v 1
  let j := v 0
  obtain_dep ⟨b,bX⟩ := src.2.1
  let p : L.Domain := ⟨b,bX⟩
  let η := (ρ.push p).push p
  obtain_dep ⟨f,ff,fv⟩ := senv_params_l I Z space src.2.1 v (fun k => (η.bound k).val) inj vw
    (fun k => (η.bound k).property)
  have ne : i ≠ j := by
    intro eq
    have bad : (1 : Fin (m+2)) = 0 := inj eq
    exact Nat.succ_ne_zero 0 (congrArg Fin.val bad)
  refine_pack ⟨F,n,r,i,j,f,program.2.1,program.2.2,vw 1,vw 0,ne,ff,fun x y => ?_⟩
  obtain_dep ⟨g,u,fg⟩ := senv_update_exists_l I Z ((space f).mp ff) (vw 1) x.property
  obtain_dep ⟨h,w,fh⟩ := senv_update_exists_l I Z fg (vw 0) y.property
  apply (sbin_value_l I Z.1 u w).trans
  apply Iff.trans _ (BinarySchema.denote_iff ψ ρ x y).symm
  apply read X R src.2.1 E space h ((space h).mpr fh) ((ρ.push x).push y)
  intro k
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun t => ?_) l) k
  · exact (w.2 _ _).mpr (.inl ⟨rfl,rfl⟩)
  · exact (w.2 _ _).mpr (.inr ⟨fun e => Fin.succ_ne_zero _ (inj e),(u.2 _ _).mpr (.inl ⟨rfl,rfl⟩)⟩)
  · exact (w.2 _ _).mpr (.inr ⟨fun e => Fin.succ_ne_zero _ (inj e),
      (u.2 _ _).mpr (.inr ⟨fun e => Fin.succ_ne_zero _ (Fin.succ_inj.mp (inj e)),fv t.succ.succ⟩)⟩)

end YesMetaZFC.SetTheory.Internal
