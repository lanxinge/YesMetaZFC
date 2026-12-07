import YesMetaZFC.Model.SetTheory.Source.WellFoundedTheory
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 实际分离检查与原生全分离模式 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 实际公式码的分离检查生成原生模式中的每个分离集。 -/
theorem sc_separation_schema_l {ω c X R : M.Domain} (hw : M.IsOmega ω) (src : Smem_d I c X R)
    (sep : Sc_separation_d I ω X R) : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1) := by
  intro m φ ρ D
  obtain_dep ⟨_,n,F,r,v,p,num,read⟩ := source_compile_l I Z hw φ.code.erase φ.code.closed
  have inj : Function.Injective v := fun i j e => Fin.ext (num_injective_l K (num i) (e.symm ▸ num j))
  have vw i := num_mem_l Z.1 hw (num i)
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨f,ff,params⟩ := senv_params_l I Z space src.1.2.1 v (fun i => ((ρ.push D).bound i).val) inj vw
    (fun i => ((ρ.push D).bound i).property)
  obtain_dep ⟨A,aX,rows⟩ := sep E F n r (v 0) f D.val space p.2.1 p.2.2 (vw 0) ff D.property
  refine ⟨⟨A,aX⟩,fun x => (rows x.val x.property).trans (and_congr_right fun _ => ?_)⟩
  have value g (u : Senv_update_d I f (v 0) x.val g) : Ssat_d I X R E F n r g ↔ φ.denote ρ x := by
    apply Iff.trans _ (UnarySchema.denote_iff φ ρ x).symm
    apply read X R src.1.2.1 E space g ((space g).mpr (u.function_l I ((space f).mp ff) (vw 0) x.property)) (ρ.push x)
    exact Fin.cases ((u.2 _ _).mpr (.inl ⟨rfl,rfl⟩)) (fun i =>
      (u.2 _ _).mpr (.inr ⟨fun e => Fin.succ_ne_zero i (inj e),params i.succ⟩))
  refine ⟨fun ⟨g,u,h⟩ => (value g u).mp h,fun h => ?_⟩
  obtain_dep ⟨g,u,_⟩ := senv_update_exists_l I Z ((space f).mp ff) (vw 0) x.property
  exact ⟨g,u,(value g u).mpr h⟩

theorem sc_separation_iff_l (wf : WellFounded M.mem) {ω c X R : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) :
    Sc_separation_d I ω X R ↔ Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1) :=
  ⟨sc_separation_schema_l Z hw src,fun h _ _ _ _ _ _ _ space p hr hi hf hD =>
    sc_separation_of_schema_l Z wf hw src tr h space p hr hi hf hD⟩

end YesMetaZFC.SetTheory.Internal
