import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDescent
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateElementaryLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalFactor
import YesMetaZFC.Model.SetTheory.Relations.OmegaEvaluation
import YesMetaZFC.Model.SetTheory.Source.SeparationCode

/-! # 极限 Jensen 层中源公理给出全收集和下降列回收
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j f g x y r A n D α B T N ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在极限层中对任一给定集合取更早的传递层，使用后者的序数编号。
这就把按小定义域给出的收集升为全收集。 -/
theoremₛ ja_source_model_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (lx : Ja_value_d A α X) (wx : M.mem ω X) (model : Smem_d I c X R)
    (sep : Sc_separation_d I ω X R) (col : Sc_collection_d I ω X R)
    (ne : Nonempty {x // M.mem x X}) : (rt_model_l X ne).Models ZFCMinus := by
  let N := smdl_structure_l I (R := R) model.1.2.1
  have same : N = rt_model_l X ne :=
    congrArg (fun rel => Structure.mk {x // M.mem x X} ne rel)
      (funext fun x => funext fun y => propext (smem_member_l I model.1 model.2 x y))
  have tr := ja_value_trans_l K lx
  haveₛ⟨θ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω lim.1
  have ht := ja_height_l Z hw lim.1 mul lx
  have small (D : N.Domain) : Sc_small_d X D.val := by
    haveₛ⟨T,r,g,_,tt,dt,rt,gx,num⟩ := ja_earlier_number_l Z hw lim lx ht D.property
    haveₛ⟨rx,ord⟩ := (ht _).mp rt
    exact Sc_small_d.mono_l ⟨r,g,rx,gx,Sc_index_d.of_injection_l k ord num⟩ (tt _ dt)
  have collect {n} (φ : BinarySchema n) (ρ : Env N n) (D : N.Domain)
      (total : ∀ x, N.mem x D → ∃ y, φ.denote ρ x y) :
      ∃ B, ∀ x, N.mem x D → ∃ y, N.mem y B ∧ φ.denote ρ x y := by
    have select := (sc_collection_mem_l I k tr model).mp col _ D.property (small D)
    haveₛ⟨f,B,fn,law⟩ := select.formula_l I Z hw model.1.2.1 D φ ρ total
    refine ⟨B,fun x xd => ?_⟩
    haveₛ⟨y,yb,xy⟩ := fn.2.1 _ xd
    exact ⟨y,yb,law x y xy⟩
  have separate : Sep_schema_d N := sc_separation_schema_l Z hw model sep
  rw [same] at separate collect
  exact ja_level_model_l Z hw ne lim.1 lx wx separate collect

/-- 原关系有背景下降列时，在层内重选一条。初始下降列无需属于层。 -/
theoremₛ ja_source_branch_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (wx : M.mem ω X) (ne : Nonempty {x // M.mem x X}) (l : (rt_model_l X ne).Models KP)
    (sep : Sep_schema_d (rt_model_l X ne)) : Sc_branch_d ω X := by
  haveₛ⟨j,map,_,read⟩ := ra_identity_l Z X A
  rintro D R dx rx ⟨f,fn,desc⟩
  exact map.descent_l Z hw wx oa lx ne l sep ((read _ _).mpr ⟨dx,rfl⟩)
    ((read _ _).mpr ⟨rx,rfl⟩) (fun wf => wf_no_desc_l Z hw wf fn desc)

end YesMetaZFC.SetTheory.InnerModel
