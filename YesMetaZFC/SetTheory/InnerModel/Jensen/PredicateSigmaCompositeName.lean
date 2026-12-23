import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaValues
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # 内部程序取值的统一关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x a r A n F p α B s : M.Domain}

variable {interp : kpair_convention_l.Interpretation M} (hs : Spred_d interp c X B R)

/-- 统一的内部程序测试。若指令和变量地址合法，它就读出原生存在公式。 -/
def Rs_run_d (x p a i s : M.Domain) : Prop :=
  Rs_sat_d hs pr_swt_m (fun j => [x,p,a,i,s].get j)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sX : Spred_d (kp_pair_l k) c X B R)
include Z sX

theoremₛ rs_run_iff_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (cl : Ra_closed_d B X) (xx : M.mem x X) (px : M.mem p X)
    (code : Ss1_formula_d (kp_pair_l k) ω a n F r) (iw : M.mem i ω) (sx : M.mem s X) :
    Rs_run_d sX x p a i s ↔ Ssk_wit_d (kp_pair_l k) ω c X p a i s x := by
  have ax := ja_sformula_mem_l Z hw oa lx xx code.1
  have ix := ja_nat_subset_l Z hw lx xx i iw
  let ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) sX.1.2.1) 5 :=
    ⟨fun j => [⟨x,xx⟩,⟨p,px⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j,fun _ => ⟨x,xx⟩⟩
  have eq : (fun j : Fin 5 => [x,p,a,i,s].get j) = (fun j => (ρ.bound j).val) := by rowₛ
  rw [Rs_run_d,eq,rs_sat_iff_l sX pr_swt_closed_l]
  exact pr_swt_read_l Z hw oa lx sX cl ρ code iw

end

end YesMetaZFC.SetTheory.InnerModel
