import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedQuestions
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformEnumeration

/-! # 固定参数的编号查询
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i y A n t h D q p v w α B Q U κ θ : M.Domain}
variable {K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) (px : M.mem p X)
include Z hw oa lx hs cl px
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 编号由实参提供，默认参数的首项始终为 p。 -/
theoremₛ Rk_prev_d.fixed_indexed_l {Φ : M.Domain → M.Domain → Prop}
    (test : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ t, M.mem t X ∧ Rz_form_d hs ω p (l := 1) (fun v => v 0 = t) ∧
      Rk_index_d X D p t (M.MemberSubset ω) Φ := by
  have rules := prior.ready.fixed_pure_l Z hw oa lx hs cl p
  have tr := ja_value_trans_l K lx
  have ask := rules.number_l Z tr (Φ := Φ) test
  haveₛ⟨t,tx,name,read⟩ := prior.fixed_query_l Z hw oa lx hs cl px (Φ := Rk_number_d X Φ) ask
  refine ⟨t,tx,name,?_⟩
  intro f y h q U κ Q fx yx fy uh wk kx inj line w i wi
  have hx := cl.1 .opair f y f fx yx fx h (rd_opair_value_l Z.1 fy)
  have ik := ((co_inj0_iff_l k).mp inj).1.output_mem_of_pairMember wi
  exact (read hx uh wk kx line ik).trans (rk_number_iff_l Z tr fx yx fy inj wi)

end YesMetaZFC.SetTheory.InnerModel
