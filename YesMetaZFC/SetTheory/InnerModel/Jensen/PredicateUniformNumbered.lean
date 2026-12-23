import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformQuery

/-! # 初段编号下的可变参数查询
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i y A n z t h D q u v w α B Q U κ : M.Domain}
variable {θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 把可变编号 f 与参数 y 一起送入查询。遇到实际的编号 i=f(z)，
表上第 i 行的答案就是原问题在 z,y 上的真值。 -/
theoremₛ Rk_prev_d.indexed_l {Φ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ u t, M.mem u X ∧ M.mem t X ∧
      Rk_index_d X D u t M.IsOrdinal Φ := by
  have rules := prior.ready.pure_rules_l Z hw oa lx hs cl
  have tr := ja_value_trans_l K lx
  have ask := rules.number_l Z tr (Φ := Φ) test
  haveₛ⟨u,t,ux,tx,read⟩ := prior.query_l Z hw oa lx hs cl (Φ := Rk_number_d X Φ) ask
  refine ⟨u,t,ux,tx,?_⟩
  intro f y h q U κ Q fx yx fy uh ok kx inj line w i wi
  have hx := cl.1 .opair f y f fx yx fx h (rd_opair_value_l Z.1 fy)
  have ik := ((co_inj0_iff_l k).mp inj).1.output_mem_of_pairMember wi
  exact (read _ hx _ uh _ _ ok kx line i ik).trans (rk_number_iff_l Z tr fx yx fy inj wi)

end YesMetaZFC.SetTheory.InnerModel
