import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedArguments
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSelfReference
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterTermBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformQuery

/-! # 固定参数语言的低级查询列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i y A n z t h D q p u v α B Q κ θ : M.Domain}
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

/-- 对每个可变实参 y，直接查询默认参数为 ⟨p,y⟩ 的一张表。
列 t 由自然数与有限自然数序列组成，因此所有 κ ⊇ ω 共用同一列。 -/
theoremₛ Rk_prev_d.fixed_query_l {Φ : M.Domain → M.Domain → Prop}
    (test : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ t, M.mem t X ∧ Rz_form_d hs ω p (l := 1) (fun v => v 0 = t) ∧
      ∀ {y q κ Q i}, M.mem y X → KPair_d M q p y →
        M.MemberSubset ω κ → M.MemberSubset κ X → Rth_at_d D κ q Q →
        M.mem i κ → (Rd_entry_d i t Q ↔ Φ i y) := by
  have tr := ja_value_trans_l K lx
  have low := (prior.ready.joint_l Z hw oa lx hs cl).1
  haveₛ⟨P,Px,fin,sub,Ψ,form,read⟩ := rz_default_l Z hs tr cl.1 px low (Φ := Φ) test
  haveₛ⟨t,tx,name,col⟩ := rz_column_l Z hw oa lx hs Px fin sub (Φ := Ψ) form p
  refine ⟨t,tx,name,?_⟩
  intro y q κ Q i yx key wk kx line ik
  haveₛ⟨z,pair⟩ := I.total i t
  have entry : Rd_entry_d i t Q ↔ M.mem z Q :=
    ⟨fun ⟨_,tag,h⟩ => I.unique tag pair ▸ h,fun h => ⟨z,pair,h⟩⟩
  refine entry.trans ((ru_cell_l Z cl.1 low prior.row line z).trans (Iff.trans ?_
    (read i y q (kx _ ik) yx key).symm))
  exact exists_congr fun u => and_congr_right fun ux => and_congr Iff.rfl (col wk kx ux ik pair)

end YesMetaZFC.SetTheory.InnerModel
