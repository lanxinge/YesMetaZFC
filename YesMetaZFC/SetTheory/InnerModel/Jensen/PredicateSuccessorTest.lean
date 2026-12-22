import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestStorage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAppendReading

/-! # 从后继中的新子集选出首个缺失级

以 P 生成旧层及其宏后继，H 单独用于测试。只要 H 属于宏后继，
即可在其中收集每级求值图。首个缺失级的截面因而也真正在后继中出现。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {n m O S F ν : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
  (lx : Ja_value_d P β X) (step : Ja_step_d P X T) (ht : M.mem H T)
include hw ob lx step ht

/-- 用后继对构造谓词的截取封闭性收集规范序。解释谓词只需属于后继。 -/
theoremₛ Ra_grade_d.step_l (og : M.IsOrdinal γ) (ord : Ra_order_value_d P γ X O)
    (g : Ra_grade_d k ω H X O n G Q) : M.mem G T ∧ M.mem Q T := by
  obtain_dep ⟨α,oa,ba⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K P α
  obtain rfl := ja_step_unique_l K step (ja_successor_l K ob ba lx ly)
  have xt := (ja_step_spec_l K step).2.2
  have ot : M.mem O T := by
    obtain_dep ⟨p,rec',tag⟩ := ord
    obtain_dep ⟨V,vt,tr,pv,_⟩ := ra_order_history_in_l K (ja_value_closed_l K oa ly)
      (ja_value_trans_l K ly) xt og rec' tag
    exact ja_value_trans_l K ly _ vt O (tag.mem_l M tr pv).2
  exact g.store_l Z (ja_value_trans_l K lx) oa ly xt ot hw (ja_value_closed_l K ob lx).1 ht

/-- 首次有新子集的层给出两张属后继的图和一个同级的缺失截面。 -/
theoremₛ ja_first_test_l (on : M.IsOrdinal ν) (lu : Ja_value_d A ν U) (kx : M.mem κ X)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U) (ux : M.MemberSubset U X)
    (old : ∀ D, M.mem D X → M.MemberSubset D κ → M.mem D U)
    (amen : Ra_closed_d H X) (hs : Spred_d I c X H R)
    (out : ¬ M.mem D X) (missing : Ra_def_subset_d I ω c X κ D) :
    ∃ γ O n G Q E, M.IsOrdinal γ ∧ Ra_order_value_d P γ X O ∧
      Ra_degree_d k ω H X O ν U n G Q ∧ M.mem G T ∧ M.mem Q T ∧
      Ra_test_d X Q κ E ∧ M.mem E T ∧ ¬ M.mem E X := by
  obtain_dep ⟨γ,O,og,ord⟩ := ja_order_rep_l Z ob lx
  have well := (ra_order_coherence_l K og ord).2.1
  obtain_dep ⟨n,G,Q,d⟩ := ra_degree_exists_l Z hw ob lx amen well hs kn
    (ja_value_trans_l K lx κ kx) (fun du => out (ux D du)) missing
  obtain_dep ⟨E,test,absent⟩ := d.missing_l Z hw lu ob lx ux amen well hs on num
  obtain ⟨gt,qt⟩ := d.1.step_l Z hw ob lx step ht og ord
  have ⟨_,sub,xt⟩ := ja_step_spec_l K step
  obtain_dep ⟨α,oa,ba⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K P α
  obtain rfl := ja_step_unique_l K step (ja_successor_l K ob ba lx ly)
  have et := test.store_l Z oa ly xt qt (sub κ kx)
  exact ⟨γ,O,n,G,Q,E,og,ord,d,gt,qt,test,et,fun ex => absent (old E ex test.sub_l)⟩

end YesMetaZFC.SetTheory.InnerModel
