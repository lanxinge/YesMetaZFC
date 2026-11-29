import YesMetaZFC.Model.Forcing.Proper.Name
import YesMetaZFC.Model.Forcing.Iteration.Stage.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # proper 后继的实际辅助见证

辅助码只保存同一个 N 必须包含的四个对象：顶名称、二步条件集、内部 ω 名称、
proper club 名称。名称库及其余装配见证由实际原公式量化，不加入新的存在前提。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

def Row_pr_next_d (α B R b D V : M.Domain) : Prop := ∃ A T t, Name_d M B T ∧
  Forces_d M B R B (proper_exists_m .newest (.bound 1)) (ord_env_l M A T) b ∧ Row_next_d M α B R b A T t D V

set_predicate Row_pr_wit_d / row_pr_wit_m (α B R b D V t C w J) in M :=
  ⟪∃ A T W S X, name_pool_sat_l(B, A, t, W) ∧ two_step_sat_l(B, R, B, b, A, T, W, C, S) ∧
    row_repr_sat_l(α, t, C, S, D, V) ∧ pr_name_sat_l(B, R, B, b, A, T, w, X, J)⟫


set_predicate Row_pr_aux_d / row_pr_aux_m (α B R b D V x) in M :=
  ⟪∃ t C w J u v, kpair_sat_l(x, t, u) ∧ kpair_sat_l(u, C, v) ∧ kpair_sat_l(v, w, J) ∧
    row_pr_wit_sat_l(α, B, R, b, D, V, t, C, w, J)⟫


/-- 每个实际被迫 proper 的后继都产生一个辅助码；整个构造只在对象 ZFC 中选择。 -/
theorem row_pr_aux_exists_l (hZFC : M.Models ZFC) {α B R b D V}
    (h : Row_stage_d M α B R b) (hp : Row_pr_next_d (M := M) α B R b D V) : ∃ x, Row_pr_aux_d (M := M) α B R b D V x := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain ⟨A, T, t, hT, hPr, W, C, S, hW, hStep, hRep⟩ := hp
  have hA : Name_d M B A := ⟨W, hW.left, hStep.closed⟩
  obtain ⟨w, X, J, hJ⟩ := pr_name_exists_l h.order hZFC hA hT h.base
    (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ h.base)) hPr
  obtain ⟨v, hv⟩ := I.total w J
  obtain ⟨u, hu⟩ := I.total C v
  obtain ⟨x, hx⟩ := I.total t u
  exact ⟨x, t, C, w, J, u, v, hx, hu, hv, A, T, W, S, X, hW, hStep, hRep, hJ⟩

end YesMetaZFC.Model.Forcing.Internal
