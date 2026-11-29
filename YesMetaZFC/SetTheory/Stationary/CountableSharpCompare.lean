import YesMetaZFC.SetTheory.Stationary.CountableSharpExtensionBudget
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness

/-! # SH11 对两侧完整实数 sharp 的逐码比较 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 两套实际 SH12 预算分别给出完整实数 sharp 及其全内部长度项秩。
    SH11 在每个旧码上比较两侧的任务资格和实际短层的 sharp 公式真值。 -/
theorem Sh12_budget_d.compare_l (CM : M.Models ZFC) (CN : N.Models ZFC)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω η L ρ m W P R σ A α μ S : M.Domain}
    {η' L' ρ' m' W' σ' A' μ' S' : N.Domain}
    (b : Sh12_budget_d (ZFC.models_zf_l CM) ω η L ρ m W P R σ A α μ S)
    (b' : Sh12_budget_d (ZFC.models_zf_l CN) (e ω) η' L' ρ' m' W'
      (e P) (e R) σ' A' (e α) μ' S')
    (acc : Acc M.mem W) (acc' : Acc N.mem W')
    (top : ∀ r, Cr_top_d ω α P R σ r ↔ Cr_top_d (e ω) (e α) (e P) (e R) σ' (e r)) :
    ∃ J J' D D', Cr_task_domain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω A J ∧
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e ω) A' J' ∧
      Cr_sharp_club_d (ZFC.models_zf_l CM) ω A α D ∧
      Cr_sharp_club_d (ZFC.models_zf_l CN) (e ω) A' (e α) D' ∧
      Cr_long_d CM ω A (fun r => M.mem r D) ∧
      Cr_long_d CN (e ω) A' (fun r => N.mem r D') ∧
      Cr_sharp_decision_d ω α P R σ J D ∧
      Cr_sharp_decision_d (e ω) (e α) (e P) (e R) σ' J' D' ∧
      (∀ r, M.mem r D ↔ Cr_top_d ω α P R σ r) ∧
      (∀ r, N.mem r D' ↔ Cr_top_d (e ω) (e α) (e P) (e R) σ' r) ∧
      (∀ r, (M.mem r J ↔ N.mem (e r) J') ∧
        (Cr_sharp_d (ZFC.models_zf_l CM) ω A α r ↔
          Cr_sharp_d (ZFC.models_zf_l CN) (e ω) A' (e α) (e r))) ∧
      Sp_inter_d (e J) D' (e D) := by
  let Z := ZFC.models_zf_l CM
  let Z' := ZFC.models_zf_l CN
  obtain ⟨J,C,t,c,d,long,law⟩ := b.sharp_l CM acc
  obtain ⟨J',C',t',c',d',long',law'⟩ := b'.sharp_l CN acc'
  have task := t.image_mem_iff_l Z Z' e ei ef b.reals b'.reals t'
  obtain ⟨point,trace⟩ := d.compare_l Z Z' e ef d' task top
  exact ⟨J,J',C,C',t,t',c,c',long,long',d,d',law,law',fun r =>
    ⟨(task r).symm,(c.read_l Z b.regular r).trans ((point r).trans (c'.read_l Z' b'.regular (e r)).symm)⟩,trace⟩

end YesMetaZFC.SetTheory.Stationary
