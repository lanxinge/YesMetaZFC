import YesMetaZFC.SetTheory.LargeCardinal.Absorption.QueueStep
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRound

/-! # 实际吸收队列的测度后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 推进原队列并同步复制它实际选中的返回枝。新帧、旧滤子前缀和
原根嵌入都是原队列后继的见证，高层后继的秩段及返回图逐字等于该新帧。 -/
theorem Ab_queue_d.measured_step_l
    {Ω cV V W κ t E e B k D m d x cU U S α μ cP P R τ : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_queue_d I Ω cV V v t E e B k D m d) (hΩ : M.IsOmega Ω)
    (target : Smem_d I cV V W) (rankV : V_d I κ V) (fx : Fn0_d Ω Ω x)
    (mt : Smem_d I cU U S) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (regκ : M.IsRegularCardinal I κ)
    (mp : Smem_d I cP P R) (pt : M.TransitiveSet P) (top : Smap_d I Ω cP cU P U τ)
    (k₀ u₀ : (smdl_structure_l I (R := R) mp.1.2.1).Domain)
    (measure : Nm_measure_d k₀ u₀) (kκ : Rd_entry_d k₀.val κ τ) (uμ : Rd_entry_d u₀.val μ τ)
    (xV : Rd_entry_d (v 1) V τ) (rank : Vr_d P k₀.val (v 1))
    (cut : M.IsRestrictionOf I (v 3) τ (v 1)) :
    ∃ r : M.Domain, ∃ v' : Fin 14 → M.Domain, ∃ E' e' B' k' D' m' d' j K,
      Ab_queue_d I Ω cV V v' (v 7) E' e' B' k' D' m' d' ∧
      Ab_step_d I Ω v v' t E e B k D m d E' B' k' D' m' d' j K x ∧
      Rt_tuple_d (Fin.addCases (m := 14) (n := 8) v' (fun i => [v 7,E',e',B',k',D',m',d'].get i)) r ∧
    ∃ c' P' R' τ', ∃ mp' : Smem_d I c' P' R', M.TransitiveSet P' ∧ M.mem (v' 1) P' ∧
      Smap_d I Ω c' cU P' U τ' ∧ M.IsRestrictionOf I (v' 3) τ' (v' 1) ∧ Rd_entry_d (v' 1) V τ' ∧
    ∃ i, Smap_d I Ω cP c' P P' i ∧ It_comp_d i τ' τ ∧ M.IsRestrictionOf I j i (v 1) ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := R') mp'.1.2.1).Domain,
      Rd_entry_d k₁.val κ τ' ∧ Rd_entry_d u₁.val μ τ' ∧ Vr_d P' k₁.val (v' 1) ∧ Nm_measure_d k₁ u₁ := by
  obtain ⟨r,v',E',e',B',k',D',m',d',j,K,next,step,tuple,round⟩ := h.step_l hZFC hΩ rankV target fx
  obtain ⟨o,T,Q,G,E₀,B₀,F,empty,tree,copy,branch,cone,leg⟩ := round
  exact ⟨r,v',E',e',B',k',D',m',d',j,K,next,step,tuple,
    nm_measured_round_l hZFC tree copy h.frame.theory h.frame.model h.frame.transitive empty branch cone
      next.frame.model next.frame.transitive target rankV next.frame.returns leg step.square
      mt rankU regU regκ mp pt top k₀ u₀ measure kκ uμ xV rank cut⟩

end YesMetaZFC.SetTheory.LargeCardinal
