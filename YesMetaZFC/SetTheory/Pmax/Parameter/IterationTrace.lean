import YesMetaZFC.SetTheory.Pmax.Iteration.TransitiveStage
import YesMetaZFC.SetTheory.Pmax.Parameter.ProjectionTrace
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # 原小迭代在固定背景中的精确参数迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 准备后正树的实际投影给出原参数迹。大行坍塌把两个迭代箭头对齐，
    并在同一个小目标中计算参数迹的像。 -/
theorem ka_iteration_trace_l
    {ω α T Q G Q' G' A F z κ J V c N R d D S i b Y E P L U W T₁ T₂ A₀ : M.Domain}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (zd : Rd_entry_d z d Q) (srcD : Smem_d I d D S) (trD : M.TransitiveSet D)
    (srcN : Smem_d I c N R) (trN : M.TransitiveSet N)
    (lift : Il_lifted_d Z ω z κ J V c D D (fun j : Fin 8 => [α,T,Q,G,Q',G',A,F].get j))
    (ib : Rd_entry_d i b Q') (row : Smdl_d I b Y E)
    (wf : WellFounded (smdl_structure_l I (R := E) row.2.1).mem)
    (wN : M.mem ω N) (pN : M.mem P N) (lN : M.mem L N) (posN : M.mem T₁ N) (negN : M.mem T₂ N)
    (fp : Fseq_space_d I ω P U) (fl : Fseq_space_d I ω L W)
    (rank : ∃ C δ H, M.mem C N ∧ M.mem δ N ∧ M.mem H N ∧ Ka_rank_d ω P L T₁ T₂ C δ H)
    (cover : ∀ x, M.IsSetFunctionFromTo I x ω ω → Tp_projection_d I ω ω P U T₁ x ∨ Tp_projection_d I ω ω L W T₂ x)
    (shared : ∀ x, Fn0_d ω ω x → (M.mem x N ↔ M.mem x D))
    (positive : ∃ B, M.mem B D ∧ ∀ x,
      (M.mem x B ↔ M.mem x D ∧ Tp_projection_d I ω ω P U T₁ x) ∧
      (M.mem x N → Tp_projection_d I ω ω P U T₁ x → ∃ f, M.mem f N ∧ Mh_branch_d ω P T₁ x f))
    (captureNeg : ∀ x, M.mem x N → Tp_projection_d I ω ω L W T₂ x → ∃ f, M.mem f N ∧ Mh_branch_d ω L T₂ x f)
    (base : ∀ x, M.mem x A₀ ↔ Tp_projection_d I ω ω P U T₁ x) :
    ∃ B N' D' c' R' d' S' j k P' L' T₁' T₂' U' W' B',
      M.mem B D ∧ (∀ x, M.mem x B ↔ M.mem x A₀ ∧ M.mem x D) ∧
      M.TransitiveSet N' ∧ M.TransitiveSet D' ∧ M.mem D' N' ∧ Smem_d I c' N' R' ∧ Smem_d I d' D' S' ∧
      Smap_d I ω c c' N N' j ∧ Smap_d I ω d d' D D' k ∧ Rd_entry_d D D' j ∧
      Il_collapsed_leg_d I ω z i Q G d' D' k ∧
      (∀ x, M.mem x D → ∀ y, Rd_entry_d x y k ↔ Rd_entry_d x y j) ∧
      Rd_entry_d P P' j ∧ Rd_entry_d L L' j ∧ Rd_entry_d T₁ T₁' j ∧ Rd_entry_d T₂ T₂' j ∧
      Fseq_space_d I ω P' U' ∧ Fseq_space_d I ω L' W' ∧ Rd_entry_d B B' k ∧ Rd_entry_d B B' j ∧
      (Kh_cover_closed_d N ω D → ∀ x, Kh_counted_in_d D' ω x ↔ Kh_counted_in_d N' ω x) ∧
      ∀ x, (Tp_projection_d I ω ω P' U' T₁' x ↔ M.mem x A₀) ∧
        (Tp_projection_d I ω ω L' W' T₂' x ↔ Tp_projection_d I ω ω L W T₂ x) ∧
        (M.mem x B' ↔ M.mem x A₀ ∧ M.mem x D') := by
  obtain ⟨B,bD,certificate⟩ := positive
  have source x : M.mem x B ↔ M.mem x A₀ ∧ M.mem x D :=
    (certificate x).1.trans ((and_congr_right fun _ => (base x).symm).trans and_comm)
  obtain ⟨N',D',c',R',d',S',j,k,trN',trD',dN',srcN',srcD',jm,km,dj,leg,compare⟩ :=
    il_lifted_stage_l Z hw small linear hz zd srcD trD srcN trN lift ib row wf
  have ww := jm.omega_l I Z hw trN trN' srcN srcN' wN
  obtain ⟨P',_,pp⟩ := jm.1.1.2.2 P pN
  obtain ⟨L',_,ll⟩ := jm.1.1.2.2 L lN
  obtain ⟨T₁',_,pos⟩ := jm.1.1.2.2 T₁ posN
  obtain ⟨T₂',_,neg⟩ := jm.1.1.2.2 T₂ negN
  obtain ⟨B',bD',bk⟩ := km.1.1.2.2 B bD
  have bj := (compare B bD B').mp bk
  obtain ⟨U',fp'⟩ := ZF.fseq_space_exists_l I Z hw P'
  obtain ⟨W',fl'⟩ := ZF.fseq_space_exists_l I Z hw L'
  have exactProj := ka_parameter_move_l Z hw trN trN' srcN srcN' jm ww pp ll pos neg bj fp fl fp' fl' rank cover
    (fun x => (certificate x).2) captureNeg (fun x hx => (certificate x).1.trans
      ⟨And.right,fun hit =>
        ⟨(shared x (hit.elim fun _ h => fn0_of_function_l kp h.2.2.1)).mp hx,hit⟩⟩)
  have counted (closed : Kh_cover_closed_d N ω D) x :=
    kh_small_counted_l Z (x := x) hw trN trN' srcN srcN' jm wN dj closed
  refine ⟨B,N',D',c',R',d',S',j,k,P',L',T₁',T₂',U',W',B',bD,source,trN',trD',dN',srcN',srcD',jm,km,dj,leg,compare,
    pp,ll,pos,neg,fp',fl',bk,bj,counted,fun x => ?_⟩
  obtain ⟨pos,neg,exactTrace,_⟩ := exactProj x
  refine ⟨pos.trans (base x).symm,neg,⟨fun hx => ?_,?_⟩⟩
  · exact ⟨(base x).mpr ((exactTrace.mp hx).2),trD' B' bD' x hx⟩
  · rintro ⟨xa,xd⟩
    exact exactTrace.mpr ⟨trN' D' dN' x xd,(base x).mp xa⟩

end YesMetaZFC.SetTheory.Pmax
