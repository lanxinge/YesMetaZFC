import YesMetaZFC.SetTheory.Stationary.CaptureOuterLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonEnvironment

/-! # SH14 的真实双层公平捕获

输入实际 Woodin 序列、任意可数参数种子和第一低塔条件。
资料表、大环境、相容初始壳以及两条内部 ω 链均实际构造，最终同时捕获全部低塔任务。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 任意可数参数和第一低塔条件都有一个同时捕获整条低塔列的真实大壳。 -/
theorem sh14_capture_hull_l {ω η L o δ V b C : M.Domain}
    (hω : M.IsOmega ω) (fn : M.IsSetFunctionFromTo 𝕀 η ω L)
    (woodin : ∀ i δ, Rd_entry_d i δ η → Woodin_d 𝕀 δ)
    (increasing : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (empty : ∀ x, ¬ M.mem x o) (eδ : Rd_entry_d o δ η) (rank : V_d 𝕀 δ V)
    (condition : Ct_cond_d 𝕀 ω V b) (countC : M.CardinalLessOrEqual 𝕀 C ω) :
    ∃ χ H Y, M.IsRegularCardinal 𝕀 χ ∧ M.mem ω χ ∧ H_d 𝕀 χ H ∧
      Bh_elem_d 𝕀 ω H Y ∧ M.CardinalLessOrEqual 𝕀 Y ω ∧ M.MemberSubset C Y ∧
      M.mem ω Y ∧ M.mem η Y ∧ M.mem b Y ∧
      (∃ t, M.mem t b ∧ Ch_hit_d b Y t) ∧
      ∀ i ε W D, Rd_entry_d i ε η → V_d 𝕀 ε W →
        M.mem D Y → M.MemberSubset D W → Ct_predense_d 𝕀 ω W D → Ch_capture_d D Y := by
  obtain ⟨B,T,table,data⟩ := co_table_exists_l hZFC hω fn woodin
  obtain ⟨⟨hbV,U,K,unionB,stationary⟩,points⟩ := condition
  have hUV := ft_support_rank_l 𝕀 Z₀ rank hbV unionB
  let p : Fin 5 → M.Domain := fun i => [ω,η,T,b,U].get i
  obtain ⟨A,finite,members⟩ := ZF.finite_params_l 𝕀 Z₀ hω p
  obtain ⟨S,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z₀) C A
  have small := ZF.countable_union_two_l 𝕀 Z₀ hω countC (ZF.finite_countable_l 𝕀 Z₀ hω finite) join
  obtain ⟨χ,H,regular,above,hH,hSH⟩ := ZFC.h_cover_l 𝕀 hZFC hω S
  have trans := ZF.h_transitive_l 𝕀 Z₀ hH
  have seed : M.MemberSubset S H := trans S hSH
  have param j : M.mem (p j) S := (join (p j)).mpr (Or.inr ((members (p j)).mpr ⟨j,rfl⟩))
  obtain ⟨c,R,model,relation⟩ := smdl_membership_l 𝕀 Z₀ ⟨ω,seed _ (param 0)⟩
  obtain ⟨X,d,Q,sub,elem,sx,count,t,ht,trace⟩ := ch_stationary_initial_l 𝕀 hZFC hω model seed small
    (trans U (seed U (param 4))) ⟨stationary,points⟩
  have initial : Co_state_d 𝕀 ω η T H (fun i => [o,X,U].get i) :=
    ⟨fn.input_mem_of_pairMember eδ,⟨c,R,d,Q,⟨model,relation⟩,sub,elem⟩,count,
      sx _ (param 0),sx _ (param 1),sx _ (param 2),sx _ (param 4),δ,V,eδ,rank,hUV⟩
  obtain ⟨A',g,r,tuple,run,first⟩ := co_sequence_l hZFC hω regular above hH fn table data increasing initial empty
  obtain ⟨D,Y,unionY,read,elemY,countY⟩ := run.union_l hZFC hω
  obtain ⟨xy,keep⟩ := run.protect_l 𝕀 Z₀ hω unionY read first tuple
  have hit := ch_hit_of_trace_l unionB trace
  refine ⟨χ,H,Y,regular,above,hH,elemY,countY,
    (fun x hx => xy x (sx x ((join x).mpr (Or.inl hx)))),xy _ (sx _ (param 0)),
    xy _ (sx _ (param 1)),xy _ (sx _ (param 3)),⟨t,ht,?_,hit.2.1,?_⟩,?_⟩
  · exact fun x hx => xy x (hit.1 x hx)
  · intro z hz x hx hxY
    exact hit.2.2 z hz x hx ((keep x ((unionB x).mpr ⟨z,hz,hx⟩)).mp hxY)
  · intro i ε W D hi rankW hD subD dense
    exact run.capture_l 𝕀 Z₀ hω unionY read fn hi rankW hD subD dense

end YesMetaZFC.SetTheory.Stationary
