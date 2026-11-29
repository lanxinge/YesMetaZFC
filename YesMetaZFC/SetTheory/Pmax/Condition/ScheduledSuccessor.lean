import YesMetaZFC.SetTheory.Pmax.Condition.RowParameters

/-! # 由实际平稳调度驱动的传递后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在同一份历史内选种子、兑现任务、追加实际泛型和新行的全枚举。 -/
theorem co_history_scheduled_successor_l
    {ω Ω α ξ T Q G z c₀ X₀ R₀ κ₀ J₀ P₀ H E S d X R : M.Domain}
    {policy : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (oΩ : M.IsOrdinal Ω) (αΩ : M.mem α Ω)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀) (zero : ∀ x, ¬ M.mem x z)
    (hα : M.SuccessorOf α ξ) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c₀ Q) (root : Co_row_d Z ω c₀ X₀ R₀ κ₀ J₀ P₀)
    (xd : Rd_entry_d ξ d Q) (tr : M.TransitiveSet X) (src : Smem_d I d X R)
    (count : M.CardinalLessOrEqual I X ω) (ef : M.IsSetFunction I E)
    (choose : ∀ p k J P, It_map_d G z ξ p → Rd_entry_d κ₀ k p → Rd_entry_d J₀ J p →
      Co_row_d Z ω d X R k J P → ∃ A, M.mem A P ∧ ¬ M.mem A J ∧
        (∀ B, Co_seed_request_d S E G ξ k J B → B = A) ∧ policy p k J A) :
    ∃ β T' Q' G' H' E' U Y a W g k k' J p e A,
      M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = a)) ∧
      (∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f)) ∧
      (∀ i u, Rd_entry_d i u H' ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U)) ∧
      M.IsSetFunction I E' ∧
      (∀ i b, Rd_entry_d i b E' ↔ (M.mem i α ∧ Rd_entry_d i b E) ∨ (i = α ∧ b = e)) ∧
      Rd_entry_d α a Q' ∧ It_map_d G' ξ α g ∧
      M.TransitiveSet Y ∧ Smem_d I a Y W ∧ M.CardinalLessOrEqual I Y ω ∧
      M.IsSetFunctionFromTo I e ω Y ∧ M.IsRangeOf I Y e ∧
      It_map_d G z ξ p ∧ Rd_entry_d κ₀ k p ∧ Rd_entry_d J₀ J p ∧
      Rd_entry_d k k' g ∧ M.mem k k' ∧ (∀ x, M.mem x k → Rd_entry_d x x g) ∧
      policy p k J A ∧ M.mem A U ∧
      (∀ B, Co_seed_request_d S E G ξ k J B → M.mem B U) ∧
      ∀ B y, M.mem B X → M.MemberSubset B k → Rd_entry_d B y g → (M.mem k y ↔ M.mem B U) := by
  obtain ⟨p,zp⟩ := diag.map_l Z (diag.order.root_l Z zero ξ hα.predecessor_mem)
  have map := diag.elementary z ξ p c₀ X₀ R₀ d X R zp zc xd root.model.1 src.1
  obtain ⟨k,J,P,kk,jj,_,row⟩ := root.image_l Z hw tr src map
  obtain ⟨A,Ap,Aj,only,selected⟩ := choose p k J P zp kk jj row
  obtain ⟨β,T',Q',G',H',U,Y,a,W,g,k',hβ,out,lin,ss,ll,qr,gr,hr,qa,ga,AU,yt,tgt,cy,kg,grow,fix,read⟩ :=
    co_history_seed_successor_l Z hw dc oΩ αΩ iterable hα diag linear steps limits zc zp kk jj xd tr src
      row.kp count row.kappa_mem row.power_mem row.ideal_mem row.limit row.bounded row.theory row.uniform
      row.power row.ideal row.normal Ap Aj
  obtain ⟨b,bY⟩ := tgt.1.2.1
  obtain ⟨e,en,onto⟩ := co_stage_enum_l Z cy bY
  obtain ⟨E',ef',er⟩ := co_table_append_l Z (α := α) (U := e) ef
  exact ⟨β,T',Q',G',H',E',U,Y,a,W,g,k,k',J,p,e,A,hβ,out,lin,ss,ll,qr,gr,hr,ef',er,qa,ga,yt,tgt,cy,en,onto,
    zp,kk,jj,kg,grow,fix,selected,AU,fun B hB => (only B hB).symm ▸ AU,
    fun B y BX sub By => read B y ((row.power B).mpr ⟨BX,sub⟩) By⟩

end YesMetaZFC.SetTheory.Pmax
