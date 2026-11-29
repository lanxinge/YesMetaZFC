import YesMetaZFC.SetTheory.Pmax.Condition.HistoryUniqueness

/-! # 同一共尾前缀的末行与完整图识别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 只凭严格早期阶段的一致性识别指定极限阶段。
    所有旧腿经原直极限的满覆盖比较，极限自腿由恒等性决定。 -/
theorem cl_history_limit_stage_l {ω z c κ J α β T T' Q Q' G G' H H' δ a A R b B S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (u : Co_trans_history_d Z ω z c κ J α T Q G H)
    (v : Co_trans_history_d Z ω z c κ J β T' Q' G' H')
    (dα : M.mem δ α) (dβ : M.mem δ β) (da : Rd_entry_d δ a Q) (db : Rd_entry_d δ b Q')
    (ta : M.TransitiveSet A) (tb : M.TransitiveSet B) (sa : Smem_d I a A R) (sb : Smem_d I b B S)
    (same : ∀ i, M.mem i δ → Co_history_stage_same_d i Q Q' G G' H H') :
    A = B ∧ a = b ∧ R = S ∧ Co_history_stage_same_d δ Q Q' G G' H H' := by
  obtain ⟨eqA,eqd,eqR,legs⟩ := il_limit_transitive_unique_l Z wf hw u.diagram v.diagram
    u.linear v.linear u.limits v.limits (fun i a ia => by
      obtain ⟨D,U,_,src⟩ := u.model_l Z ia
      exact ⟨D,U,src⟩) lim dα dβ da db sa sb ta tb
    (fun i hi a ia => ((same i hi).model a).mp ia)
    (fun i j hj ij f jf => ((same j hj).arrows i ij f).mp jf)
  refine ⟨eqA,eqd,eqR,?_⟩
  subst B b S
  have read k (kd : M.mem k δ) f : It_map_d G k δ f ↔ It_map_d G' k δ f := by
    obtain ⟨p,kp⟩ := u.leg_l Z dα (.inr kd)
    obtain ⟨q,kq⟩ := v.leg_l Z dβ (.inr kd)
    have eq := legs k kd p q kp kq
    exact ⟨fun kf => u.diagram.map_unique_l Z kp kf ▸ eq.symm ▸ kq,
      fun kf => v.diagram.map_unique_l Z kq kf ▸ eq ▸ kp⟩
  have self f : It_map_d G δ δ f ↔ It_map_d G' δ δ f := by
    obtain ⟨p,dp⟩ := u.leg_l Z dα (.inl rfl)
    obtain ⟨q,dq⟩ := v.leg_l Z dβ (.inl rfl)
    have pm := (u.diagram.elementary δ δ p a A R a A R dp da da sa.1 sa.1).1.1
    have qm := (v.diagram.elementary δ δ q a A R a A R dq db db sb.1 sb.1).1.1
    have eq := (fn0_of_function_l K pm).ext_l Z.1 (fn0_of_function_l K qm) (by
      intro x xa
      obtain ⟨y,_,xy⟩ := pm.2.2 x xa
      obtain ⟨t,_,xt⟩ := qm.2.2 x xa
      exact ⟨x,(u.diagram.identity δ p dp x y xy).symm ▸ xy,
        (v.diagram.identity δ q dq x t xt).symm ▸ xt⟩)
    exact ⟨fun hf => u.diagram.map_unique_l Z dp hf ▸ eq.symm ▸ dq,
      fun hf => v.diagram.map_unique_l Z dq hf ▸ eq ▸ dp⟩
  refine ⟨fun x => ⟨fun dx => u.diagram.model_function.2 δ a x da dx ▸ db,
    fun dx => v.diagram.model_function.2 δ a x db dx ▸ da⟩,?_,?_⟩
  · intro i hi f
    rcases hi with eq | lt
    · exact eq.symm ▸ self f
    · exact read i lt f
  · intro F
    have absent {α T Q G H} (h : Co_trans_history_d Z ω z c κ J α T Q G H) (df : Rd_entry_d δ F H) : False := by
      obtain ⟨_,k,sk⟩ := h.filter_index δ F df
      exact it_successor_not_limit_l Z.1 (lim.1.mem sk.predecessor_mem) sk lim
    exact iff_of_false (absent u) (absent v)

/-- 同一极限以下逐阶段一致的两份完整传递历史，其实际档案中四张图与末行完全相同。 -/
theorem cl_history_limit_tables_eq_l {ω z c κ J α β T T' Q Q' G G' H H' δ a A R b B S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (u : Co_trans_history_d Z ω z c κ J α T Q G H)
    (v : Co_trans_history_d Z ω z c κ J β T' Q' G' H')
    (dα : M.SuccessorOf α δ) (dβ : M.SuccessorOf β δ) (da : Rd_entry_d δ a Q) (db : Rd_entry_d δ b Q')
    (ta : M.TransitiveSet A) (tb : M.TransitiveSet B) (sa : Smem_d I a A R) (sb : Smem_d I b B S)
    (same : ∀ i, M.mem i δ → Co_history_stage_same_d i Q Q' G G' H H') :
    α = β ∧ T = T' ∧ Q = Q' ∧ G = G' ∧ H = H' ∧ a = b ∧ A = B ∧ R = S := by
  obtain ⟨eqA,eqd,eqR,atδ⟩ := cl_history_limit_stage_l Z wf hw lim u v dα.predecessor_mem
    dβ.predecessor_mem da db ta tb sa sb same
  have eq := dα.eq Z.1 dβ
  subst β
  obtain ⟨eqt,eqq,eqg,eqh⟩ := co_history_tables_eq_l Z u v (fun i hi => by
    rcases (dα i).mp hi with lt | he
    · exact same i lt
    · exact (Z.1.eq_of_same_members i δ he).symm ▸ atδ)
  exact ⟨rfl,eqt,eqq,eqg,eqh,eqd,eqA,eqR⟩

end YesMetaZFC.SetTheory.Pmax
