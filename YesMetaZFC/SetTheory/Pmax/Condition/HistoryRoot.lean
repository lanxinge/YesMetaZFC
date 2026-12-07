import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability

/-! # 单模型全长迭代的实际根前缀 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 长度一的真实历史固定原结构和原参数，滤子表为空。 -/
theorem co_history_root_l {ω c D R κ J : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c D R) (kD : M.mem κ D) (jD : M.mem J D) :
    ∃ z α T Q G H p, (∀ x, ¬ M.mem x z) ∧ M.SuccessorOf α z ∧
      It_diagram_d I ω α T Q G ∧ (∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T) ∧
      Rd_entry_d z c Q ∧ Il_input_successors_d Z ω α Q G z κ J H ∧ Il_input_limits_d Z α Q G ∧
      It_map_d G z z p ∧ Rd_entry_d κ κ p ∧ Rd_entry_d J J p ∧ (∀ i U, ¬ Rd_entry_d i U H) := by
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  obtain_dep ⟨α,ha,aw⟩ := hw.1.2 z zw
  obtain_dep ⟨T,order,linear,_⟩ := it_linear_order_l kp (hw.members_areOrdinals kp α aw)
  obtain_dep ⟨Q,G,p,diag,models,arrows,read⟩ := it_constant_diagram_l Z hw order src
  obtain ⟨H,empty⟩ := KP.exists_empty kp
  have one i (iα : M.mem i α) : i = z :=
    ((ha i).mp iα).elim (fun h => (hz i h).elim) (Z.1.eq_of_same_members i z)
  have steps : Il_input_successors_d Z ω α Q G z κ J H := by
    refine ⟨⟨fun p hp => (empty p hp).elim,fun i u v h _ => h.elim fun p ⟨_,hp⟩ => (empty p hp).elim⟩,?_⟩
    intro i k iα h
    exact (hz k (one i iα ▸ h.predecessor_mem)).elim
  have limits : Il_input_limits_d Z α Q G := by
    intro i a B S iα hi _ _ y hy
    obtain ⟨k,ki⟩ := hi.2.1
    exact (hz k (one i iα ▸ ki)).elim
  exact_pack ⟨z,α,T,Q,G,H,p,hz,ha,diag,fun i k ka ik => (hz i (one k ka ▸ ik)).elim,
    (models z c).mpr ⟨ha.predecessor_mem,rfl⟩,steps,limits,
    (arrows z z p).mpr ⟨order.refl z ha.predecessor_mem,rfl⟩,
    (read κ κ).mpr ⟨kD,rfl⟩,(read J J).mpr ⟨jD,rfl⟩,fun i U ⟨p,_,hp⟩ => empty p hp⟩

end YesMetaZFC.SetTheory.Pmax
