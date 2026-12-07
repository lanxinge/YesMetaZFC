import YesMetaZFC.SetTheory.Stationary.CountableLimitSeed
import YesMetaZFC.SetTheory.Stationary.FullCountableCondition

/-! # 可数塔坍缩其下的旧序数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (h : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l h
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 用泛型中的较大支撑同时覆盖 α 和 ω，再将支撑的可数性限制到 α。 -/
theorem ct_old_ordinal_count_l {ω δ V Q R α : M.Domain} (hw : M.IsOmega ω) (hω : M.mem ω δ)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (hα : M.mem α δ)
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (gen : Generic_d M Q R Q G)
    (e : M.Domain → (extension_l M Z Q R Q G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q R Q G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M Q R Q G a (e a)) :
    let E := extension_l M Z Q R Q G
    E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l (ct_order_l Z carrier order) Z gen)))
      (e α) (e ω) := by
  have av := ZF.v_ordinal_mem_l I Z rank hα
  have wv := ZF.v_ordinal_mem_l I Z rank hω
  obtain_dep ⟨Y,yV,ay,wy⟩ := v_joint_bound_l I rank av wv
  obtain_dep ⟨A,X,gA,union,cover⟩ := ct_generic_support_l h hw lim rank carrier order gen yV
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨f,hf⟩ := ft_countable_condition_l h hw rank (Ct_carrier_d.refines_l I carrier) order O gen gA union
    (fun n hn => cover n (wy n hn)) ((carrier A).mp (gen.proper A gA).1).2 e ei ef ground
  obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection ZE J
    (fun _ hy => by
      obtain ⟨x,hx,rfl⟩ := (ef α _).mp hy
      exact (ef X _).mpr ⟨x,cover x (ay x hx),rfl⟩)
  exact ZF.exists_compositionInjection ZE J hi hf

end YesMetaZFC.SetTheory.Stationary

