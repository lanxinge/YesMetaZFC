import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeed
import YesMetaZFC.SetTheory.Stationary.FullOrdinalTable

/-! # 地面规范序数表的原始商读取

完整 P(β) 条件确实属于泛型，所以给定的地面规范图无需改动就成为合法代表。
其原始商类由已证的逐点序型规格识别为统一的低序数副本。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem fo_code_ordinal_l {ω m V P R β f : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m) (rank : V_d I m V)
    (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (hβ : M.mem β m) (code : Fo_code_d Z β f) : ∃ r : Ft_rep_m I G,
      r.graph = f ∧ r.support = β ∧ M.IsPowerSetOf r.condition β ∧
      Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r) := by
  obtain ⟨A, power⟩ := ZF.exists_powerSet Z β
  have genericA := ft_power_generic_l hZFC hω limit rank carrier order generic
    (ZF.v_ordinal_mem_l I Z rank hβ) power
  have fn := code.function_l Z (limit.1.mem hβ) power
  let r : Ft_rep_m I G := ⟨A, β, ft_power_union_l power, f, fn.1, fn.2.1, genericA⟩
  refine ⟨r, rfl, rfl, power, ft_ordinal_trace_l hZFC hω rank carrier order generic
    (limit.1.mem hβ) (fun _ h => h) ?_⟩
  intro z α
  change M.PairMember I z α f ↔ M.mem z A ∧ Fo_trace_d β z α
  rw [code.2 z α]
  exact ⟨fun h => ⟨(power z).mpr h.1, (fo_trace_self_l Z.1 h.1).mpr h.2⟩,
    fun h => ⟨(power z).mp h.1, (fo_trace_self_l Z.1 ((power z).mp h.1)).mp h.2⟩⟩

end YesMetaZFC.SetTheory.Stationary
