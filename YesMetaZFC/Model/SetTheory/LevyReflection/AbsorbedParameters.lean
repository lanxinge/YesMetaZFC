import YesMetaZFC.Model.SetTheory.LevyReflection.AbsorbedRange
import YesMetaZFC.SetTheory.Card.FiniteParameters

/-! # 在逐点吸收小成员的反射壳中同时命中有限组参数 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
include hw wm reg

omit wm reg in
theoremₛ ZFC.lr_seed_l (S : List M.Domain) :
    ∃ T, M.CardinalLessOrEqual I T ω ∧ M.MemberSubset ω T ∧ M.mem ω T ∧ ∀ y ∈ S, M.mem y T := by
  haveₛ⟨U,fin,read⟩ := ZF.finite_params_l I Z hw S.get
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtainₛ V,put := ⟪ω ∪ {ω}⟫
  obtainₛ T,un := ⟪V ∪ U⟫
  haveₛ sv := ZF.infinite_insert_l via [Z, inf.2]
  haveₛ size := ZF.infinite_union_two_l via [Z, ZF.finite_countable_l I Z hw fin]
  exact ⟨T,size,(fun i iw => (un i).mpr (.inl ((put i).mpr (.inl iw)))),
    (un ω).mpr (.inl ((put ω).mpr (.inr rfl))),
    fun y hy => (un y).mpr (.inr ((read y).mpr (List.mem_iff_get.mp hy)))⟩

/-- 允许任意有限个参数，包括无法装入给定高度的集。 -/
theoremₛ ZFC.lr_parameters_l (Φ : List Lr_formula) (S : List M.Domain) :
    ∃ A σ, Lr_map_d k ω A σ Φ ∧ Fc_below_d I ω μ A ∧
      (∀ y ∈ S, ∃ x, Rd_entry_d x y σ) ∧
      ∀ {a b}, Rd_entry_d a b σ → Fc_below_d I ω μ b → ∀ y, M.mem y b → ∃ x, Rd_entry_d x y σ := by
  haveₛ⟨T,size,sub,wt,hs⟩ := ZFC.lr_seed_l C hw S
  haveₛ⟨A,σ,map,small,hit,absorb⟩ := ZFC.lr_absorb_l C hw wm reg Φ
    (fc_below_l I Z reg.isCardinal.1 wm wm size) sub wt
  exact ⟨A,σ,map,small,fun y hy => hit y (hs y hy),absorb⟩

end YesMetaZFC.SetTheory
