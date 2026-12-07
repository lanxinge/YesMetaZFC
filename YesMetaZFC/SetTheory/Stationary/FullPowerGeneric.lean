import YesMetaZFC.SetTheory.Stationary.FullSupportDense

/-! # 完整幂集条件必属原全塔泛型

支撑覆盖稠密性给出包含 X 的泛型条件，其每个点在 X 上的交迹自动属于 P(X)。
故真实完整幂集条件由泛型向上性命中，供独立于 G 的规范序数代表使用。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem ft_power_union_l {X A : M.Domain} (power : M.IsPowerSetOf A X) : M.IsUnionOf X A :=
  fun x => ⟨fun hx => ⟨X, (power X).mpr (fun _ h => h), hx⟩,
    fun ⟨a, ha, hx⟩ => (power a).mp ha x hx⟩

theorem ft_power_generic_l (hZFC : M.Models ZFC) {ω m V P R X A : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (hX : M.mem X V) (power : M.IsPowerSetOf A X) : G A := by
  let Z := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨A', power', condition⟩ := ft_power_condition_l I Z hω limit rank hX
  have eq := power'.eq Z.1 power
  subst A'
  have hAP := (carrier A).mpr condition
  obtain_dep ⟨a, Y, ha, union, sub⟩ := ft_generic_support_l hZFC hω limit rank carrier order generic hX
  have below : Ft_le_d (M := M) a A := by
    refine_pack ⟨Y, X, union, ft_power_union_l power, sub, fun z _ => ?_⟩
    obtain ⟨t, cap⟩ := KP.intersection_exists_d (ZF.modelsKP Z) z X
    exact ⟨t, (power t).mpr (fun x hx => ((cap x).mp hx).2), cap⟩
  exact generic.upward a A ha hAP ((order a A).mpr ⟨(generic.proper a ha).1, hAP, below⟩)

end YesMetaZFC.SetTheory.Stationary
