import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.SetTheory.Card.Properties.Basic

/-! # 满成员嵌入下的正则性向下反射 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}}

/-- 共尾序列的原图与值域沿满成员嵌入逐点保持。 -/
theorem image_cofinal_sequence_l {N : Structure.{v}} (ZN : N.Models ZF) (ZE : M.Models ZF)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {κ ν f : N.Domain}
    (cf : N.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP ZN)) f ν κ) :
    M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP ZE)) (e f) (e ν) (e κ) := by
  let k := ZF.modelsKP ZN
  let t := ZF.modelsKP ZE
  let J := kp_pair_l t
  have em {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have fn := cf.isSetFunctionFromTo
  have fE := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair t) e ei ef fn
  obtain_dep ⟨R,rR,_⟩ := cf.isLimit.2.2
  have foundation := fun (X : M.Domain) => KP.mem_minimal_exists_d t (set := X)
  have cofinal := image_cofinal_subset_l e ei ef ZN.1 foundation (cf.range_isCofinalSubset ZN.1 rR)
  have vals : M.IsOrdinalValuedSequence J (e f) (e ν) :=
    ⟨⟨image_ordinal_l e ei ef ZN.1 foundation cf.isIncreasing.1.1.1,fE.1,fE.2.1⟩,
      fun _ _ _ hx => cofinal.1.1.mem (fE.output_mem_of_pairMember hx)⟩
  have inc : M.IsIncreasingOrdinalSequence J (e f) (e ν) := by
    refine ⟨vals,fun i hi j hj ij x y ix jy => ?_⟩
    obtain_dep ⟨i₀,x₀,ix₀,rfl,rfl⟩ := (image_entries_l e ef fn.1.1 i x).mp ix
    obtain_dep ⟨j₀,y₀,jy₀,rfl,rfl⟩ := (image_entries_l e ef fn.1.1 j y).mp jy
    exact em.mpr (cf.isIncreasing.2 i₀ (em.mp hi) j₀ (em.mp hj) (em.mp ij) x₀ y₀ ix₀ jy₀)
  have rE : M.IsRangeOf J (e R) (e f) := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := (ef R x).mp hx
      obtain ⟨i,ia⟩ := (rR a).mp ha
      exact ⟨e i,(image_entry_iff_l e ei ef (KP.exists_pair k) ZE.1 i a f).mp ia⟩
    · rintro ⟨i,ix⟩
      obtain_dep ⟨j,y,jy,_,rfl⟩ := (image_entries_l e ef fn.1.1 i x).mp ix
      exact em.mpr ((rR y).mpr ⟨j,jy⟩)
  exact ⟨cofinal.1,inc,⟨cofinal.1.1,vals,e R,rE,cofinal.2.2⟩,fun _ _ _ hx => fE.output_mem_of_pairMember hx⟩

/-- 较小模型中的基数或共尾性反例图原样进入大模型。 -/
theorem image_regular_down_l {N : Structure.{v}} (ZN : N.Models ZF) (ZE : M.Models ZF)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {κ : N.Domain} (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (e κ)) :
    N.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZN)) κ := by
  let k := ZF.modelsKP ZN
  let t := ZF.modelsKP ZE
  let I := kp_pair_l k
  let J := kp_pair_l t
  have em {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have lim : N.IsLimitOrdinal κ := by
    let ρ : Env N 1 := ⟨fun _ => κ,fun _ => κ⟩
    exact (KP.limit0_sat_l k ρ .newest).mp ((delta0_image_l e ei ef (KP.limit0_delta_l _) ρ).mpr
      ((KP.limit0_sat_l t (image_env_l e ρ) .newest).mpr reg.isLimitOrdinal))
  refine ⟨⟨lim.1,fun ν νκ eq => ?_⟩,lim.hasCofinalOrdinalSequence_self ZN I,fun ν ⟨f,cf⟩ => ?_⟩
  · obtain ⟨a,ai⟩ := eq
    obtain ⟨b,bi⟩ := (show N.Equinumerous I ν κ from ⟨a,ai⟩).symm ZN I
    have ai' := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair t) e ei ef ai.1
    have bi' := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair t) e ei ef bi.1
    exact reg.isCardinal.2 _ (em.mpr νκ)
      (ZF.equinumerous_of_cardinalLessOrEqual ZE J ⟨_,ai'⟩ ⟨_,bi'⟩)
  · exact (reg.2.2 (e ν) ⟨e f,image_cofinal_sequence_l ZN ZE e ei ef cf⟩).imp (fun h => ei h) (fun h => em.mp h)

end YesMetaZFC.Model.Forcing.Internal
