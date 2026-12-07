import YesMetaZFC.Model.SetTheory.EM.Blueprint
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 共享实际不可分辨元列的蓝图比较

两份蓝图在同一源结构中读取真值时，一条落在两个不可分辨集中的实际 ω 长
递增列足以逐句比较。有限前缀由限制图真实构造，不假设“所有有限元组都存在”。
同一非主完备测度的两个齐化集给出该比较的实际实例。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 共同递增列提供任意内部有限长度的真实比较元组。 -/
theorem bp_common_sequence_eq_l (hZF : M.Models ZF)
    {ω κ c X B u C Q S P T J A F H K D E L e : M.Domain}
    (hω : M.IsOmega ω)
    (family : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (hD : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H J D)
    (hE : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u K J E)
    (indH : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H)
    (indK : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u K)
    (he : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) e ω L)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP hZF)) e ω)
    (hLH : M.MemberSubset L H) (hLK : M.MemberSubset L K) : D = E := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  apply hZF.1.eq_of_same_members D E
  intro j
  by_cases hj : M.mem j J
  · obtain_dep ⟨v, hv, p, hp, jp⟩ := (family.domain j).mp hj
    obtain_dep ⟨a, ha, n, hn, an⟩ := (family.labels v).mp hv
    obtain_dep ⟨l, G, r, code⟩ := (family.codes a).mp ha
    obtain_dep ⟨m, hm, param⟩ := (family.params p).mp hp
    have task : Mc_task_d I j a n p := ⟨v, an, jp⟩
    obtain_dep ⟨L', s, _, sub, _, fs, hs⟩ := bp_initial_exists_l I hZF
      (hω.members_areOrdinals (ZF.modelsKP hZF) n hn)
      (hω.transitive (ZF.modelsKP hZF) n hn) he inc
    have source := fn0_of_function_l (ZF.modelsKP hZF) fs.1.1
    have ph := fn0_of_function_l (ZF.modelsKP hZF) param
    exact (hD.read_l I indH hj task code hn hm ph
      (source.mono_target_l (fun x hx => hLH x (sub x hx))) hs).trans
        (hE.read_l I indK hj task code hn hm ph
          (source.mono_target_l (fun x hx => hLK x (sub x hx))) hs).symm
  · exact ⟨fun hd => (hj ((hD j).mp hd).1).elim,
      fun he => (hj ((hE j).mp he).1).elim⟩

/-- 同一测度的两次实际齐化产生相同蓝图；交集和比较列都由原测度构造。 -/
theorem bp_same_measure_eq_l (hZF : M.Models ZF)
    {ω κ U c X B u C Q S P T J A F H K D E : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hωκ : M.MemberSubset ω κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (nonprincipal : Ed_nonprincipal_d U)
    (complete : Ed_complete_d κ κ U) (hHU : M.mem H U) (hKU : M.mem K U)
    (family : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (hD : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H J D)
    (hE : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u K J E)
    (indH : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H)
    (indK : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u K) : D = E := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨L, hl⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) H K
  have hLU := FilterZF.inter_mem_d hU.1 hHU hKU hl
  obtain_dep ⟨e, he, increasing⟩ := nm_large_enumeration_l I hZF hκ hU nonprincipal complete hLU
  obtain_dep ⟨N, f, _, sub, _, hf, hfinc⟩ := bp_initial_exists_l I hZF
    (hω.isOrdinal (ZF.modelsKP hZF)) hωκ he.1.1 increasing
  exact bp_common_sequence_eq_l hZF hω family hD hE indH indK hf.1.1 hfinc
    (fun x hx => ((hl x).mp (sub x hx)).1) (fun x hx => ((hl x).mp (sub x hx)).2)

end YesMetaZFC.SetTheory.Internal
