import YesMetaZFC.SetTheory.Stationary.CaptureClosure
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 外层低塔序列的实际反射资料表

每个阶段的有限参数包包含 Vδ、P(Vδ) 和本塔的反射选择图。
整张表先在背景内选择，再放入同一个大壳；因此不要求 Hχ 自身满足 ZF。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

section
variable (hKP : M.Models KP)

set_predicate Co_data_d / co_data_m (ω δ v:5) in M using I, hKP, hKP.1 :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(δ) ∧ v_sat_l(δ, v[0]) ∧
    Formula.satisfies_isPowerSet_iff(v[1] , v[0]) ∧
    Formula.satisfies_isFunctionFromTo_iff(v[4] , v[2] , v[3]) ∧
    (∀ D a p, Formula.satisfies_subset_iff(D, v[0]) → a ∈ v[0] →
    Ct_predense_d(ω, v[0] , D) → OrderedPairConvention.Interpretation.satisfies_code_iff(p, D, a) → p ∈ v[2]) ∧
    (∀ D a p r, OrderedPairConvention.Interpretation.satisfies_code_iff(p, D, a) → Formula.satisfies_orderedPairMem_iff(p, r, v[4]) →
    cp_reply_sat_l(ω, δ, D, a, r))⟫

end

@[simp] theorem co_data_closed_l {n} (ω δ : Term n) (v : Fin 5 → Term n)
    (hw : ω.freeSupport = []) (hd : δ.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (co_data_m (𝒞 := 𝒞) ω δ v).FreeClosed := by
  simp -implicitDefEqProofs [co_data_m,Definitional.Formula.FreeClosed,hw,hd,hv]

section
variable (hKP : M.Models KP)

set_predicate Co_package_d / co_package_m (ω δ r) in M using I, hKP, hKP.1 :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(r, ω) ∧ ∃ v : 5,
    (⋀ᶠ i : 5, v[i] ∈ r) ∧ Co_data_d(ω, δ, v)⟫

end

omit I in
/-- 原 Woodin 性为每一低塔生产实际有限包，包内的选择图涵盖任意低保护集。 -/
theorem co_package_exists_l (hZFC : M.Models ZFC) {ω δ : M.Domain} (hω : M.IsOmega ω)
    (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ) :
    ∃ r, Co_package_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω δ r := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  have data := woodin
  obtain ⟨_,V,_,_,regular,_,rank,_⟩ := data
  obtain ⟨U,power⟩ := ZF.exists_powerSet Z V
  obtain ⟨A,B,F,fn,ready,select⟩ := cp_selector_exists_l hZFC hω woodin rank
  let v : Fin 5 → M.Domain := fun i => [V,U,A,B,F].get i
  obtain ⟨r,finite,read⟩ := ZF.finite_params_l J Z hω v
  exact ⟨r,ZF.finite_countable_l J Z hω finite,v,fun i => (read (v i)).mpr ⟨i,rfl⟩,
    regular.isLimitOrdinal,rank,power,fn,ready,select⟩

omit I in
/-- 内部 ω 列 Woodin 共用一张真实资料表，后续可将整张表放入一个固定大壳。 -/
theorem co_table_exists_l (hZFC : M.Models ZFC) {ω L η : M.Domain} (hω : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) η ω L)
    (woodin : ∀ i δ, Rd_entry_d i δ η → Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ) :
    ∃ B T, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) T ω B ∧
      ∀ i δ r, Rd_entry_d i δ η → Rd_entry_d i r T →
        Co_package_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω δ r := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 4))
    (co_package_m (𝒞 := kpair_convention_l) (.bound 3) .newest (.bound 1))) }
  let ρ : Env M 2 := ⟨fun i => [ω,η].get i,fun _ => ω⟩
  have read i r : ψ.denote ρ i r ↔ ∃ δ, Rd_entry_d i δ η ∧ Co_package_d J ω δ r := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,co_package_sat_l J (ZF.modelsKP Z)]; rfl
  obtain ⟨B,T,table,choice⟩ := ZFC.collect_choice_l J hZFC ψ ρ ω (by
    intro i hi
    obtain ⟨δ,_,edge⟩ := fn.2.2 i hi
    obtain ⟨r,package⟩ := co_package_exists_l hZFC hω (woodin i δ edge)
    exact ⟨r,(read i r).mpr ⟨δ,edge,package⟩⟩)
  refine ⟨B,T,table,fun i δ r eδ er => ?_⟩
  obtain ⟨δ',eδ',package⟩ := (read i r).mp (choice i r er)
  exact fn.1.2 i δ' δ eδ' eδ ▸ package

end YesMetaZFC.SetTheory.Stationary
