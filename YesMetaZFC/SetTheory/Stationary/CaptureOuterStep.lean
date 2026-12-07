import YesMetaZFC.SetTheory.Stationary.CaptureClosure
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_CaptureTowers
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
  obtain_dep ⟨_,V,_,_,regular,_,rank,_⟩ := data
  obtain_dep ⟨U,power⟩ := ZF.exists_powerSet Z V
  obtain_dep ⟨A,B,F,fn,ready,select⟩ := cp_selector_exists_l hZFC hω woodin rank
  let v : Fin 5 → M.Domain := fun i => [V,U,A,B,F].get i
  obtain_dep ⟨r,finite,read⟩ := ZF.finite_params_l J Z hω v
  exact_pack ⟨r,ZF.finite_countable_l J Z hω finite,v,fun i => (read (v i)).mpr ⟨i,rfl⟩,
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
  obtain_dep ⟨B,T,table,choice⟩ := ZFC.collect_choice_l J hZFC ψ ρ ω (by
    intro i hi
    obtain_dep ⟨δ,_,edge⟩ := fn.2.2 i hi
    obtain_dep ⟨r,package⟩ := co_package_exists_l hZFC hω (woodin i δ edge)
    exact ⟨r,(read i r).mpr ⟨δ,edge,package⟩⟩)
  refine ⟨B,T,table,fun i δ r eδ er => ?_⟩
  obtain_dep ⟨δ',eδ',package⟩ := (read i r).mp (choice i r er)
  exact fn.1.2 i δ' δ eδ' eδ ▸ package

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CaptureTowers

section _merged_1_CaptureOuterStep
/-! # SH14 外层的真实后继与整段冻结

内层完成一塔的全部任务后，把保护集升级为该塔 Vδ 的整个幂集。
这同时冻结所有低任务和捕获支撑；下一个 Woodin 高度容纳这个保护集。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Co_state_d / co_state_m (ω η T H v:3) in M using I :=
  ⟪v[0] ∈ ω ∧ Bh_elem_d(ω, H, v[1]) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(v[1] , ω) ∧
    ω ∈ v[1] ∧ η ∈ v[1] ∧ T ∈ v[1] ∧ v[2] ∈ v[1] ∧
    (∃ δ V, Formula.satisfies_orderedPairMem_iff(v[0] , δ, η) ∧ v_sat_l(δ, V) ∧ v[2] ∈ V)⟫

@[simp] theorem co_state_closed_l {n} (ω η T H : Term n) (v : Fin 3 → Term n)
    (hw : ω.freeSupport = []) (he : η.freeSupport = []) (ht : T.freeSupport = []) (hh : H.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) : (co_state_m (𝒞 := 𝒞) ω η T H v).FreeClosed := by
  simp -implicitDefEqProofs [co_state_m,Definitional.Formula.FreeClosed,hw,he,ht,hh,hv]

set_predicate Co_link_d / co_link_m (ω η v:3 w:3) in M using I :=
  ⟪Formula.satisfies_isSuccessor_iff(w[0] , v[0]) ∧ Formula.satisfies_subset_iff(v[1] , w[1]) ∧
    Formula.satisfies_subset_iff(v[2] , w[2]) ∧
    (∀ x ∈ v[2] , x ∈ w[1] ↔ x ∈ v[1]) ∧
    (∃ δ V, Formula.satisfies_orderedPairMem_iff(v[0] , δ, η) ∧ v_sat_l(δ, V) ∧
    Formula.satisfies_isPowerSet_iff(w[2] , V) ∧ (∀ D ∈ w[1] , Formula.satisfies_subset_iff(D, V) →
    Ct_predense_d(ω, V, D) → Ch_capture_d(D, w[1])))⟫

@[simp] theorem co_link_closed_l {n} (ω η : Term n) (v w : Fin 3 → Term n)
    (hw : ω.freeSupport = []) (he : η.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) (hz : ∀ i, (w i).freeSupport = []) :
    (co_link_m (𝒞 := 𝒞) ω η v w).FreeClosed := by
  simp -implicitDefEqProofs [co_link_m,Definitional.Formula.FreeClosed,hw,he,hv,hz]

omit I in
/-- 调用完整内层闭包，再冻结 P(Vδ)；仅要求相邻高度严格上升。 -/
theorem co_advance_l (hZFC : M.Models ZFC) {ω χ H η L T B : M.Domain}
    (hω : M.IsOmega ω)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) η ω L)
    (table : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) T ω B)
    (data : ∀ i δ r, Rd_entry_d i δ η → Rd_entry_d i r T →
      Co_package_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω δ r)
    (increasing : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {v : Fin 3 → M.Domain} (state : Co_state_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω η T H v) :
    ∃ w : Fin 3 → M.Domain, Co_state_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω η T H w ∧
      Co_link_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω η v w := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨hn,elementary,count,hw,he,hT,ha,δ,V,eδ,rank,haV⟩ := state
  obtain_dep ⟨c,R,d,S,model,sub,elem⟩ := elementary
  obtain_dep ⟨identity,bijection⟩ := ZF.exists_identityBijection Z J ω
  have naturals := ch_countable_subset_l hZFC hω regular above hH model sub elem hw hw ⟨identity,bijection.1⟩
  obtain_dep ⟨r,_,er⟩ := table.2.2 (v 0) hn
  have hr := mh_function_value_mem_l Z hω (ZF.h_transitive_l J Z hH) model sub elem hT (naturals _ hn)
    (fn0_of_function_l (ZF.modelsKP Z) table) er
  obtain_dep ⟨small,q,inside,limit,rank',power,select,ready,reply⟩ := data (v 0) δ r eδ er
  have all := ch_countable_subset_l hZFC hω regular above hH model sub elem hw hr small
  have eqV := ZF.v_unique_l J Z rank' rank
  have haV' : M.mem (v 2) (q 0) := Eq.mpr (congrArg (M.mem (v 2)) eqV) haV
  obtain_dep ⟨Y,elemY,countY,xy,keep,capture⟩ := cs_close_l hZFC hω regular above hH limit rank' select ready reply
    ⟨c,R,d,S,model,sub,elem⟩ count hw (all _ (inside 4)) ha haV'
  obtain_dep ⟨j,succ,hj⟩ := hω.1.2 (v 0) hn
  obtain_dep ⟨ε,_,eε⟩ := fn.2.2 j hj
  obtain_dep ⟨r',_,er'⟩ := table.2.2 j hj
  obtain_dep ⟨_,q',_,limit',rankε,_⟩ := data j ε r' eε er'
  have hδε := increasing (v 0) j δ ε succ eδ eε
  have hVV := ZF.v_mem_l J Z rank' rankε hδε
  have hUV := v_power_mem_l J rankε limit' hVV power
  have old : M.MemberSubset (v 2) (q 1) := fun x hx =>
    (power x).mpr (v_transitive_l J rank' x (v_transitive_l J rank' _ haV' x hx))
  exact_pack ⟨(fun i => [j,Y,q 1].get i),
    ⟨hj,elemY,countY,xy _ hw,xy _ he,xy _ hT,xy _ (all _ (inside 1)),ε,q' 0,eε,rankε,hUV⟩,
    succ,xy,old,keep,δ,q 0,eδ,rank',power,capture⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CaptureOuterStep
