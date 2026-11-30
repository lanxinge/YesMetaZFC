import YesMetaZFC.SetTheory.Pmax.Hull.MeasuredExtension

/-! # 任意实际测度任务的统一后继选择 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Mh_hull_d / mh_hull_m (ω μ c H R C X₀ X) in M using I, Z.1 :=
  ⟪X₀ ⊆ X ∧ ∃ d S, ssub_sat_l(c,d,H,R,X,S) ∧ selem_sat_l(ω,c,d) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,μ) ∧
    ∀ y ∈ C, y ∈ X ↔ y ∈ X₀⟫

set_predicate Mh_capture_d / mh_capture_m (ω P Q T x Y) in M :=
  ⟪∃ b q, Fn0_d(ω,P,b) ∧ Fn0_d(ω,Q,q) ∧ Td_zip_d(x,b,q) ∧
    ∀ n ∈ ω, ∃ t ∈ Y, t ∈ T ∧ Fn0_d(n,Q,t) ∧ t ⊆ q⟫

set_predicate Mh_task_capture_d / mh_task_capture_m (ω P Q G i Y) in M :=
  ⟪∃ p T x, rd_entry0_sat_l(i,p,G) ∧ kpair0_sat_l(p,T,x) ∧ Mh_capture_d(ω,P,Q,T,x,Y)⟫

set_predicate Mh_next_d / mh_next_m (ω μ P Q c H R C X₀ G u Y) in M using Z, Z.1 :=
  ⟪∃ i X, kpair0_sat_l(u,i,X) ∧
    ((Mh_hull_d(ω,μ,c,H,R,C,X₀,X) ∧ Mh_hull_d(ω,μ,c,H,R,C,X₀,Y) ∧
      X ⊆ Y ∧ Mh_task_capture_d(ω,P,Q,G,i,Y)) ∨
     (¬ Mh_hull_d(ω,μ,c,H,R,C,X₀,X) ∧ Formula.satisfies_extensionalEq_iff_eq(Y,X₀)))⟫

end

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对每个实际任务和每个候选壳统一选择后继。好壳的后继由原单实数扩壳直接产生。 -/
theorem mh_task_choice_l {ω χ H c R X₀ P Q F U_t L C σ μ ν k τ J G U : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (base : Mh_hull_d Z ω μ c H R C X₀ X₀)
    (wX : M.mem ω X₀) (pX : M.mem P X₀) (qX : M.mem Q X₀) (cX : M.mem C X₀)
    (realWords : Fseq_space_d I ω ω L) (oldWords : M.MemberSubset L X₀) (oldPool : M.MemberSubset U_t X₀)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F)
    (pool : Rq_complete_pool_d ω P σ U_t)
    (inf : M.IsInfiniteCardinal I ω μ) (μσ : M.mem μ σ) (νσ : M.mem ν σ)
    (smallC : M.IsSetInjectionFromTo I k C ν)
    (fG : M.IsSetFunctionFromTo I G τ J)
    (tasks : ∀ i p, Rd_entry_d i p G → ∃ T x, KPair_d M p T x ∧ Fn0_d ω ω x ∧ Td_measured_projection_d ω P Q T U_t x)
    (power : M.IsPowerSetOf U H) :
    ∃ A D, M.IsCartesianProduct I A τ U ∧ M.IsSetFunctionFromTo I D A U ∧
      ∀ u Y, Rd_entry_d u Y D → Mh_next_d Z ω μ P Q c H R C X₀ G u Y := by
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z I τ U
  let ρ : Env M 10 := ⟨fun i => [G,X₀,C,R,H,c,Q,P,μ,ω].get i,fun _ => X₀⟩
  let φ : BinarySchema 10 := {code := closedₛ (mh_next_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat u Y : φ.denote ρ u Y ↔ Mh_next_d Z ω μ P Q c H R C X₀ G u Y := readₛ mh_next_sat_l Z ..
  have inside {X} (h : Mh_hull_d Z ω μ c H R C X₀ X) : M.mem X U := by
    obtain ⟨_,d,S,sub,_,_,_⟩ := h
    exact (power X).mpr sub.subset
  obtain ⟨D,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := A) (Y := U) (by
    intro u hu
    obtain ⟨i,it,X,_,iu⟩ := (prod u).mp hu
    by_cases h : Mh_hull_d Z ω μ c H R C X₀ X
    · obtain ⟨old,d,S,sub,elem,⟨j,size⟩,trace⟩ := h
      obtain ⟨p,_,ip⟩ := fG.2.2 i it
      obtain ⟨T,x,px,fx,measured⟩ := tasks i p ip
      obtain ⟨Y,e,V,b,q,sy,ey,xy,small,same,fb,fq,zip,_,nodes⟩ :=
        mh_measured_extension_l CM hw reg wχ hH model sub elem (old ω wX) (old P pX) (old Q qX) (old C cX)
          realWords (fun s hs => old s (oldWords s hs)) (fun U hU => old U (oldPool U hU))
          pair words fx measured pool inf μσ νσ size smallC
      have good : Mh_hull_d Z ω μ c H R C X₀ Y :=
        ⟨fun x hx => xy x (old x hx),e,V,sy,ey,small,fun y hy =>
          ⟨fun h => (trace y hy).mp ((same y).mp ⟨h,hy⟩).1,
            fun h => ((same y).mpr ⟨(trace y hy).mpr h,hy⟩).1⟩⟩
      have capture : Mh_capture_d ω P Q T x Y := ⟨b,q,fb,fq,zip,fun n nw => by
        obtain ⟨t,tY,tT,tr⟩ := nodes n nw
        have ft := tr.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) fq) ((hw.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset nw)
        exact ⟨t,tY,tT,fn0_of_function_l (ZF.modelsKP Z) ft,(ds_restrict_iff_l I ft (fn0_function_l (ZF.modelsKP Z) fq).1).mp tr⟩⟩
      exact ⟨Y,inside good,(sat u Y).mpr ⟨i,X,iu,.inl
        ⟨⟨old,d,S,sub,elem,⟨j,size⟩,trace⟩,good,xy,p,T,x,ip,px,capture⟩⟩⟩
    · exact ⟨X₀,inside base,(sat u X₀).mpr ⟨i,X,iu,.inr ⟨h,rfl⟩⟩⟩)
  exact ⟨A,D,prod,fn,fun u Y h => (sat u Y).mp (read u Y h)⟩

end YesMetaZFC.SetTheory.Pmax
