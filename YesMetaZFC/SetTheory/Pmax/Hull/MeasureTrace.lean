import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullFiniteBase

/-! # 实际测度迹控制单点评价壳的低片段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 旧初等壳含滤子时，也含这个滤子的真实载体。 -/
theorem mh_filter_domain_mem_l {ω c d H R X S D U : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (uX : M.mem U X) (filter : FilterZF.IsFilter_d (ℳ := M) D U) : M.mem D X := by
  let ρ : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .conj (.mem .newest (.bound 1)) (Formula.forallMem (.bound 1) (Formula.subset .newest (.bound 1)))
    delta0 := deltaₛ .conj (.mem ..) (.forallMem _ (.atom ..)) }
  have read A : φ.toUnarySchema.denote ρ A ↔ M.mem A U ∧ ∀ B, M.mem B U → M.MemberSubset B A := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_subset_iff]
    rfl
  have dH := tr U (sub.subset U uX) D filter.2.1
  obtain ⟨A,aX,h⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ (fun _ => uX) dH
    ((read D).mpr ⟨filter.2.1,filter.1⟩)
  obtain ⟨aU,top⟩ := (read A).mp h
  exact (Z.1.eq_of_same_members A D (fun x => ⟨filter.1 A aU x,top D filter.2.1 x⟩)) ▸ aX

/-- 一条旧壳测度迹上的共同点已经保持任意小集合的迹。
    大纤维的值和该纤维集合自身均由原初等性取回。 -/
theorem mh_eval_measure_trace_l {ω χ c d H R X S D U C σ ν j a Y : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (dX : M.mem D X) (uX : M.mem U X) (cX : M.mem C X)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d σ D U)
    (νσ : M.mem ν σ) (small : M.IsSetInjectionFromTo I j C ν)
    (ad : M.mem a D) (hit : ∀ E, M.mem E X → M.mem E U → M.mem a E)
    (eval : Mh_eval_d D H X a Y) :
    ∀ y, M.mem y Y ∧ M.mem y C ↔ M.mem y X ∧ M.mem y C := by
  let tr := ZF.h_transitive_l I Z hH
  have old := eval.contains_l CM hw reg wχ hH model sub elem dX ad
  intro y
  refine ⟨?_,fun h => ⟨old y h.1,h.2⟩⟩
  rintro ⟨yY,yC⟩
  obtain ⟨f,fX,ff,ay⟩ := (eval y).mp yY
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  let φ : Delta0UnarySchema 1 := {code := .mem 0 1,delta0 := .mem ..}
  obtain ⟨o,oX,oc⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ (fun _ => cX) (ff.bound_l ay).2 yC
  obtain ⟨g,gX,cut⟩ := mh_cut_mem_l CM hw reg wχ hH model sub elem dX cX fX oX ff oc
  obtain ⟨b,E,_,eU,fiber,_⟩ := nm_small_fiber_l Z ultra complete νσ small cut.1
  have bX := mh_value_mem_l I Z hw tr model sub elem dX uX gX ultra.1 ultra.2.1 cut.1 ⟨E,eU,fiber⟩
  let η : Env M 4 := ⟨fun i => [b,g,D,U].get i,fun _ => b⟩
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ .conj (mh_fiber0_m (.bound 3) (.bound 2) (.bound 1) .newest) (.mem .newest (.bound 4))
    delta0 := deltaₛ .conj (mh_fiber0_delta_l ..) (.mem ..) }
  have read E : ψ.toUnarySchema.denote η E ↔ Mf_fiber_d D g b E ∧ M.mem E U := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,mh_fiber0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  obtain ⟨E',eX,e'⟩ := mh_delta_witness_l I Z hw tr model sub elem ψ η
    (Fin.cases bX (Fin.cases gX (Fin.cases dX (Fin.cases uX (fun i => Fin.elim0 i)))))
    (tr U (sub.subset U uX) E eU) ((read E).mpr ⟨fiber,eU⟩)
  obtain ⟨f',e'U⟩ := (read E').mp e'
  have ab := ((f' a).mp (hit E' eX e'U)).2
  have eq := (fn0_function_l (ZF.modelsKP Z) cut.1).1.2 a y b (cut.2.1 a ad y yC ay) ab
  exact ⟨eq.symm ▸ bX,yC⟩

end YesMetaZFC.SetTheory.Pmax
