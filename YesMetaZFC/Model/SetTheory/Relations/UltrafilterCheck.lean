import YesMetaZFC.Model.SetTheory.Relations.Ultrafilter

/-! # 实际坐标迹及相对超滤的有界检验 -/
namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Rul0_d / rul0_m (D B U) in M :=
  ⟪(∀ A ∈ B, A ⊆ D) ∧ D ∈ B ∧
    (∀ A ∈ B, ∃ C ∈ B, ∀ x ∈ D, x ∈ C ↔ ¬ x ∈ A) ∧
    (∀ A ∈ B, ∀ C ∈ B, ∃ E ∈ B, ∀ x ∈ D, x ∈ E ↔ x ∈ A ∧ x ∈ C) ∧
    base_sat_l(D,U) ∧ U ⊆ B ∧
    (∀ A ∈ U, ∀ C ∈ B, A ⊆ C → C ∈ U) ∧
    (∀ A ∈ U, ∃ x ∈ A, ⊤) ∧
    ∀ A ∈ B, A ∈ U ∨ (∃ C ∈ U, ∀ x ∈ D, x ∈ C ↔ ¬ x ∈ A)⟫

theorem rul0_delta_l {n} (D B U : Term n) : (rul0_m D B U).IsDelta0 := by
  have base {n} (D U : Term n) : (base_m D U).IsDelta0 :=
    .conj (.forallMem _ (.atom _ _ _)) (.conj (.mem _ _) (.forallMem _ (.forallMem _
      (.existsMem _ (.conj (.atom _ _ _) (.atom _ _ _))))))
  refine .conj (.forallMem _ (.atom _ _ _)) (.conj (.mem _ _) ?_)
  refine .conj (.forallMem _ (.existsMem _ (.forallMem _ (.iff (.mem _ _) (.neg (.mem _ _)))))) ?_
  refine .conj (.forallMem _ (.forallMem _ (.existsMem _
    (.forallMem _ (.iff (.mem _ _) (.conj (.mem _ _) (.mem _ _))))))) ?_
  refine .conj (base ..) (.conj (.atom _ _ _) ?_)
  refine .conj (.forallMem _ (.forallMem _ (.imp (.atom _ _ _) (.mem _ _)))) ?_
  exact .conj (.forallMem _ (.existsMem _ .truth))
    (.forallMem _ (.disj (.mem _ _) (.existsMem _ (.forallMem _ (.iff (.mem _ _) (.neg (.mem _ _)))))))

/-- 补与交都在同一个容许域内读取。二择等价于原相对超滤的二择。 -/
theorem rul0_iff_l {D B U : M.Domain} : Rul0_d D B U ↔ Rel_ultra_d D B U := by
  constructor
  · rintro ⟨bounds,top,diff,inter,base,sub,up,proper,choose⟩
    have diffRead {A C} (CB : M.mem C B) (h : ∀ x, M.mem x D → (M.mem x C ↔ ¬ M.mem x A)) :
        ∀ x, M.mem x C ↔ M.mem x D ∧ ¬ M.mem x A :=
      fun x => ⟨fun xc => ⟨bounds C CB x xc,(h x (bounds C CB x xc)).mp xc⟩,
        fun ⟨xd,na⟩ => (h x xd).mpr na⟩
    refine_pack ⟨⟨bounds,top,fun A AB => ?_,fun A C AB CB => ?_⟩,base,sub,fun A C AU CB => up A AU C CB,
      fun A AU => (proper A AU).imp fun _ h => h.1,fun A C AB CB d => ?_⟩
    · obtain_dep ⟨C,CB,h⟩ := diff A AB
      exact ⟨C,CB,diffRead CB h⟩
    · obtain_dep ⟨E,EB,h⟩ := inter A AB C CB
      exact ⟨E,EB,fun x => ⟨fun xe => (h x (bounds E EB x xe)).mp xe,
        fun xc => (h x (bounds A AB x xc.1)).mpr xc⟩⟩
    · rcases choose A AB with AU | ⟨C',CU,c⟩
      · exact .inl AU
      · have h := diffRead (sub C' CU) c
        exact .inr (up C' CU C CB (fun x xc => (d x).mpr ((h x).mp xc)))
  · intro U₀
    have fld := U₀.field
    refine_pack ⟨fld.bounds,fld.top,fun A AB => ?_,fun A AB C CB => (fld.inter A C AB CB).imp
      (fun _ h => ⟨h.1,fun x _ => h.2 x⟩),U₀.base,U₀.admissible,fun A AU C CB => U₀.upward A C AU CB,
      fun A AU => (U₀.proper A AU).imp fun _ h => ⟨h,trivial⟩,fun A AB => ?_⟩
    · obtain_dep ⟨C,CB,h⟩ := fld.diff A AB
      exact ⟨C,CB,fun x hx => (h x).trans (and_iff_right hx)⟩
    · obtain_dep ⟨C,CB,h⟩ := fld.diff A AB
      exact (U₀.decides A C AB CB h).elim Or.inl fun CU =>
        .inr ⟨C,CU,fun x hx => (h x).trans (and_iff_right hx)⟩

end YesMetaZFC.SetTheory.FilterZF

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Rt_trace0_d / rt_trace0_m (X D t R B A) in M using hE :=
  ⟪A ⊆ D ∧ ∀ s ∈ D, s ∈ A ↔ ∃ x ∈ X, rd_entry0_sat_l(s,x,t) ∧ rd_entry0_sat_l(x,B,R)⟫

theorem rt_trace0_delta_l {n} (X D t R B A : Term n) : (rt_trace0_m X D t R B A).IsDelta0 :=
  .conj (.atom _ _ _) (.forallMem _ (.iff (.mem _ _)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

variable (hE : Extensional M) in
set_predicate Rt_traces0_d / rt_traces0_m (Y X D t R S) in M using hE :=
  ⟪(∀ A ∈ S, ∃ B ∈ Y, Rt_trace0_d(X,D,t,R,B,A)) ∧
    ∀ B ∈ Y, ∃ A ∈ S, Rt_trace0_d(X,D,t,R,B,A)⟫

theorem rt_traces0_delta_l {n} (Y X D t R S : Term n) : (rt_traces0_m Y X D t R S).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rt_trace0_delta_l ..)))
    (.forallMem _ (.existsMem _ (rt_trace0_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem rt_trace0_iff_l {X D t R B A : M.Domain} (ft : Fn0_d D X t) :
    Rt_trace0_d X D t R B A ↔ Rt_trace_d I D t R B A := by
  constructor
  · rintro ⟨sub,read⟩ s
    refine ⟨fun sa => ⟨sub s sa,?_⟩,?_⟩
    · obtain_dep ⟨x,_,sx,xb⟩ := (read s (sub s sa)).mp sa
      exact ⟨x,sx,xb⟩
    · rintro ⟨sd,x,sx,xb⟩
      exact (read s sd).mpr ⟨x,(ft.bound_l sx).2,sx,xb⟩
  · intro h
    refine ⟨fun s sa => ((h s).mp sa).1,fun s sd => ⟨?_,?_⟩⟩
    · intro sa
      obtain_dep ⟨_,x,sx,xb⟩ := (h s).mp sa
      exact ⟨x,(ft.bound_l sx).2,sx,xb⟩
    · rintro ⟨x,_,sx,xb⟩
      exact (h s).mpr ⟨sd,x,sx,xb⟩

/-- 双向覆盖确保候选族恰为给定原对象族的实际坐标迹。 -/
theorem rt_traces0_iff_l {Y X D t R S : M.Domain} (ft : Fn0_d D X t) :
    Rt_traces0_d Y X D t R S ↔ ∀ A, M.mem A S ↔ ∃ B, M.mem B Y ∧ Rt_trace_d I D t R B A := by
  constructor
  · intro h A
    refine ⟨fun a => (h.1 A a).imp fun _ h => ⟨h.1,(rt_trace0_iff_l Z ft).mp h.2⟩,?_⟩
    rintro ⟨B,b,trace⟩
    obtain_dep ⟨C,cs,hc⟩ := h.2 B b
    have tr := (rt_trace0_iff_l Z ft).mp hc
    exact (Z.1.eq_of_same_members C A (fun x => (tr x).trans (trace x).symm)) ▸ cs
  · intro h
    refine ⟨fun A a => ((h A).mp a).imp fun _ t => ⟨t.1,(rt_trace0_iff_l Z ft).mpr t.2⟩,fun B b => ?_⟩
    obtain_dep ⟨A,trace⟩ := rt_trace_exists_l I Z D t R B
    exact ⟨A,(h A).mpr ⟨B,b,trace⟩,(rt_trace0_iff_l Z ft).mpr trace⟩

end YesMetaZFC.SetTheory.Internal
