import YesMetaZFC.SetTheory.Pmax.Hull.TaskChoice
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # 实际任务表上的序数递归 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Mh_past_d / mh_past_m (B g X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ B ∨ ∃ j V, rd_entry0_sat_l(j,V,g) ∧ x ∈ V⟫

private set_predicate Mh_drive_d / mh_drive_m (B D g Y) in M :=
  ⟪∃ i X u, (∀ j, j ∈ i ↔ ∃ V, rd_entry0_sat_l(j,V,g)) ∧
    Mh_past_d(B,g,X) ∧ kpair0_sat_l(u,i,X) ∧ rd_entry0_sat_l(u,Y,D)⟫

theorem mh_past_exists_l {a B g U : M.Domain} (fn : M.IsSetFunctionFromTo I g a U) :
    ∃ X, Mh_past_d B g X := by
  let kp := ZF.modelsKP Z
  obtain ⟨E,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain ⟨V,un⟩ := KP.exists_union kp E
  obtain ⟨X,h⟩ := KP.exists_unionOfTwo kp B V
  exact ⟨X,fun x => (h x).trans (or_congr Iff.rfl ((un x).trans
    ⟨fun ⟨Y,hY,xy⟩ => ((range Y).mp hY).imp (fun i hi => ⟨Y,hi,xy⟩),
     fun ⟨i,Y,iy,xy⟩ => ⟨Y,(range Y).mpr ⟨i,iy⟩,xy⟩⟩))⟩

/-- 每一步读取严格前驱的并，并用序数索引命中已经选定的实际后继图。 -/
theorem mh_task_run_l {τ H U B A D : M.Domain} (oτ : M.IsOrdinal τ)
    (power : M.IsPowerSetOf U H) (bU : M.mem B U) (prod : M.IsCartesianProduct I A τ U)
    (choice : M.IsSetFunctionFromTo I D A U) :
    ∃ G, M.IsSetFunctionFromTo I G τ U ∧ ∀ i Y, Rd_entry_d i Y G →
      ∃ g X u, M.IsRestrictionOf I g G i ∧ Mh_past_d B g X ∧ KPair_d M u i X ∧ Rd_entry_d u Y D := by
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => D),fun _ => B⟩
  let φ : BinarySchema 2 := {code := closedₛ mh_drive_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat g Y : φ.denote ρ g Y ↔ Mh_drive_d B D g Y := readₛ mh_drive_sat_l Z.1 ..
  have into : M.MapsSequencesInBelowInto I (φ.denote ρ) τ U := by
    intro g Y _ h
    obtain ⟨_,_,u,_,_,_,uy⟩ := (sat g Y).mp h
    exact choice.output_mem_of_pairMember uy
  have functional : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) τ U := by
    rintro g ⟨_,i,it,_,fn⟩
    obtain ⟨X,past⟩ := mh_past_exists_l Z (a := i) fn
    have xU := (power X).mpr (fun x hx => ((past x).mp hx).elim ((power B).mp bU x)
      (fun ⟨j,V,jv,h⟩ => (power V).mp (fn.output_mem_of_pairMember jv) x h))
    obtain ⟨u,iu⟩ := (I).total i X
    obtain ⟨Y,_,uy⟩ := choice.2.2 u ((prod u).mpr ⟨i,it,X,xU,iu⟩)
    refine ⟨Y,(sat g Y).mpr ⟨i,X,u,fn.2.1,past,iu,uy⟩,?_⟩
    intro V hv
    obtain ⟨j,X',u',domain,past',ju',uv⟩ := (sat g V).mp hv
    have je := Z.1.eq_of_same_members j i (fun a => (domain a).trans (fn.2.1 a).symm)
    subst j
    have eq := Z.1.eq_of_same_members X' X fun x => (past' x).trans (past x).symm
    subst X'
    have eq := kpair_unique_l M Z.1 ju' iu
    exact choice.1.2 u V Y (eq ▸ uv) uy
  obtain ⟨G,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ oτ oτ (.inl rfl) functional into
  have fn := run.1.2
  refine ⟨G,fn,fun i Y iY => ?_⟩
  have it := fn.input_mem_of_pairMember iY
  obtain ⟨g,rest,step⟩ := run.2 i it Y iY
  have fg := rest.isSetFunctionFromTo fn (oτ.transitive.memberSubset it)
  obtain ⟨j,X,u,d,past,ju,uy⟩ := (sat g Y).mp step
  have eq := Z.1.eq_of_same_members j i (fun a => (d a).trans (fg.2.1 a).symm)
  exact ⟨g,X,u,rest,past,eq ▸ ju,uy⟩

end YesMetaZFC.SetTheory.Pmax
