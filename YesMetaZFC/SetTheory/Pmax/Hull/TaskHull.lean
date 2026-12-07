import YesMetaZFC.SetTheory.Pmax.Hull.MeasuredExtension
import YesMetaZFC.SetTheory.Ord.Recursion

section _merged_0_TaskChoice
/-! # 任意实际测度任务的统一后继选择 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨A,prod⟩ := ZF.exists_cartesianProduct Z I τ U
  let ρ : Env M 10 := ⟨fun i => [G,X₀,C,R,H,c,Q,P,μ,ω].get i,fun _ => X₀⟩
  let φ : BinarySchema 10 := {code := closedₛ (mh_next_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat u Y : φ.denote ρ u Y ↔ Mh_next_d Z ω μ P Q c H R C X₀ G u Y := readₛ mh_next_sat_l Z ..
  have inside {X} (h : Mh_hull_d Z ω μ c H R C X₀ X) : M.mem X U := by
    obtain_dep ⟨_,d,S,sub,_,_,_⟩ := h
    exact (power X).mpr sub.subset
  obtain_dep ⟨D,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := A) (Y := U) (by
    intro u hu
    obtain_dep ⟨i,it,X,_,iu⟩ := (prod u).mp hu
    by_cases h : Mh_hull_d Z ω μ c H R C X₀ X
    · obtain_dep ⟨old,d,S,sub,elem,⟨j,size⟩,trace⟩ := h
      obtain_dep ⟨p,_,ip⟩ := fG.2.2 i it
      obtain_dep ⟨T,x,px,fx,measured⟩ := tasks i p ip
      obtain_dep ⟨Y,e,V,b,q,sy,ey,xy,small,same,fb,fq,zip,_,nodes⟩ :=
        mh_measured_extension_l CM hw reg wχ hH model sub elem (old ω wX) (old P pX) (old Q qX) (old C cX)
          realWords (fun s hs => old s (oldWords s hs)) (fun U hU => old U (oldPool U hU))
          pair words fx measured pool inf μσ νσ size smallC
      have good : Mh_hull_d Z ω μ c H R C X₀ Y :=
        ⟨fun x hx => xy x (old x hx),e,V,sy,ey,small,fun y hy =>
          ⟨fun h => (trace y hy).mp ((same y).mp ⟨h,hy⟩).1,
            fun h => ((same y).mpr ⟨(trace y hy).mpr h,hy⟩).1⟩⟩
      have capture : Mh_capture_d ω P Q T x Y := ⟨b,q,fb,fq,zip,fun n nw => by
        obtain_dep ⟨t,tY,tT,tr⟩ := nodes n nw
        have ft := tr.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) fq) ((hw.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset nw)
        exact ⟨t,tY,tT,fn0_of_function_l (ZF.modelsKP Z) ft,(ds_restrict_iff_l I ft (fn0_function_l (ZF.modelsKP Z) fq).1).mp tr⟩⟩
      exact ⟨Y,inside good,(sat u Y).mpr ⟨i,X,iu,.inl
        ⟨⟨old,d,S,sub,elem,⟨j,size⟩,trace⟩,good,xy,p,T,x,ip,px,capture⟩⟩⟩
    · exact ⟨X₀,inside base,(sat u X₀).mpr ⟨i,X,iu,.inr ⟨h,rfl⟩⟩⟩)
  exact ⟨A,D,prod,fn,fun u Y h => (sat u Y).mp (read u Y h)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TaskChoice

section _merged_1_TaskRecursion
/-! # 实际任务表上的序数递归 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Mh_past_d / mh_past_m (B g X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ B ∨ ∃ j V, rd_entry0_sat_l(j,V,g) ∧ x ∈ V⟫

private set_predicate Mh_drive_d / mh_drive_m (B D g Y) in M :=
  ⟪∃ i X u, (∀ j, j ∈ i ↔ ∃ V, rd_entry0_sat_l(j,V,g)) ∧
    Mh_past_d(B,g,X) ∧ kpair0_sat_l(u,i,X) ∧ rd_entry0_sat_l(u,Y,D)⟫

theorem mh_past_exists_l {a B g U : M.Domain} (fn : M.IsSetFunctionFromTo I g a U) :
    ∃ X, Mh_past_d B g X := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨E,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨V,un⟩ := KP.exists_union kp E
  obtain_dep ⟨X,h⟩ := KP.exists_unionOfTwo kp B V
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
    obtain_dep ⟨_,_,u,_,_,_,uy⟩ := (sat g Y).mp h
    exact choice.output_mem_of_pairMember uy
  have functional : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) τ U := by
    rintro g ⟨_,i,it,_,fn⟩
    obtain_dep ⟨X,past⟩ := mh_past_exists_l Z (a := i) fn
    have xU := (power X).mpr (fun x hx => ((past x).mp hx).elim ((power B).mp bU x)
      (fun ⟨j,V,jv,h⟩ => (power V).mp (fn.output_mem_of_pairMember jv) x h))
    obtain_dep ⟨u,iu⟩ := (I).total i X
    obtain_dep ⟨Y,_,uy⟩ := choice.2.2 u ((prod u).mpr ⟨i,it,X,xU,iu⟩)
    refine ⟨Y,(sat g Y).mpr ⟨i,X,u,fn.2.1,past,iu,uy⟩,?_⟩
    intro V hv
    obtain_dep ⟨j,X',u',domain,past',ju',uv⟩ := (sat g V).mp hv
    have je := Z.1.eq_of_same_members j i (fun a => (domain a).trans (fn.2.1 a).symm)
    subst j
    have eq := Z.1.eq_of_same_members X' X fun x => (past' x).trans (past x).symm
    subst X'
    have eq := kpair_unique_l M Z.1 ju' iu
    exact choice.1.2 u V Y (eq ▸ uv) uy
  obtain_dep ⟨G,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ oτ oτ (.inl rfl) functional into
  have fn := run.1.2
  refine ⟨G,fn,fun i Y iY => ?_⟩
  have it := fn.input_mem_of_pairMember iY
  obtain_dep ⟨g,rest,step⟩ := run.2 i it Y iY
  have fg := rest.isSetFunctionFromTo fn (oτ.transitive.memberSubset it)
  obtain_dep ⟨j,X,u,d,past,ju,uy⟩ := (sat g Y).mp step
  have eq := Z.1.eq_of_same_members j i (fun a => (d a).trans (fg.2.1 a).symm)
  exact_pack ⟨g,X,u,rest,past,eq ▸ ju,uy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TaskRecursion

section _merged_2_TaskHull
/-! # 实际任务序列的统一测度扩壳 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (Z₀ : M.Models ZF)
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

private set_predicate Mh_stage_d / mh_stage_m (ω μ c H R C B P Q G L i) in M using Z₀, Z₀.1 :=
  ⟪∀ Y, rd_entry0_sat_l(i,Y,L) → Mh_hull_d(ω,μ,c,H,R,C,B,Y) ∧ Mh_task_capture_d(ω,P,Q,G,i,Y) ∧
    ∀ j ∈ i, ∀ X, rd_entry0_sat_l(j,X,L) → X ⊆ Y⟫

end

/-- 初始壳和递增的严格前驱壳取并时，低片段的迹及原大小界都保持。 -/
private theorem mh_past_hull_l {ω μ c H R C B a g U Y : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (model : Smdl_d I c H R)
    (base : Mh_hull_d Z ω μ c H R C B B) (oa : M.IsOrdinal a) (am : M.MemberSubset a μ)
    (fn : M.IsSetFunctionFromTo I g a U) (past : Mh_past_d B g Y)
    (rows : ∀ i X, Rd_entry_d i X g → Mh_hull_d Z ω μ c H R C B X)
    (mono : ∀ i j X Y, M.mem i j → Rd_entry_d i X g → Rd_entry_d j Y g → M.MemberSubset X Y) :
    Mh_hull_d Z ω μ c H R C B Y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨V,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨E,ins⟩ := KP.exists_insert kp V B
  have bE := (ins B).mpr (.inr rfl)
  have atlas X (xE : M.mem X E) : Mh_hull_d Z ω μ c H R C B X :=
    ((ins X).mp xE).elim (fun h => ((range X).mp h).elim fun i h => rows i X h) (fun eq => eq.symm ▸ base)
  have union : M.IsUnionOf Y E := fun y => (past y).trans ⟨fun h => h.elim
    (fun by₀ => ⟨B,bE,by₀⟩) (fun ⟨i,X,ix,xy⟩ => ⟨X,(ins X).mpr (.inl ((range X).mpr ⟨i,ix⟩)),xy⟩),
    fun ⟨X,xE,xy⟩ => ((ins X).mp xE).elim
      (fun h => .inr (((range X).mp h).imp fun i ix => ⟨X,ix,xy⟩)) (fun eq => .inl (eq ▸ xy))⟩
  have directed X Y (xE : M.mem X E) (yE : M.mem Y E) :
      ∃ W, M.mem W E ∧ M.MemberSubset X W ∧ M.MemberSubset Y W := by
    rcases (ins X).mp xE with hx | eq
    · rcases (ins Y).mp yE with hy | eq
      · obtain_dep ⟨i,ix⟩ := (range X).mp hx
        obtain_dep ⟨j,jy⟩ := (range Y).mp hy
        rcases oa.wellOrder.linear.compare i (fn.input_mem_of_pairMember ix) j (fn.input_mem_of_pairMember jy) with he | lt | gt
        · have e := fn.1.2 j X Y ((Z.1.eq_of_same_members i j he) ▸ ix) jy
          exact ⟨Y,yE,fun _ hx => e ▸ hx,fun _ h => h⟩
        · exact ⟨Y,yE,mono i j X Y lt ix jy,fun _ h => h⟩
        · exact ⟨X,xE,fun _ h => h,mono j i Y X gt jy ix⟩
      · exact ⟨X,xE,fun _ h => h,eq.symm ▸ (atlas X xE).1⟩
    · exact ⟨Y,yE,eq.symm ▸ (atlas Y yE).1,fun _ h => h⟩
  obtain_dep ⟨d,S,sub,elem⟩ := mh_elementary_union_l I Z hw model ⟨B,bE⟩ union directed (fun X h => by
    obtain_dep ⟨_,d,S,sub,elem,_,_⟩ := atlas X h
    exact ⟨d,S,sub,elem⟩)
  have fV : M.IsSetFunctionFromTo I g a V := ⟨fn.1,fn.2.1,fun i hi =>
    (fn.2.2 i hi).imp fun X h => ⟨(range X).mpr ⟨i,h.2⟩,h.2⟩⟩
  obtain_dep ⟨h,hi⟩ := ZFC.surjection_bound_l I CM fV (fun X h => ((range X).mp h).imp fun i ix =>
    ⟨fn.input_mem_of_pairMember ix,ix⟩)
  obtain_dep ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I am
  have eμ := ZF.infinite_insert_l I Z hw inf (ZF.exists_compositionInjection Z I hi ji) ins
  have size := ZFC.infinite_union_l I CM hw inf eμ union (fun X hx => by
    obtain_dep ⟨_,_,_,_,_,size,_⟩ := atlas X hx
    exact size)
  refine_pack ⟨fun x hx => (past x).mpr (.inl hx),d,S,sub,elem,size,fun x xc => ⟨?_,fun hx => (past x).mpr (.inl hx)⟩⟩
  intro hx
  rcases (past x).mp hx with h | ⟨i,X,ix,h⟩
  · exact h
  · obtain_dep ⟨_,_,_,_,_,_,trace⟩ := rows i X ix
    exact (trace x xc).mp h

/-- 给定不超过原大小界的实际任务表，在同一好壳中同时捕获每项任务的一条分支。
    递归长度、前驱并和选取图全是背景中的集合。 -/
theorem mh_task_hull_l {ω χ H c R B P Q F U_t L C σ μ ν k τ J G : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (base : Mh_hull_d Z ω μ c H R C B B)
    (wB : M.mem ω B) (pB : M.mem P B) (qB : M.mem Q B) (cB : M.mem C B)
    (realWords : Fseq_space_d I ω ω L) (oldWords : M.MemberSubset L B) (oldPool : M.MemberSubset U_t B)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F)
    (pool : Rq_complete_pool_d ω P σ U_t)
    (inf : M.IsInfiniteCardinal I ω μ) (μσ : M.mem μ σ) (νσ : M.mem ν σ)
    (smallC : M.IsSetInjectionFromTo I k C ν) (oτ : M.IsOrdinal τ) (τμ : M.MemberSubset τ μ)
    (fG : M.IsSetFunctionFromTo I G τ J)
    (tasks : ∀ i p, Rd_entry_d i p G → ∃ T x, KPair_d M p T x ∧ Fn0_d ω ω x ∧ Td_measured_projection_d ω P Q T U_t x) :
    ∃ U K Y, M.IsPowerSetOf U H ∧ M.IsSetFunctionFromTo I K τ U ∧ Mh_past_d B K Y ∧
      Mh_hull_d Z ω μ c H R C B Y ∧ ∀ i, M.mem i τ → Mh_task_capture_d ω P Q G i Y := by
  obtain_dep ⟨U,power⟩ := ZF.exists_powerSet Z H
  have bU : M.mem B U := by
    obtain_dep ⟨_,_,_,sub,_,_,_⟩ := base
    exact (power B).mpr sub.subset
  obtain_dep ⟨A,D,prod,choice,read⟩ := mh_task_choice_l CM hw reg wχ hH model base wB pB qB cB realWords oldWords
    oldPool pair words pool inf μσ νσ smallC fG tasks power
  obtain_dep ⟨K,fn,run⟩ := mh_task_run_l Z oτ power bU prod choice
  let ρ : Env M 11 := ⟨fun i => [K,G,Q,P,B,C,R,H,c,μ,ω].get i,fun _ => B⟩
  let ψ : UnarySchema 11 := {code := closedₛ (mh_stage_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : ψ.denote ρ i ↔ Mh_stage_d Z ω μ c H R C B P Q G K i := readₛ mh_stage_sat_l Z ..
  have all (i : M.Domain) : Mh_stage_d Z ω μ c H R C B P Q G K i := by
    apply (sat i).mp (ZF.mem_ind_l M Z I ψ ρ ?_ i)
    intro i ih
    apply (sat i).mpr
    intro Y iy
    have it := fn.input_mem_of_pairMember iy
    have oi := oτ.mem it
    obtain_dep ⟨g,X,u,rest,past,iu,uy⟩ := run i Y iy
    have fg := rest.isSetFunctionFromTo fn (oτ.transitive.memberSubset it)
    have ij {j V} (jv : Rd_entry_d j V g) := (rest.2 j V).mp jv
    have good := mh_past_hull_l CM hw inf model.1 base oi (fun j hj => τμ j (oτ.transitive i it j hj)) fg past
      (fun j V jv => ((sat j).mp (ih j (ij jv).1) V (ij jv).2).1)
      (fun j k V W jk jv kw => ((sat k).mp (ih k (ij kw).1) W (ij kw).2).2.2 j jk V (ij jv).2)
    obtain_dep ⟨j,X',pair,next⟩ := read u Y uy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair iu
    rcases next with ⟨_,hY,xy,cap⟩ | ⟨bad,_⟩
    · refine ⟨hY,cap,fun j ji V jv v hv => xy v ((past v).mpr (.inr ⟨j,V,?_,hv⟩))⟩
      exact (rest.2 j V).mpr ⟨ji,jv⟩
    · exact (bad good).elim
  obtain_dep ⟨Y,past⟩ := mh_past_exists_l Z fn
  have hY := mh_past_hull_l CM hw inf model.1 base oτ τμ fn past
    (fun i X ix => (all i X ix).1) (fun i j X Y h ix jy => (all j Y jy).2.2 i h X ix)
  refine_pack ⟨U,K,Y,power,fn,past,hY,fun i it => ?_⟩
  obtain_dep ⟨V,_,iv⟩ := fn.2.2 i it
  obtain_dep ⟨p,T,x,ip,px,b,q,fb,fq,zip,cap⟩ := (all i V iv).2.1
  refine_pack ⟨p,T,x,ip,px,b,q,fb,fq,zip,fun n nw => ?_⟩
  obtain_dep ⟨t,tV,tT,ft,tq⟩ := cap n nw
  exact ⟨t,(past t).mpr (.inr ⟨i,V,iv,tV⟩),tT,ft,tq⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_TaskHull
