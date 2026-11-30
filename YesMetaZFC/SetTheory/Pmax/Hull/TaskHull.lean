import YesMetaZFC.SetTheory.Pmax.Hull.TaskRecursion

/-! # 实际任务序列的统一测度扩壳 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (Z₀ : M.Models ZF)
local notation "I₀" => kp_pair_l (ZF.modelsKP Z₀)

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
  obtain ⟨V,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain ⟨E,ins⟩ := KP.exists_insert kp V B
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
      · obtain ⟨i,ix⟩ := (range X).mp hx
        obtain ⟨j,jy⟩ := (range Y).mp hy
        rcases oa.wellOrder.linear.compare i (fn.input_mem_of_pairMember ix) j (fn.input_mem_of_pairMember jy) with he | lt | gt
        · have e := fn.1.2 j X Y ((Z.1.eq_of_same_members i j he) ▸ ix) jy
          exact ⟨Y,yE,fun _ hx => e ▸ hx,fun _ h => h⟩
        · exact ⟨Y,yE,mono i j X Y lt ix jy,fun _ h => h⟩
        · exact ⟨X,xE,fun _ h => h,mono j i Y X gt jy ix⟩
      · exact ⟨X,xE,fun _ h => h,eq.symm ▸ (atlas X xE).1⟩
    · exact ⟨Y,yE,eq.symm ▸ (atlas Y yE).1,fun _ h => h⟩
  obtain ⟨d,S,sub,elem⟩ := mh_elementary_union_l I Z hw model ⟨B,bE⟩ union directed (fun X h => by
    obtain ⟨_,d,S,sub,elem,_,_⟩ := atlas X h
    exact ⟨d,S,sub,elem⟩)
  have fV : M.IsSetFunctionFromTo I g a V := ⟨fn.1,fn.2.1,fun i hi =>
    (fn.2.2 i hi).imp fun X h => ⟨(range X).mpr ⟨i,h.2⟩,h.2⟩⟩
  obtain ⟨h,hi⟩ := ZFC.surjection_bound_l I CM fV (fun X h => ((range X).mp h).imp fun i ix =>
    ⟨fn.input_mem_of_pairMember ix,ix⟩)
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I am
  have eμ := ZF.infinite_insert_l I Z hw inf (ZF.exists_compositionInjection Z I hi ji) ins
  have size := ZFC.infinite_union_l I CM hw inf eμ union (fun X hx => by
    obtain ⟨_,_,_,_,_,size,_⟩ := atlas X hx
    exact size)
  refine ⟨fun x hx => (past x).mpr (.inl hx),d,S,sub,elem,size,fun x xc => ⟨?_,fun hx => (past x).mpr (.inl hx)⟩⟩
  intro hx
  rcases (past x).mp hx with h | ⟨i,X,ix,h⟩
  · exact h
  · obtain ⟨_,_,_,_,_,_,trace⟩ := rows i X ix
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
  obtain ⟨U,power⟩ := ZF.exists_powerSet Z H
  have bU : M.mem B U := by
    obtain ⟨_,_,_,sub,_,_,_⟩ := base
    exact (power B).mpr sub.subset
  obtain ⟨A,D,prod,choice,read⟩ := mh_task_choice_l CM hw reg wχ hH model base wB pB qB cB realWords oldWords
    oldPool pair words pool inf μσ νσ smallC fG tasks power
  obtain ⟨K,fn,run⟩ := mh_task_run_l Z oτ power bU prod choice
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
    obtain ⟨g,X,u,rest,past,iu,uy⟩ := run i Y iy
    have fg := rest.isSetFunctionFromTo fn (oτ.transitive.memberSubset it)
    have ij {j V} (jv : Rd_entry_d j V g) := (rest.2 j V).mp jv
    have good := mh_past_hull_l CM hw inf model.1 base oi (fun j hj => τμ j (oτ.transitive i it j hj)) fg past
      (fun j V jv => ((sat j).mp (ih j (ij jv).1) V (ij jv).2).1)
      (fun j k V W jk jv kw => ((sat k).mp (ih k (ij kw).1) W (ij kw).2).2.2 j jk V (ij jv).2)
    obtain ⟨j,X',pair,next⟩ := read u Y uy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair iu
    rcases next with ⟨_,hY,xy,cap⟩ | ⟨bad,_⟩
    · refine ⟨hY,cap,fun j ji V jv v hv => xy v ((past v).mpr (.inr ⟨j,V,?_,hv⟩))⟩
      exact (rest.2 j V).mpr ⟨ji,jv⟩
    · exact (bad good).elim
  obtain ⟨Y,past⟩ := mh_past_exists_l Z fn
  have hY := mh_past_hull_l CM hw inf model.1 base oτ τμ fn past
    (fun i X ix => (all i X ix).1) (fun i j X Y h ix jy => (all j Y jy).2.2 i h X ix)
  refine ⟨U,K,Y,power,fn,past,hY,fun i it => ?_⟩
  obtain ⟨V,_,iv⟩ := fn.2.2 i it
  obtain ⟨p,T,x,ip,px,b,q,fb,fq,zip,cap⟩ := (all i V iv).2.1
  refine ⟨p,T,x,ip,px,b,q,fb,fq,zip,fun n nw => ?_⟩
  obtain ⟨t,tV,tT,ft,tq⟩ := cap n nw
  exact ⟨t,(past t).mpr (.inr ⟨i,V,iv,tV⟩),tT,ft,tq⟩

end YesMetaZFC.SetTheory.Pmax
