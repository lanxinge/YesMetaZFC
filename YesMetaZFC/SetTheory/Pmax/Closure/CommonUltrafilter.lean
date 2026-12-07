import YesMetaZFC.SetTheory.Pmax.Closure.CommonRun
import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleSeed
import YesMetaZFC.SetTheory.RelationChain

/-! # 含实际正集种子的共同正规超滤子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal FilterZF
universe u
variable {M : Structure.{u}}

/-- 一条决定性下降列同时完成所有布尔与回归任务。
    原列的向上闭包给出共同正规超滤子，并保留指定种子。 -/
theorem cl_common_ultra_l (K : M.Models KP) (sep : Sep_schema_d M) {ω X κ J p : M.Domain} (hw : M.IsOmega ω)
    (count : M.CardinalLessOrEqual (kp_pair_l K) X ω) (id : Cl_union_ideal_d X κ J)
    (pX : M.mem p X) (pPos : Id_pos_d κ J p) :
    ∃ U, M.mem p U ∧ M.MemberSubset U X ∧ Sf_ultra_d X κ U ∧ Cl_normal_d X κ U ∧
      ∀ A, M.mem A J → ¬ M.mem A U := by
  obtain_dep ⟨P,power,field⟩ := source_field_exists_l K id.closed id.critical_mem
  let φ : Delta0UnarySchema 1 := {code := .neg (.mem 0 1),delta0 := .neg (.mem ..)}
  let ρ : Env M 1 := ⟨fun _ => J,fun _ => J⟩
  obtain_dep ⟨Q,cut⟩ := KP.separation_exists_d K φ ρ P
  have pos A : M.mem A Q ↔ M.mem A P ∧ ¬ M.mem A J := cut A
  have pQ := (pos p).mpr ⟨(power p).mpr ⟨pX,pPos.1⟩,pPos.2⟩
  have kQ := (pos κ).mpr ⟨field.top,id.proper⟩
  obtain_dep ⟨e,ef,enum⟩ := co_stage_enum_kp_l K count pX
  have onto a (ax : M.mem a X) : ∃ n, Rd_entry_d n a e := by
    exact (enum a ax).imp fun _ h => h.2
  obtain_dep ⟨f,ff,first,step⟩ := cl_common_run_l K sep hw id power field pos ef onto pQ
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 5)) (Formula.subset .newest (.bound 2))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.atom ..))) }
  let η : Env M 3 := ⟨fun i => [ω,Q,f].get i,fun _ => p⟩
  obtain_dep ⟨U,u⟩ := KP.separation_exists_d K ψ η Q
  have read A : M.mem A U ↔ M.mem A Q ∧ ∃ i, M.mem i ω ∧ ∃ B, M.mem B Q ∧
      Rd_entry_d i B f ∧ M.MemberSubset B A := by
    refine (u A).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l K.1,
      Formula.satisfies_subset_iff]
    rfl
  have includes {i q} (iq : Rd_entry_d i q f) : M.mem q U :=
    (read q).mpr ⟨(ff.bound_l iq).2,i,(ff.bound_l iq).1,q,(ff.bound_l iq).2,iq,fun _ h => h⟩
  obtain_dep ⟨z,hz,_⟩ := hw.1.1
  have zp := first z hz
  have pU := includes zp
  have uQ {A} (au : M.mem A U) := ((read A).mp au).1
  have uP {A} (au : M.mem A U) := ((pos A).mp (uQ au)).1
  have inSource : M.MemberSubset U X := fun A au => ((power A).mp (uP au)).1
  have avoid A (aj : M.mem A J) (au : M.mem A U) : False := ((pos A).mp (uQ au)).2 aj
  let χ : BinarySchema 0 := {code := closedₛ Formula.subset .newest (.bound 1)}
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => p⟩
  have sat A B : χ.denote ξ A B ↔ M.MemberSubset B A := readₛ Formula.satisfies_subset_iff ..
  have chain i j A B (ij : M.mem i j) (iA : Rd_entry_d i A f) (jB : Rd_entry_d j B f) : M.MemberSubset B A :=
    (sat A B).mp (ZF.rel_chain_of_l (kp_pair_l K) K.1 sep χ ξ hw (fn0_function_l K ff)
      (fun A B C _ _ _ ba cb => (sat A C).mpr fun x hx => (sat A B).mp ba x ((sat B C).mp cb x hx))
      (fun i j A B succ iA jB => (sat A B).mpr (step i j A B succ iA jB).1) i j A B ij iA jB)
  have base : Base_d (ℳ := M) κ U := by
    refine ⟨fun A h => field.bounds A (uP h),
      (read κ).mpr ⟨kQ,z,(ff.bound_l zp).1,p,pQ,zp,field.bounds p ((pos p).mp pQ).1⟩,?_⟩
    intro A B aU bU
    obtain_dep ⟨_,i,iw,q,_,iq,qa⟩ := (read A).mp aU
    obtain_dep ⟨_,j,jw,r,_,jr,rb⟩ := (read B).mp bU
    rcases (hw.isOrdinal K).wellOrder.linear.compare i iw j jw with eq | ij | ji
    · have eq := K.1.eq_of_same_members i j eq
      subst j
      have qr := (fn0_function_l K ff).1.2 i q r iq jr
      exact ⟨r,includes jr,qr ▸ qa,rb⟩
    · exact ⟨r,includes jr,fun x hx => qa x (chain i j q r ij iq jr x hx),rb⟩
    · exact ⟨q,includes iq,qa,fun x hx => rb x (chain j i r q ji jr iq x hx)⟩
  have proper A (au : M.mem A U) : ∃ x, M.mem x A := by
    apply Classical.byContradiction
    intro nA
    obtain_dep ⟨o,oj,ho⟩ := id.empty
    have eq := K.1.eq_of_same_members o A (fun x => iff_of_false (ho x) (fun xa => nA ⟨x,xa⟩))
    exact avoid A (eq ▸ oj) au
  have up A B (au : M.mem A U) (bX : M.mem B X) (bκ : M.MemberSubset B κ)
      (sub : M.MemberSubset A B) : M.mem B U := by
    have bQ := (pos B).mpr ⟨(power B).mpr ⟨bX,bκ⟩,
      fun bj => avoid A (id.down B A bj (inSource A au) sub) au⟩
    obtain_dep ⟨_,i,iw,q,qQ,iq,qa⟩ := (read A).mp au
    exact (read B).mpr ⟨bQ,i,iw,q,qQ,iq,fun x hx => sub x (qa x hx)⟩
  have task a (ax : M.mem a X) : ∃ b, M.mem b U ∧ Cl_task_d X κ a b := by
    obtain_dep ⟨n,na⟩ := onto a ax
    have nw := (ef.bound_l na).1
    obtain_dep ⟨j,succ,jw⟩ := hw.1.2 n nw
    obtain_dep ⟨q,_,nq⟩ := ff.2.1 n nw
    obtain_dep ⟨b,_,jb⟩ := ff.2.1 j jw
    exact ⟨b,includes jb,(step n j q b succ nq jb).2 a na⟩
  refine_pack ⟨U,pU,inSource,⟨base,proper,up,?_⟩,?_,avoid⟩
  · intro A B ax ak bx comp
    obtain_dep ⟨q,qu,dec⟩ := task A ax
    rcases dec.1 ak with sub | disjoint
    · exact .inl (up q A qu ax ak sub)
    · exact .inr (up q B qu bx (fun x hx => ((comp x).mp hx).1)
        (fun x hx => (comp x).mpr ⟨base.bounds q qu x hx,disjoint x hx⟩))
  · intro A r au rx rf reg
    obtain_dep ⟨q,qu,decision⟩ := task r rx
    rcases decision.2 A (inSource A au) (base.bounds A au) rf (fun x _ y _ xy => reg x y xy) with miss | hit
    · obtain_dep ⟨B,bU,ba,bq⟩ := base.meet A q au qu
      obtain_dep ⟨x,hx⟩ := proper B bU
      exact (miss x (bq x hx) (ba x hx)).elim
    · obtain_dep ⟨y,yk,on⟩ := hit
      exact_pack ⟨y,yk,q,qu,fun x hx => (on x hx).1,fun x hx => (on x hx).2⟩

variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 直接消费相容行表、理想表和任意实际行内正集，构造引理 7.1 的原超滤子。 -/
theorem cl_chain_seed_ultra_l {ω α T G X κ p : M.Domain}
    (sep : Sep_schema_d M) (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual I X ω)
    (oa : M.IsOrdinal α) (fn : M.IsSetFunction I T) (dom : M.IsDomainOf I α T)
    (ig : M.IsSetFunction I G) (gd : M.IsDomainOf I α G)
    (union : ∀ x, M.mem x X ↔ ∃ i, M.mem i α ∧ ∃ D, Rd_entry_d i D T ∧ M.mem x D)
    (nested : ∀ i j D E, M.mem i j → Rd_entry_d i D T → Rd_entry_d j E T → M.MemberSubset D E)
    (model : ∀ i D J, Rd_entry_d i D T → Rd_entry_d i J G → Cl_ideal_row_d K κ D J)
    (compatible : ∀ i j D J L, M.mem i j → Rd_entry_d i D T → Rd_entry_d i J G → Rd_entry_d j L G →
      ∀ A, M.mem A D → (M.mem A J ↔ M.mem A L))
    {i D J : M.Domain} (iD : Rd_entry_d i D T) (iJ : Rd_entry_d i J G)
    (pd : M.mem p D) (positive : Id_pos_d κ J p) :
    ∃ L U, (∀ A, M.mem A L ↔ ∃ j V, Rd_entry_d j V G ∧ M.mem A V) ∧
      M.mem p U ∧ M.MemberSubset U X ∧ Sf_ultra_d X κ U ∧ Cl_normal_d X κ U ∧
      ∀ j V A, Rd_entry_d j V G → M.mem A V → ¬ M.mem A U := by
  have ia := (dom i).mpr ⟨D,iD⟩
  obtain_dep ⟨L,ideal,read,trace⟩ := cl_chain_union_ideal_l K oa ⟨i,ia⟩ fn dom ig gd union nested model compatible
  obtain_dep ⟨U,pu,sub,ultra,normal,avoid⟩ := cl_common_ultra_l K sep hw count ideal
    ((union p).mpr ⟨i,ia,D,iD,pd⟩) ⟨positive.1,fun h => positive.2 ((trace i D J p iD iJ pd).mp h)⟩
  exact_pack ⟨L,U,read,pu,sub,ultra,normal,fun j V A jv av => avoid A ((read A).mpr ⟨j,V,jv,av⟩)⟩

end YesMetaZFC.SetTheory.Pmax
