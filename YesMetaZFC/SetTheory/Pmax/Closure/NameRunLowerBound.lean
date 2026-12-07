import YesMetaZFC.SetTheory.Pmax.Closure.NameRunNative
import YesMetaZFC.SetTheory.Pmax.Closure.NameRunParameter
import YesMetaZFC.SetTheory.Pmax.Closure.AbsorptionArchive

/-! # 全长名称运行的实际严格下界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 同一准备行的载体和非平稳理想配上全链参数并，得到对原全长运行每一项的严格加强。 -/
theorem Co_prepared_q_d.name_run_lower_bound_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω)
    {ρ : Env W[Q.src,Q.R] 10} (ew : ρ.bound 0 = Q.w) (ez : (ρ.bound 2).val = z)
    {F C E L T : W[Q.src,Q.R].Domain}
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k)
    (cs : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C Q.k)
    (es : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) E Q.k)
    (columns : ∀ i p a, Cl_name_read_d F i p a ↔ Rd_entry_d i p C ∧ Rd_entry_d i a E)
    (prod : M.IsCartesianProduct I L.val Q.k.val ω) (sched : Fn0_d L T (ρ.bound 8))
    (stat : ∀ q B, Rd_entry_d q B (ρ.bound 8) → Oc_stationary_d Q.k B)
    (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E.val) :
    ∃ q, ∃ P : Co_pmax_condition_d Z ω Ω z q,
      P.D = Q.D ∧ P.k.val = Q.k.val ∧ P.J.val = Q.J.val ∧
      (∀ y, M.mem y P.a.val ↔ ∃ i p, Rd_entry_d i p C.val ∧
        ∃ R : Co_pmax_condition_d Z ω Ω z p, M.mem y R.a.val) ∧
      ∀ i p, Rd_entry_d i p C.val → ∀ R : Co_pmax_condition_d Z ω Ω z p,
        Co_pmax_lt_d Z R P ∧ Cl_saved_archive_d P.D ω z P.k.val P.a.val P.J.val p := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  obtain_dep ⟨b,params⟩ := Q.name_run_parameter_l CM view
  have wp : M.mem ω Q.D := Eq.mp (congrArg (fun t => M.mem t Q.D) Q.omega_eq) Q.w.property
  have finish {i p : W.Domain} (ip : Rd_entry_d i p C) (R : Co_pmax_condition_d Z ω Ω z p.val) :
      Co_strength_history_d Z ω z R.c R.k.val R.J.val R.a.val Q.D Q.J.val b.val ∧
      Cl_saved_archive_d Q.D ω z Q.k.val b.val Q.J.val p.val ∧
      ∃ x, Co_parameter_witness_d k Q.w Q.k b x := by
    obtain_dep ⟨_,_,_,H,d,Y,S,_,j,α,T,N,G,J,b',_,_,len,h,tip,tr,sm,_,_,_,_,zj,kj,aj,pb,⟨_,jJ,trace⟩,_⟩ :=
      Q.name_run_native_endpoint_l CM wf hw zero hΩ ew ez ez run cs es columns prod sched stat view ip R
    have eb : b' = b.val := Z.1.eq_of_same_members _ _ fun y => (pb y).trans (params y).symm
    have src : Smem_d I d.val Y.val S.val := image_smem_l e ei full k K sm
    have ab : Rd_entry_d R.a.val b.val j.val := eb ▸ aj
    refine ⟨⟨α.val,T.val,N.val,G.val,H.val,Q.k.val,d.val,Y.val,S.val,j.val,J.val,len,h.diagram,
      h.linear,h.first,h.steps,h.limits,tip,tr,src,zj,j.property,Y.property,ab,jJ,trace⟩,?_,?_⟩
    · obtain_dep ⟨_,root⟩ := R.row_l Z wf hw
      obtain_dep ⟨B,bD,eval⟩ := co_history_eval_archive_l Z hw h.diagram h.linear zero h.first root h.rows h.steps
        h.limits h.filter_index Q.transitive Q.src k N.property G.property H.property
      have rD := Rt_tuple_d.members_l R.code Q.transitive p.property 0
      have cD := (rd_entry_transitive_l Q.transitive N.property h.first).2
      let values : Fin 19 → W.Domain := fun i =>
        [⟨B,bD⟩,α,T,N,G,H,ρ.bound 2,⟨R.k.val,Q.transitive R.D rD _ R.k.property⟩,
          ⟨R.J.val,Q.transitive R.D rD _ R.J.property⟩,⟨R.c,cD⟩,Q.k,d,Y,S,j,J,
          ⟨R.a.val,Q.transitive R.D rD _ R.a.property⟩,b,Q.J].get i
      let v : Fin 19 → M.Domain := fun i => (values i).val
      have init : Rd_entry_d (v 6) (v 9) (v 3) := by
        change Rd_entry_d (ρ.bound 2).val R.c N.val
        rw [ez]
        exact h.first
      have arrow : It_map0_d (v 4) (v 6) (v 10) (v 14) := by
        apply it_map0_iff_l.mpr
        change It_map_d G.val (ρ.bound 2).val Q.k.val j.val
        rwa [ez]
      have bounded : Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
        change Co_history_eval0_d B α.val T.val N.val G.val H.val (ρ.bound 2).val R.k.val R.J.val
        rwa [ez]
      have check : Co_strength_check0_d v :=
        ⟨bounded,len,init,tip,(co_member0_iff_l K).mpr ⟨tr,src⟩,arrow,jJ,ab,trace⟩
      exact ⟨v,fun i => (values i).property,⟨check,ez,rfl,rfl,kj,R.D,R.R,R.code,
        (co_member0_iff_l K).mpr ⟨R.transitive,R.src⟩,cl_condition_height_l Z R⟩,rfl⟩
    · have em := h.diagram.elementary _ _ _ _ _ _ _ _ _ zj h.first tip R.src.1 src.1
      obtain_dep ⟨x,xp⟩ := R.parameter
      have wR : M.mem ω R.D := Eq.mp (congrArg (fun t => M.mem t R.D) R.omega_eq) R.w.property
      have eω : (⟨ω,wR⟩ : W[R.src,R.R].Domain) = R.w := Subtype.ext R.omega_eq.symm
      have eκ : (⟨R.k.val,em.1.1.input_mem_of_pairMember kj⟩ : W[R.src,R.R].Domain) = R.k := Subtype.ext rfl
      have eα : (⟨R.a.val,em.1.1.input_mem_of_pairMember ab⟩ : W[R.src,R.R].Domain) = R.a := Subtype.ext rfl
      have par : Co_parameter_witness_d R.kpD ⟨ω,wR⟩
          ⟨R.k.val,em.1.1.input_mem_of_pairMember kj⟩ ⟨R.a.val,em.1.1.input_mem_of_pairMember ab⟩ x := by
        rwa [eω,eκ,eα]
      obtain_dep ⟨xD,up⟩ := co_parameter_stage_l Z hw wR x.property R.transitive tr Q.transitive R.src src Q.src
        R.kpD k em kj ab Y.property par
      let w : W.Domain := ⟨ω,wp⟩
      have ew' : w = Q.w := Subtype.ext Q.omega_eq.symm
      have height : W.IsHartogsNumber (kp_pair_l k) Q.k w := ew'.symm ▸ Q.height
      have out : Co_parameter_witness_d k w Q.k b ⟨x.val,xD⟩ := up height
      exact ⟨⟨x.val,xD⟩,ew' ▸ out⟩
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  obtain_dep ⟨i,ik⟩ := lim.2.1
  obtain_dep ⟨p,ip⟩ := (cs.2.2 i).mp ik
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  obtain ⟨R⟩ := view.roots i.val p.val ((rd i p C).mp ip)
  obtain_dep ⟨_,_,witness⟩ := finish ip R
  obtain_dep ⟨q,code⟩ := Q.code
  obtain_dep ⟨q',new⟩ := rt_tuple_exists_l K (fun i : Fin 3 => [Q.D,Q.J.val,b.val].get i)
  let P : Co_pmax_condition_d Z ω Ω z q' :=
    { Q.condition_l CM (p := q) code with a := b, parameter := witness, code := new }
  refine_pack ⟨q',P,rfl,rfl,rfl,params,fun i p ip R => ?_⟩
  obtain_dep ⟨i₀,p₀,ip₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full ip
  obtain_dep ⟨hist,saved,_⟩ := finish ip₀ R
  exact ⟨⟨view.counted i₀.val p₀.val ip,hist⟩,saved⟩

end YesMetaZFC.SetTheory.Pmax
