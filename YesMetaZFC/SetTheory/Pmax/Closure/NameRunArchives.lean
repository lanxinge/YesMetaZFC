import YesMetaZFC.SetTheory.Pmax.Closure.NameRunView

/-! # 在实际准备行内收集每个旧根的规范普通档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 固定任意旧根，将所有较晚条件的实际普通档案坐标收集进同一准备行。
    收集的指标域是原全长下降链实际严格尾段的值域。 -/
theorem Co_prepared_q_d.name_run_archive_columns_l {ω Ω A z X p₀ u x E : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    {z' C i p : W[Q.src,Q.R].Domain} (ez : z'.val = z)
    (cs : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C Q.k)
    (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E)
    (ip : Rd_entry_d i p C) (P : Co_pmax_condition_d Z ω Ω z p.val) :
    ∃ A : W[Q.src,Q.R].Domain,
      (∀ q, M.mem q A.val ↔ ∃ j, M.mem i.val j ∧ Rd_entry_d j q C.val) ∧
      ∀ s : Fin 19, (s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 10) →
        ∃ F : W[Q.src,Q.R].Domain, M.IsSetFunction I F.val ∧ M.IsDomainOf I A.val F.val ∧
          ∀ q y, Rd_entry_d q y F.val ↔ M.mem q A.val ∧
            ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧ v s = y := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  let J := kp_pair_l k
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have pull {G : W.Domain} {i p : M.Domain} (ip : Rd_entry_d i p (e G)) :=
    cl_image_entry_pull_l K k e ei full ip
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have ik := (cs.2.2 i).mpr ⟨p,ip⟩
  obtain ⟨B,_,tail⟩ := oc_tail_club_l k lim ik
  obtain ⟨Y,ry⟩ := rd_fun_exists_l k .range C C C
  have big : W.IsSetFunctionFromTo J C Q.k Y := ⟨cs.2.1,cs.2.2,fun j hj => by
    obtain ⟨q,jq⟩ := (cs.2.2 j).mp hj
    exact ⟨q,(ry q).mpr ⟨j,jq⟩,jq⟩⟩
  obtain ⟨G,cut⟩ := res0_exists_l k C B Y
  let cb := res0_restriction_l k (fn0_of_function_l k big) cut
  obtain ⟨A,ra⟩ := rd_fun_exists_l k .range G G G
  have atA (q : W.Domain) : W.mem q A ↔ ∃ j, W.mem i j ∧ Rd_entry_d j q C := by
    refine (ra q).trans ⟨?_,?_⟩
    · rintro ⟨j,jq⟩
      obtain ⟨jB,jq⟩ := (cb.2 j q).mp jq
      exact ⟨j,((tail j).mp jB).2,jq⟩
    · rintro ⟨j,ij,jq⟩
      exact ⟨j,(cb.2 j q).mpr ⟨(tail j).mpr ⟨(cs.2.2 j).mpr ⟨q,jq⟩,ij⟩,jq⟩⟩
  have readA (q : M.Domain) : M.mem q A.val ↔ ∃ j, M.mem i.val j ∧ Rd_entry_d j q C.val := by
    constructor
    · intro h
      obtain ⟨q,qA,rfl⟩ := (full A q).mp h
      obtain ⟨j,ij,jq⟩ := (atA q).mp qA
      exact ⟨j.val,mem.mpr ij,(rd j q C).mp jq⟩
    · rintro ⟨j,ij,jq⟩
      obtain ⟨j,q,jq',rfl,rfl⟩ := pull jq
      exact mem.mpr ((atA q).mpr ⟨j,mem.mp ij,jq'⟩)
  have count (q : W.Domain) (qA : W.mem q A) : Nonempty (Co_pmax_condition_d Z ω Ω z q.val) := by
    obtain ⟨j,_,jq⟩ := (atA q).mp qA
    exact view.roots j.val q.val ((rd j q C).mp jq)
  have strong {q : W.Domain} (qA : W.mem q A) (R : Co_pmax_condition_d Z ω Ω z q.val) :
      Co_pmax_lt_d Z P R := by
    obtain ⟨j,ij,jq⟩ := (atA q).mp qA
    exact view.strict (mem.mpr ij) ((rd i p C).mp ip) ((rd j q C).mp jq) P R
  obtain ⟨P₀,root⟩ := P.row_l Z wf hw
  have own {q : W.Domain} (R : Co_pmax_condition_d Z ω Ω z q.val) {v : Fin 19 → M.Domain}
      (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q.val v) : ∀ j, M.mem (v j) Q.D :=
    fun j => Q.transitive R.D (Rt_tuple_d.members_l R.code Q.transitive q.property 0) (v j)
      ((cl_chain_archive_read_l Z hw P R root a).1 j)
  have cD : M.mem P.c Q.D := by
    obtain ⟨j,jk,ij⟩ := lim.2.2 i ik
    obtain ⟨q,jq⟩ := (cs.2.2 j).mp jk
    have qA := (atA q).mpr ⟨j,ij,jq⟩
    obtain ⟨R⟩ := count q qA
    obtain ⟨v,h,_⟩ := cl_strength_archive_l CM wf hw zero P R (strong qA R)
    have inside := own R h 9
    obtain ⟨_,_,_,_,_,_,_,ec,_,_,_⟩ := h
    exact ec ▸ inside
  have pd := Rt_tuple_d.members_l P.code Q.transitive p.property 0
  let c : W.Domain := ⟨P.c,cD⟩
  let κ : W.Domain := ⟨P.k.val,Q.transitive P.D pd _ P.k.property⟩
  let U : W.Domain := ⟨P.J.val,Rt_tuple_d.members_l P.code Q.transitive p.property 1⟩
  let b : W.Domain := ⟨P.a.val,Rt_tuple_d.members_l P.code Q.transitive p.property 2⟩
  let ρ : Env W 6 := ⟨fun j => [Q.w,z',c,κ,U,b].get j,fun _ => c⟩
  have transfer {q : W.Domain} {v : Fin 19 → W.Domain} :
      Cl_chain_archive_d Q.w z' c κ U b q v ↔
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q.val (fun i => (v i).val) := by
    have h := cl_chain_archive_image_l K k e ei full (ω := Q.w) (z := z') (c := c) (κ := κ)
      (J := U) (a := b) (q := q) (v := v)
    change Cl_chain_archive_d Q.w z' c κ U b q v ↔
      Cl_chain_archive_d Q.w.val z'.val P.c P.k.val P.J.val P.a.val q.val (fun i => (v i).val) at h
    simpa only [Q.omega_eq,ez] using h
  have size : W.CardinalLessOrEqual J A Q.k := by
    obtain ⟨id,fn,r⟩ := fn0_identity_l k Q.k
    have kk : W.CardinalLessOrEqual J Q.k Q.k :=
      ⟨id,fn0_function_l k fn,fun a b n an bn => ((r a n).mp an).2.trans ((r b n).mp bn).2.symm⟩
    exact co_relation_image_bound_l k lim.1 kk (R := C) (fun q qA => by
      obtain ⟨j,_,jq⟩ := (atA q).mp qA
      exact ⟨j,(cs.2.2 j).mpr ⟨q,jq⟩,jq⟩) (fun j x y _ _ _ jx jy => cs.2.1.2 j x y jx jy)
  refine ⟨A,readA,fun s hs => ?_⟩
  have valid q y : (cl_chain_archive_schema_l s).denote ρ q y ↔
      ∃ v : Fin 19 → W.Domain, Cl_chain_archive_d Q.w z' c κ U b q v ∧ v s = y :=
    cl_chain_archive_schema_sat_l k s ρ q y
  obtain ⟨Y,F,ff,spec⟩ := cl_branch_collect_choice_l k lim Q.circle.branch (cl_chain_archive_schema_l s) ρ size (by
    intro q qA
    obtain ⟨R⟩ := count q qA
    obtain ⟨v,h,_⟩ := cl_strength_archive_l CM wf hw zero P R (strong qA R)
    let w : Fin 19 → W.Domain := fun j => ⟨v j,own R h j⟩
    exact ⟨w s,(valid q (w s)).mpr ⟨w,transfer.mpr h,rfl⟩⟩)
  obtain ⟨fn,dom⟩ := cl_fn_domain_image_l K k e ei full ff.1 ff.2.1
  refine ⟨F,fn,dom,fun q y => ⟨?_,?_⟩⟩
  · intro qy
    obtain ⟨q,y,qy',rfl,rfl⟩ := pull qy
    obtain ⟨v,h,hy⟩ := (valid q y).mp (spec q y qy')
    exact ⟨mem.mpr (ff.input_mem_of_pairMember qy'),fun i => (v i).val,transfer.mp h,congrArg e hy⟩
  · rintro ⟨qA,v,av,vy⟩
    obtain ⟨q,qA',rfl⟩ := (full A q).mp qA
    obtain ⟨y',_,qy⟩ := ff.2.2 q qA'
    obtain ⟨w,wh,wy⟩ := (valid q y').mp (spec q y' qy)
    obtain ⟨R⟩ := count q qA'
    have eq := cl_chain_archive_column_unique_l Z wf hw zero P R root (transfer.mp wh) av s hs
    exact ((congrArg e wy).symm.trans (eq.trans vy)) ▸ (rd q y' F).mp qy

end YesMetaZFC.SetTheory.Pmax
