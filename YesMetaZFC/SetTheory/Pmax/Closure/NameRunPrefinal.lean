import YesMetaZFC.SetTheory.Pmax.Closure.NameRunView

section _merged_0_NameRunArchives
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
  obtain_dep ⟨B,_,tail⟩ := oc_tail_club_l k lim ik
  obtain_dep ⟨Y,ry⟩ := rd_fun_exists_l k .range C C C
  have big : W.IsSetFunctionFromTo J C Q.k Y := ⟨cs.2.1,cs.2.2,fun j hj => by
    obtain_dep ⟨q,jq⟩ := (cs.2.2 j).mp hj
    exact ⟨q,(ry q).mpr ⟨j,jq⟩,jq⟩⟩
  obtain_dep ⟨G,cut⟩ := res0_exists_l k C B Y
  let cb := res0_restriction_l k (fn0_of_function_l k big) cut
  obtain_dep ⟨A,ra⟩ := rd_fun_exists_l k .range G G G
  have atA (q : W.Domain) : W.mem q A ↔ ∃ j, W.mem i j ∧ Rd_entry_d j q C := by
    refine (ra q).trans ⟨?_,?_⟩
    · rintro ⟨j,jq⟩
      obtain_dep ⟨jB,jq⟩ := (cb.2 j q).mp jq
      exact ⟨j,((tail j).mp jB).2,jq⟩
    · rintro ⟨j,ij,jq⟩
      exact ⟨j,(cb.2 j q).mpr ⟨(tail j).mpr ⟨(cs.2.2 j).mpr ⟨q,jq⟩,ij⟩,jq⟩⟩
  have readA (q : M.Domain) : M.mem q A.val ↔ ∃ j, M.mem i.val j ∧ Rd_entry_d j q C.val := by
    constructor
    · intro h
      obtain ⟨q,qA,rfl⟩ := (full A q).mp h
      obtain_dep ⟨j,ij,jq⟩ := (atA q).mp qA
      exact ⟨j.val,mem.mpr ij,(rd j q C).mp jq⟩
    · rintro ⟨j,ij,jq⟩
      obtain_dep ⟨j,q,jq',rfl,rfl⟩ := pull jq
      exact mem.mpr ((atA q).mpr ⟨j,mem.mp ij,jq'⟩)
  have count (q : W.Domain) (qA : W.mem q A) : Nonempty (Co_pmax_condition_d Z ω Ω z q.val) := by
    obtain_dep ⟨j,_,jq⟩ := (atA q).mp qA
    exact view.roots j.val q.val ((rd j q C).mp jq)
  have strong {q : W.Domain} (qA : W.mem q A) (R : Co_pmax_condition_d Z ω Ω z q.val) :
      Co_pmax_lt_d Z P R := by
    obtain_dep ⟨j,ij,jq⟩ := (atA q).mp qA
    exact view.strict (mem.mpr ij) ((rd i p C).mp ip) ((rd j q C).mp jq) P R
  obtain ⟨P₀,root⟩ := P.row_l Z wf hw
  have own {q : W.Domain} (R : Co_pmax_condition_d Z ω Ω z q.val) {v : Fin 19 → M.Domain}
      (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q.val v) : ∀ j, M.mem (v j) Q.D :=
    fun j => Q.transitive R.D (Rt_tuple_d.members_l R.code Q.transitive q.property 0) (v j)
      ((cl_chain_archive_read_l Z hw P R root a).1 j)
  have cD : M.mem P.c Q.D := by
    obtain_dep ⟨j,jk,ij⟩ := lim.2.2 i ik
    obtain_dep ⟨q,jq⟩ := (cs.2.2 j).mp jk
    have qA := (atA q).mpr ⟨j,ij,jq⟩
    obtain ⟨R⟩ := count q qA
    obtain_dep ⟨v,h,_⟩ := cl_strength_archive_l CM wf hw zero P R (strong qA R)
    have inside := own R h 9
    obtain_dep ⟨_,_,_,_,_,_,_,ec,_,_,_⟩ := h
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
    obtain_dep ⟨id,fn,r⟩ := fn0_identity_l k Q.k
    have kk : W.CardinalLessOrEqual J Q.k Q.k :=
      ⟨id,fn0_function_l k fn,fun a b n an bn => ((r a n).mp an).2.trans ((r b n).mp bn).2.symm⟩
    exact co_relation_image_bound_l k lim.1 kk (R := C) (fun q qA => by
      obtain_dep ⟨j,_,jq⟩ := (atA q).mp qA
      exact ⟨j,(cs.2.2 j).mpr ⟨q,jq⟩,jq⟩) (fun j x y _ _ _ jx jy => cs.2.1.2 j x y jx jy)
  refine ⟨A,readA,fun s hs => ?_⟩
  have valid q y : (cl_chain_archive_schema_l s).denote ρ q y ↔
      ∃ v : Fin 19 → W.Domain, Cl_chain_archive_d Q.w z' c κ U b q v ∧ v s = y :=
    cl_chain_archive_schema_sat_l k s ρ q y
  obtain_dep ⟨Y,F,ff,spec⟩ := cl_branch_collect_choice_l k lim Q.circle.branch (cl_chain_archive_schema_l s) ρ size (by
    intro q qA
    obtain ⟨R⟩ := count q qA
    obtain_dep ⟨v,h,_⟩ := cl_strength_archive_l CM wf hw zero P R (strong qA R)
    let w : Fin 19 → W.Domain := fun j => ⟨v j,own R h j⟩
    exact ⟨w s,(valid q (w s)).mpr ⟨w,transfer.mpr h,rfl⟩⟩)
  obtain_dep ⟨fn,dom⟩ := cl_fn_domain_image_l K k e ei full ff.1 ff.2.1
  refine ⟨F,fn,dom,fun q y => ⟨?_,?_⟩⟩
  · intro qy
    obtain_dep ⟨q,y,qy',rfl,rfl⟩ := pull qy
    obtain_dep ⟨v,h,hy⟩ := (valid q y).mp (spec q y qy')
    exact ⟨mem.mpr (ff.input_mem_of_pairMember qy'),fun i => (v i).val,transfer.mp h,congrArg e hy⟩
  · rintro ⟨qA,v,av,vy⟩
    obtain ⟨q,qA',rfl⟩ := (full A q).mp qA
    obtain_dep ⟨y',_,qy⟩ := ff.2.2 q qA'
    obtain_dep ⟨w,wh,wy⟩ := (valid q y').mp (spec q y' qy)
    obtain ⟨R⟩ := count q qA'
    have eq := cl_chain_archive_column_unique_l Z wf hw zero P R root (transfer.mp wh) av s hs
    exact ((congrArg e wy).symm.trans (eq.trans vy)) ▸ (rd q y' F).mp qy

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NameRunArchives

section _merged_1_NameRunPrefinal
/-! # 名称下降链每个旧根的实际全长普通迭代前段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 固定任意原运行中的旧根，将较晚条件的普通档案取并。四张图均为同一准备行内的实际集合，
    并在每个已出现的旧阶段保留同一个模型、入腿和滤子。 -/
theorem Co_prepared_q_d.name_run_prefinal_l {ω Ω A z X p₀ u x E : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    {z' C i p : W[Q.src,Q.R].Domain} (ez : z'.val = z)
    (cs : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C Q.k)
    (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E)
    (ip : Rd_entry_d i p C) (P : Co_pmax_condition_d Z ω Ω z p.val) :
    ∃ T N G H : W[Q.src,Q.R].Domain,
      Co_trans_history_d Z ω z P.c P.k.val P.J.val Q.k.val T.val N.val G.val H.val ∧
      It_order_d Q.k T ∧
      (∀ t s, W[Q.src,Q.R].mem s Q.k → W[Q.src,Q.R].mem t s → Rd_entry_d t s T) ∧
      (∀ x, M.mem x Q.k.val → ∃ j, M.mem j Q.k.val ∧ M.mem x j ∧
        ∃ f, It_map_d G.val z j f ∧ Rd_entry_d P.k.val j f) ∧
      (∀ j q, M.mem i.val j → Rd_entry_d j q C.val → ∀ v,
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
        M.MemberSubset (v 1) Q.k.val ∧
        ∀ t, M.mem t (v 1) → Co_history_stage_same_d t (v 3) N.val (v 4) G.val (v 5) H.val) ∧
      ∀ t d Y S, Rd_entry_d t d N.val → Smem_d I d Y S → Kh_counted_in_d Q.D ω Y := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have pull {F : W.Domain} {i p : M.Domain} (ip : Rd_entry_d i p (e F)) :=
    cl_image_entry_pull_l K k e ei full ip
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  let η : Env W 1 := ⟨fun _ => Q.k,fun _ => Q.k⟩
  have limK : M.IsLimitOrdinal Q.k.val := (KP.limit0_sat_l K (image_env_l e η) .newest).mp
    ((smem_delta_image_l I Q.src Q.transitive (KP.limit0_delta_l _) η).mp
      ((KP.limit0_sat_l k η .newest).mpr lim))
  have ik : M.mem i.val Q.k.val := mem.mpr ((cs.2.2 i).mpr ⟨p,ip⟩)
  have first := (rd i p C).mp ip
  have below {j q} (jq : Rd_entry_d j q C.val) (R : Co_pmax_condition_d Z ω Ω z q) : M.mem R.k.val Q.k.val := by
    exact Q.name_counted_height_l CM R (view.counted j q jq)
  have next (x : M.Domain) (xk : M.mem x Q.k.val) :
      ∃ j q, M.mem i.val j ∧ Rd_entry_d j q C.val ∧
        ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem x R.k.val := by
    obtain_dep ⟨j,q,ij,_,jq,R,high⟩ := view.later_l Z limK ik xk
    exact_pack ⟨j,q,ij,jq,R,high⟩
  obtain_dep ⟨A,readA,collect⟩ := Q.name_run_archive_columns_l CM wf hw zero ez cs view ip P
  obtain_dep ⟨N₀,nf,nd,nr⟩ := collect 3 (.inl rfl)
  obtain_dep ⟨G₀,gf,gd,gr⟩ := collect 4 (.inr (.inl rfl))
  obtain_dep ⟨H₀,hf,hd,hr⟩ := collect 5 (.inr (.inr (.inl rfl)))
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  have pack {j q} (ij : M.mem i.val j) (jq : Rd_entry_d j q C.val)
      (R : Co_pmax_condition_d Z ω Ω z q) {v : Fin 19 → M.Domain}
      (vR : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
      Cl_prefix_row_d Z ω z P.c P.k.val P.J.val Q.k.val N₀.val G₀.val H₀.val q (v 1) (v 2) (v 3) (v 4) (v 5) := by
    obtain_dep ⟨_,_,_,_,hist,last,_⟩ := cl_chain_archive_read_l Z hw P R root vR
    have qA := (readA q).mpr ⟨j,ij,jq⟩
    have rk := below jq R
    refine ⟨(nr q _).mpr ⟨qA,v,vR,rfl⟩,(gr q _).mpr ⟨qA,v,vR,rfl⟩,(hr q _).mpr ⟨qA,v,vR,rfl⟩,?_,hist⟩
    intro t ht
    exact ((last t).mp ht).elim (limK.1.transitive R.k.val rk t)
      (fun e => (Z.1.eq_of_same_members t R.k.val e).symm ▸ rk)
  have supply q (qA : M.mem q A.val) : ∃ α T N G H, Cl_prefix_row_d Z ω z P.c P.k.val P.J.val
      Q.k.val N₀.val G₀.val H₀.val q α T N G H := by
    obtain_dep ⟨j,ij,jq⟩ := (readA q).mp qA
    obtain ⟨R⟩ := view.roots j q jq
    obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    exact_pack ⟨v 1,v 2,v 3,v 4,v 5,pack ij jq R vR⟩
  have recover {q α T N G H} (s : Cl_prefix_row_d Z ω z P.c P.k.val P.J.val
      Q.k.val N₀.val G₀.val H₀.val q α T N G H) :
      ∃ j, M.mem i.val j ∧ Rd_entry_d j q C.val ∧ ∃ R : Co_pmax_condition_d Z ω Ω z q,
        ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧ α = v 1 ∧ N = v 3 ∧ G = v 4 ∧ H = v 5 := by
    obtain_dep ⟨qA,_,_,_⟩ := (nr q N).mp s.row
    obtain_dep ⟨j,ij,jq⟩ := (readA q).mp qA
    obtain ⟨R⟩ := view.roots j q jq
    obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    have r := pack ij jq R vR
    have n := nf.2 q N (v 3) s.row r.row
    have len := Z.1.eq_of_same_members α (v 1) fun t =>
      (s.history.diagram.model_domain t).trans (n.symm ▸ r.history.diagram.model_domain t).symm
    exact_pack ⟨j,ij,jq,R,v,vR,len,n,gf.2 q G (v 4) s.map r.map,hf.2 q H (v 5) s.filter r.filter⟩
  have zκ := limK.1.empty_mem_of_nonempty K limK.2.1 zero
  obtain_dep ⟨T,N,G,H,hist,keep,trel,nread,gread,hread⟩ := cl_history_prefix_union_l Z limK.1 zκ
    nf gf hf nd gd hd supply (by
      intro x xk
      obtain_dep ⟨j,q,ij,jq,R,xr⟩ := next x xk
      obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
      obtain_dep ⟨_,_,_,_,_,last,_⟩ := cl_chain_archive_read_l Z hw P R root vR
      exact_pack ⟨q,v 1,v 2,v 3,v 4,v 5,pack ij jq R vR,(last x).mpr (.inl xr)⟩) (by
      intro p q α β T U N L G F H V a b t ta tb
      obtain_dep ⟨j,ij,jp,R,v,vR,ea,en,eg,eh⟩ := recover a
      obtain_dep ⟨l,il,lq,S,w,wS,eb,el,ef,ev⟩ := recover b
      rcases limK.1.wellOrder.linear.compare j ((view.conditions.2 j).mpr ⟨p,jp⟩)
          l ((view.conditions.2 l).mpr ⟨q,lq⟩) with eq | jl | lj
      · have pq := view.conditions.1.2 j p q jp ((Z.1.eq_of_same_members j l eq).symm ▸ lq)
        subst q
        rw [nf.2 p N L a.row b.row,gf.2 p G F a.map b.map,hf.2 p H V a.filter b.filter]
        exact ⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩
      · simpa only [en,el,eg,ef,eh,ev] using cl_chain_archive_prefix_l CM wf hw zero P R S root
          (view.strict ij first jp P R) (view.strict jl jp lq R S) vR wS t (ea ▸ ta)
      · have s := cl_chain_archive_prefix_l CM wf hw zero P S R root
          (view.strict il first lq P S) (view.strict lj lq jp S R) wS vR t (eb ▸ tb)
        rw [en,el,eg,ef,eh,ev]
        exact ⟨fun x => (s.model x).symm,fun j h f => (s.arrows j h f).symm,fun x => (s.filter x).symm⟩)
  obtain_dep ⟨T',to,tr,_⟩ := it_linear_order_l k lim.1
  have tr' a b : Rd_entry_d a b (e T') ↔ M.mem a Q.k.val ∧ M.mem b Q.k.val ∧ (a = b ∨ M.mem a b) := by
    constructor
    · intro ab
      obtain_dep ⟨i,j,ij,rfl,rfl⟩ := pull ab
      obtain_dep ⟨ik,jk,h⟩ := (tr i j).mp ij
      exact ⟨mem.mpr ik,mem.mpr jk,h.imp (congrArg e) mem.mpr⟩
    · rintro ⟨ak,bk,h⟩
      obtain ⟨i,ik,rfl⟩ := (full Q.k a).mp ak
      obtain ⟨j,jk,rfl⟩ := (full Q.k b).mp bk
      exact (rd i j T').mp ((tr i j).mpr ⟨ik,jk,h.imp (fun eq => ei eq) mem.mp⟩)
  have rel : M.IsSetRelation I (e T') := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full T' x).mp hx
    obtain_dep ⟨i,j,tag⟩ := to.relation y hy
    exact ⟨i.val,j.val,image_kpair_l e full tag⟩
  have et := rel.eq_of_pairMember_iff Z.1 hist.diagram.order.relation (fun a b => (tr' a b).trans (trel a b).symm)
  have inside (F : W.Domain) (Y : M.Domain)
      (h : ∀ x, M.mem x Y ↔ ∃ q A, Rd_entry_d q A (e F) ∧ M.mem x A) :
      ∃ Y' : W.Domain, e Y' = Y := by
    obtain_dep ⟨Y',yu,_⟩ := cl_union_graph_l k F
    refine ⟨Y',Z.1.eq_of_same_members _ _ fun x => ?_⟩
    constructor
    · intro xy
      obtain ⟨y,hy,rfl⟩ := (full Y' x).mp xy
      obtain_dep ⟨q,A,qA,ya⟩ := (yu y).mp hy
      exact (h _).mpr ⟨q.val,A.val,(rd q A F).mp qA,mem.mpr ya⟩
    · intro xy
      obtain_dep ⟨q,A,qA,xa⟩ := (h x).mp xy
      obtain_dep ⟨q,A,qA',rfl,rfl⟩ := pull qA
      obtain ⟨y,ya,rfl⟩ := (full A x).mp xa
      exact mem.mpr ((yu y).mpr ⟨q,A,qA',ya⟩)
  obtain_dep ⟨N',en⟩ := inside N₀ N nread
  obtain_dep ⟨G',eg⟩ := inside G₀ G gread
  obtain_dep ⟨H',eh⟩ := inside H₀ H hread
  refine_pack ⟨T',N',G',H',?_,to,fun t s hs ht => (tr t s).mpr ⟨lim.1.transitive s hs t ht,hs,.inr ht⟩,?_,?_,?_⟩
  · change Co_trans_history_d Z ω z P.c P.k.val P.J.val Q.k.val (e T') (e N') (e G') (e H')
    rwa [et,en,eg,eh]
  · intro x xk
    obtain_dep ⟨j,q,ij,jq,R,xr⟩ := next x xk
    obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    obtain_dep ⟨_,_,_,_,h,last,_,_,_,zf,kf,_⟩ := cl_chain_archive_read_l Z hw P R root vR
    have atR := keep (pack ij jq R vR) R.k.val last.predecessor_mem
    have zr := h.diagram.order.forward _ _ (h.diagram.map_bound_l Z zf)
    have leg : It_map_d (e G') z R.k.val (v 14) := by
      rw [eg]
      exact (atR.arrows z zr (v 14)).mp zf
    exact_pack ⟨R.k.val,below jq R,xr,v 14,leg,kf⟩
  · intro j q ij jq v h
    obtain ⟨R⟩ := view.roots j q jq
    have s := pack ij jq R h
    refine ⟨s.bounded,fun t ht => ?_⟩
    change Co_history_stage_same_d t (v 3) (e N') (v 4) (e G') (v 5) (e H')
    rw [en,eg,eh]
    exact keep s t ht
  · intro t d Y S td src
    have td' : Rd_entry_d t d N := by
      have h : Rd_entry_d t d (e N') := td
      rwa [en] at h
    have tκ := (hist.diagram.model_domain t).mpr ⟨d,td'⟩
    obtain_dep ⟨j,q,ij,jq,R,tk⟩ := next t tκ
    obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    obtain_dep ⟨own,_,_,_,_,last,_⟩ := cl_chain_archive_read_l Z hw P R root vR
    have td₀ := ((keep (pack ij jq R vR) t ((last t).mpr (.inl tk))).model d).mpr td'
    obtain_dep ⟨C,cD,f,fD,cover⟩ := view.counted j q jq
    have dC := Rt_tuple_d.members_l R.code cover.1 cover.2.1 0
    have nC := cover.1 R.D dC (v 3) (own 3)
    have cC := (rd_entry_transitive_l cover.1 nC td₀).2
    obtain_dep ⟨w,wd,yw⟩ := (kpair_union_l M src.1.1 Y).mpr (.inl rfl)
    exact_pack ⟨C,cD,f,fD,cover.1,cover.1 w (cover.1 d cC w wd) Y yw,cover.2.2⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NameRunPrefinal
