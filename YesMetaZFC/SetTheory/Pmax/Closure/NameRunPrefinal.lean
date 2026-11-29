import YesMetaZFC.SetTheory.Pmax.Closure.NameRunArchives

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
    obtain ⟨j,q,ij,_,jq,R,high⟩ := view.later_l Z limK ik xk
    exact ⟨j,q,ij,jq,R,high⟩
  obtain ⟨A,readA,collect⟩ := Q.name_run_archive_columns_l CM wf hw zero ez cs view ip P
  obtain ⟨N₀,nf,nd,nr⟩ := collect 3 (.inl rfl)
  obtain ⟨G₀,gf,gd,gr⟩ := collect 4 (.inr (.inl rfl))
  obtain ⟨H₀,hf,hd,hr⟩ := collect 5 (.inr (.inr (.inl rfl)))
  obtain ⟨_,root⟩ := P.row_l Z wf hw
  have pack {j q} (ij : M.mem i.val j) (jq : Rd_entry_d j q C.val)
      (R : Co_pmax_condition_d Z ω Ω z q) {v : Fin 19 → M.Domain}
      (vR : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
      Cl_prefix_row_d Z ω z P.c P.k.val P.J.val Q.k.val N₀.val G₀.val H₀.val q (v 1) (v 2) (v 3) (v 4) (v 5) := by
    obtain ⟨_,_,_,_,hist,last,_⟩ := cl_chain_archive_read_l Z hw P R root vR
    have qA := (readA q).mpr ⟨j,ij,jq⟩
    have rk := below jq R
    refine ⟨(nr q _).mpr ⟨qA,v,vR,rfl⟩,(gr q _).mpr ⟨qA,v,vR,rfl⟩,(hr q _).mpr ⟨qA,v,vR,rfl⟩,?_,hist⟩
    intro t ht
    exact ((last t).mp ht).elim (limK.1.transitive R.k.val rk t)
      (fun e => (Z.1.eq_of_same_members t R.k.val e).symm ▸ rk)
  have supply q (qA : M.mem q A.val) : ∃ α T N G H, Cl_prefix_row_d Z ω z P.c P.k.val P.J.val
      Q.k.val N₀.val G₀.val H₀.val q α T N G H := by
    obtain ⟨j,ij,jq⟩ := (readA q).mp qA
    obtain ⟨R⟩ := view.roots j q jq
    obtain ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    exact ⟨v 1,v 2,v 3,v 4,v 5,pack ij jq R vR⟩
  have recover {q α T N G H} (s : Cl_prefix_row_d Z ω z P.c P.k.val P.J.val
      Q.k.val N₀.val G₀.val H₀.val q α T N G H) :
      ∃ j, M.mem i.val j ∧ Rd_entry_d j q C.val ∧ ∃ R : Co_pmax_condition_d Z ω Ω z q,
        ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧ α = v 1 ∧ N = v 3 ∧ G = v 4 ∧ H = v 5 := by
    obtain ⟨qA,_,_,_⟩ := (nr q N).mp s.row
    obtain ⟨j,ij,jq⟩ := (readA q).mp qA
    obtain ⟨R⟩ := view.roots j q jq
    obtain ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    have r := pack ij jq R vR
    have n := nf.2 q N (v 3) s.row r.row
    have len := Z.1.eq_of_same_members α (v 1) fun t =>
      (s.history.diagram.model_domain t).trans (n.symm ▸ r.history.diagram.model_domain t).symm
    exact ⟨j,ij,jq,R,v,vR,len,n,gf.2 q G (v 4) s.map r.map,hf.2 q H (v 5) s.filter r.filter⟩
  have zκ := limK.1.empty_mem_of_nonempty K limK.2.1 zero
  obtain ⟨T,N,G,H,hist,keep,trel,nread,gread,hread⟩ := cl_history_prefix_union_l Z limK.1 zκ
    nf gf hf nd gd hd supply (by
      intro x xk
      obtain ⟨j,q,ij,jq,R,xr⟩ := next x xk
      obtain ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
      obtain ⟨_,_,_,_,_,last,_⟩ := cl_chain_archive_read_l Z hw P R root vR
      exact ⟨q,v 1,v 2,v 3,v 4,v 5,pack ij jq R vR,(last x).mpr (.inl xr)⟩) (by
      intro p q α β T U N L G F H V a b t ta tb
      obtain ⟨j,ij,jp,R,v,vR,ea,en,eg,eh⟩ := recover a
      obtain ⟨l,il,lq,S,w,wS,eb,el,ef,ev⟩ := recover b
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
  obtain ⟨T',to,tr,_⟩ := it_linear_order_l k lim.1
  have tr' a b : Rd_entry_d a b (e T') ↔ M.mem a Q.k.val ∧ M.mem b Q.k.val ∧ (a = b ∨ M.mem a b) := by
    constructor
    · intro ab
      obtain ⟨i,j,ij,rfl,rfl⟩ := pull ab
      obtain ⟨ik,jk,h⟩ := (tr i j).mp ij
      exact ⟨mem.mpr ik,mem.mpr jk,h.imp (congrArg e) mem.mpr⟩
    · rintro ⟨ak,bk,h⟩
      obtain ⟨i,ik,rfl⟩ := (full Q.k a).mp ak
      obtain ⟨j,jk,rfl⟩ := (full Q.k b).mp bk
      exact (rd i j T').mp ((tr i j).mpr ⟨ik,jk,h.imp (fun eq => ei eq) mem.mp⟩)
  have rel : M.IsSetRelation I (e T') := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full T' x).mp hx
    obtain ⟨i,j,tag⟩ := to.relation y hy
    exact ⟨i.val,j.val,image_kpair_l e full tag⟩
  have et := rel.eq_of_pairMember_iff Z.1 hist.diagram.order.relation (fun a b => (tr' a b).trans (trel a b).symm)
  have inside (F : W.Domain) (Y : M.Domain)
      (h : ∀ x, M.mem x Y ↔ ∃ q A, Rd_entry_d q A (e F) ∧ M.mem x A) :
      ∃ Y' : W.Domain, e Y' = Y := by
    obtain ⟨Y',yu,_⟩ := cl_union_graph_l k F
    refine ⟨Y',Z.1.eq_of_same_members _ _ fun x => ?_⟩
    constructor
    · intro xy
      obtain ⟨y,hy,rfl⟩ := (full Y' x).mp xy
      obtain ⟨q,A,qA,ya⟩ := (yu y).mp hy
      exact (h _).mpr ⟨q.val,A.val,(rd q A F).mp qA,mem.mpr ya⟩
    · intro xy
      obtain ⟨q,A,qA,xa⟩ := (h x).mp xy
      obtain ⟨q,A,qA',rfl,rfl⟩ := pull qA
      obtain ⟨y,ya,rfl⟩ := (full A x).mp xa
      exact mem.mpr ((yu y).mpr ⟨q,A,qA',ya⟩)
  obtain ⟨N',en⟩ := inside N₀ N nread
  obtain ⟨G',eg⟩ := inside G₀ G gread
  obtain ⟨H',eh⟩ := inside H₀ H hread
  refine ⟨T',N',G',H',?_,to,fun t s hs ht => (tr t s).mpr ⟨lim.1.transitive s hs t ht,hs,.inr ht⟩,?_,?_,?_⟩
  · change Co_trans_history_d Z ω z P.c P.k.val P.J.val Q.k.val (e T') (e N') (e G') (e H')
    rwa [et,en,eg,eh]
  · intro x xk
    obtain ⟨j,q,ij,jq,R,xr⟩ := next x xk
    obtain ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    obtain ⟨_,_,_,_,h,last,_,_,_,zf,kf,_⟩ := cl_chain_archive_read_l Z hw P R root vR
    have atR := keep (pack ij jq R vR) R.k.val last.predecessor_mem
    have zr := h.diagram.order.forward _ _ (h.diagram.map_bound_l Z zf)
    have leg : It_map_d (e G') z R.k.val (v 14) := by
      rw [eg]
      exact (atR.arrows z zr (v 14)).mp zf
    exact ⟨R.k.val,below jq R,xr,v 14,leg,kf⟩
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
    obtain ⟨j,q,ij,jq,R,tk⟩ := next t tκ
    obtain ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict ij first jq P R)
    obtain ⟨own,_,_,_,_,last,_⟩ := cl_chain_archive_read_l Z hw P R root vR
    have td₀ := ((keep (pack ij jq R vR) t ((last t).mpr (.inl tk))).model d).mpr td'
    obtain ⟨C,cD,f,fD,cover⟩ := view.counted j q jq
    have dC := Rt_tuple_d.members_l R.code cover.1 cover.2.1 0
    have nC := cover.1 R.D dC (v 3) (own 3)
    have cC := (rd_entry_transitive_l cover.1 nC td₀).2
    obtain ⟨w,wd,yw⟩ := (kpair_union_l M src.1.1 Y).mpr (.inl rfl)
    exact ⟨C,cD,f,fD,cover.1,cover.1 w (cover.1 d cC w wd) Y yw,cover.2.2⟩

end YesMetaZFC.SetTheory.Pmax
