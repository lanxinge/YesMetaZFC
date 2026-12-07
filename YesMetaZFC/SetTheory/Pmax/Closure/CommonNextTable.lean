import YesMetaZFC.SetTheory.Pmax.Closure.CommonNextArchive

/-! # 同时迭代的后继封闭：原档案、载体和理想三列再次形成实际行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_next_record_d / cl_next_record_m (ω z δ a β a' E N' J' j i s)
    in M using K, K.1 :=
  ⟪∃ p r, ∃ v : 19, ∃ w : 19,
    rd_entry0_sat_l(i,p,E) ∧ rd_entry0_sat_l(r,s,j) ∧ rt_tuple_sat_l(v,r) ∧
    Cl_limit_record_d(ω,z,δ,a,p,v) ∧ rt_tuple_sat_l(w,s) ∧ Cl_limit_record_d(ω,z,β,a',p,w) ∧
    rd_entry0_sat_l(i,w[12] ,N') ∧ rd_entry0_sat_l(i,w[15] ,J')⟫

private set_predicate Cl_next_leg_d / cl_next_leg_m (N N' j i f) in M using (Extensional M) :=
  ⟪∃ Y A, rd_entry0_sat_l(i,Y,N) ∧ rd_entry0_sat_l(i,A,N') ∧ Res0_d(f,j,Y,A)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一次共同超幂的实际坍塌重建全部行表字段，且全局档案列直接收集原档案的像。 -/
theorem Cl_limit_row_table_d.next_table_l
    {ω Ω z δ a E F N J X U R G c P C T V e D k b B β : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ i L A, Rd_entry_d i L J → M.mem A L → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (be : Rd_entry_d b β e) (count : M.CardinalLessOrEqual I β ω) :
    ∃ j a' F' N' J' H, Cl_limit_row_table_d CM ω Ω z β a' E F' N' J' V ∧
      M.IsSetInjectionFromTo I j X V ∧ (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧
        ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e) ∧
      Rd_entry_d δ β j ∧ M.mem δ β ∧ (∀ t, M.mem t δ → Rd_entry_d t t j) ∧ Rd_entry_d a a' j ∧
      (∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j) ∧
      (∀ i L', Rd_entry_d i L' J' ↔ ∃ L, Rd_entry_d i L J ∧ Rd_entry_d L L' j) ∧
      (M.IsSetFunction I H ∧ M.IsDomainOf I ω H) ∧
      (∀ i Y A f c R d S, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d i f H →
        Smem_d I c Y R → Smem_d I d A S → Smap_d I ω c d Y A f ∧
        ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
      (∀ i s, Rd_entry_d i s F' → ∃ r, Rd_entry_d r s j ∧ Cl_limit_code_d ω z δ a E i r) ∧
      ∀ A y, M.MemberSubset A δ → Rd_entry_d A y j → (M.mem δ y ↔ M.mem A U) := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨A,ia⟩ := (raw.function.2 i).mp iw
  have kb := (raw.critical i A ia).1
  have crit : Cl_const0_d δ G P δ b := ⟨k,model.map.projection.input_mem_of_pairMember kb,kb,
    fun t ht => (raw.critical_const t δ).mpr ⟨ht,rfl⟩⟩
  obtain_dep ⟨_,_,j,_,_,_,inj,read,jβ,δβ,fix,trace⟩ :=
    h.common_seed_l CM wf hw u sub norm avoid rel pool model iso crit be
  obtain_dep ⟨N',J',nn,jj,carriers,ideals,un,small,links⟩ :=
    h.row_images_l CM hw u rel pool model raw iso inj.1 read jβ count
  have aX : M.mem a X := by
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
    obtain_dep ⟨l,si,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,lY⟩ := (h.models.2 l).mp lw
    obtain_dep ⟨U,lJ⟩ := (h.ideals.2 l).mp lw
    obtain_dep ⟨_,_,_,p,r,v,_,_,rW,code,cert,_,_⟩ := h.link si.predecessor_mem iy il lY lJ
    obtain_dep ⟨_,_,_,work,_⟩ := h.theory l W U lY lJ
    exact (h.union a).mpr ⟨l,lw,W,lY,cert.2.2.2.1 ▸ Rt_tuple_d.members_l code work.transitive rW 17⟩
  obtain_dep ⟨a',_,aa⟩ := inj.1.2.2 a aX
  have archive {i l A W S T : M.Domain} (il : M.mem i l)
      (ia : Rd_entry_d i A N') (is : Rd_entry_d i S J') (lw : Rd_entry_d l W N') (lt : Rd_entry_d l T J') :
      ∃ p s, ∃ _root : Co_pmax_condition_d Z ω Ω z p, ∃ w : Fin 19 → M.Domain,
        Rd_entry_d i p E ∧ Kh_counted_in_d W ω p ∧ M.mem s W ∧ Rt_tuple_d w s ∧
        Cl_limit_record_d ω z β a' p w ∧ w 12 = A ∧ w 15 = S ∧
        (∀ Y, Rd_entry_d i Y N → ∃ f, (∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
          ∀ c R d S, Smem_d I c Y R → Smem_d I d A S → Smap_d I ω c d Y A f) ∧
        ∃ r v, Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ Rd_entry_d r s j := by
    obtain_dep ⟨Y,iy,ya⟩ := (carriers i A).mp ia
    obtain_dep ⟨Y₀,lY,yw⟩ := (carriers l W).mp lw
    obtain_dep ⟨L,iL,ls⟩ := (ideals i S).mp is
    obtain_dep ⟨L₀,lL,_⟩ := (ideals l T).mp lt
    obtain_dep ⟨p,s,root,w,ip,hc,sw,tuple,new,wy,wL,leg,r,v,_,old,record,rs⟩ :=
      h.next_archive_l CM wf hw zero ef u sub norm (avoid l L₀ · lL ·)
        rel pool model raw iso inj.1 read δβ jβ fix aa il iy iL lY lL ya ls yw
    exact_pack ⟨p,s,root,w,ip,hc,sw,tuple,new,wy,wL,fun Y' iy' => h.models.1.2 i Y Y' iy iy' ▸ leg,
      r,v,old,record,rs⟩
  let φ : BinarySchema 10 := {
    code := closedₛ cl_next_record_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest }
  let ρ : Env M 10 := ⟨fun i => [ω,z,δ,a,β,a',E,N',J',j].get i,fun _ => a⟩
  have sat i s : φ.denote ρ i s ↔ Cl_next_record_d ω z δ a β a' E N' J' j i s :=
    readₛ cl_next_record_sat_l K ..
  obtain_dep ⟨_,F',ff,chosen⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun i iw => by
    obtain_dep ⟨Y,_,iy⟩ := nn.2.2 i iw
    obtain_dep ⟨L,_,il⟩ := jj.2.2 i iw
    obtain_dep ⟨l,si,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,_,lY⟩ := nn.2.2 l lw
    obtain_dep ⟨T,_,lJ⟩ := jj.2.2 l lw
    obtain_dep ⟨p,s,_,w,ip,_,_,tuple,record,wy,wL,_,r,v,old,oldRecord,rs⟩ :=
      archive si.predecessor_mem iy il lY lJ
    exact ⟨s,(sat i s).mpr ⟨p,r,v,w,ip,rs,old,oldRecord,tuple,record,wy.symm ▸ iy,wL.symm ▸ il⟩⟩)
  have row i A S (ia : Rd_entry_d i A N') (is : Rd_entry_d i S J') :
      ∃ p, ∃ _root : Co_pmax_condition_d Z ω Ω z p, ∃ r, ∃ v : Fin 19 → M.Domain,
        Rd_entry_d i p E ∧ Rd_entry_d i r F' ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z β a' p v ∧
        v 12 = A ∧ v 15 = S := by
    obtain_dep ⟨r,ir⟩ := (ff.2.1 i).mp (nn.input_mem_of_pairMember ia)
    obtain_dep ⟨p,_,_,w,ip,_,_,_,tuple,cert,iw,iL⟩ := (sat i r).mp (chosen i r ir)
    obtain_dep ⟨Y,iy,_⟩ := (carriers i A).mp ia
    obtain_dep ⟨L,il,_⟩ := (ideals i S).mp is
    obtain_dep ⟨p₀,root,_,_,ip₀,_,_,_,_,_⟩ := h.row i Y L iy il
    have eq := ef.2 i p₀ p ip₀ ip
    subst p₀
    exact_pack ⟨p,root,r,w,ip,ir,tuple,cert,nn.1.2 i _ _ iw ia,jj.1.2 i _ _ iL is⟩
  have result : Cl_limit_row_table_d CM ω Ω z β a' E F' N' J' V := by
    refine ⟨⟨⟨ff.1,ff.2.1⟩,⟨nn.1,nn.2.1⟩,⟨jj.1,jj.2.1⟩,?_,row,?_,?_,un,iso.transitive⟩,small⟩
    · intro i s h
      obtain_dep ⟨p,_,_,w,ip,_,_,_,tuple,cert,_,_⟩ := (sat i s).mp (chosen i s h)
      exact ⟨p,w,ip,tuple,cert⟩
    · intro i A S ia is
      obtain_dep ⟨_,root,_,_,_,_,_,cert,wy,wL⟩ := row i A S ia is
      exact wy ▸ wL ▸ cl_limit_record_theory_l Z wf hw root cert
    · intro i l A W S T il ia is lw lt
      obtain_dep ⟨aW,trace,count⟩ := links i l A W S T il ia is lw lt
      obtain_dep ⟨p,s,_,w,ip,hc,sw,tuple,cert,wy,wL,_,_⟩ := archive il ia is lw lt
      exact_pack ⟨aW,trace,count,p,s,w,ip,hc,sw,tuple,cert,wy,wL⟩
  let ψ : BinarySchema 3 := {code := closedₛ cl_next_leg_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let η : Env M 3 := ⟨fun i => [N,N',j].get i,fun _ => j⟩
  have satLeg i f : ψ.denote η i f ↔ Cl_next_leg_d N N' j i f := readₛ cl_next_leg_sat_l Z.1 ..
  obtain_dep ⟨_,H,hH,legs⟩ := ZFC.collect_choice_l I CM ψ η ω (fun i iw => by
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨A,_,ia⟩ := nn.2.2 i iw
    obtain_dep ⟨f,cut⟩ := res0_exists_l K j Y A
    exact ⟨f,(satLeg i f).mpr ⟨Y,A,iy,ia,cut⟩⟩)
  have arrows i Y A f c R d S (iy : Rd_entry_d i Y N) (ia : Rd_entry_d i A N')
      (if₀ : Rd_entry_d i f H) (src : Smem_d I c Y R) (dst : Smem_d I d A S) :
      Smap_d I ω c d Y A f ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j := by
    obtain_dep ⟨Y',A',iy',ia',cut⟩ := (satLeg i f).mp (legs i f if₀)
    have yy := h.models.1.2 i Y' Y iy' iy
    have bb := nn.1.2 i A' A ia' ia
    subst Y' A'
    have iw := nn.input_mem_of_pairMember ia
    obtain_dep ⟨L,_,iL⟩ := jj.2.2 i iw
    obtain_dep ⟨l,si,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,_,lY⟩ := nn.2.2 l lw
    obtain_dep ⟨T,_,lJ⟩ := jj.2.2 l lw
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,leg,_⟩ := archive si.predecessor_mem ia iL lY lJ
    obtain_dep ⟨g,vals,map⟩ := leg Y iy
    have em := map c R d S src dst
    have entries x y : Rd_entry_d x y f ↔ Rd_entry_d x y g := (cl_restrict_entry_l cut).trans
      ⟨fun ⟨xy,_,edge⟩ => (vals x y).mpr ⟨xy,edge⟩,fun edge =>
        let read := (vals x y).mp edge
        ⟨read.1,em.1.1.output_mem_of_pairMember edge,read.2⟩⟩
    have shape : M.IsSetRelation I f := fun p hp => by
      obtain_dep ⟨x,_,y,_,tag⟩ := cut.2.1 p hp
      exact ⟨x,y,tag⟩
    have eq := shape.eq_of_pairMember_iff Z.1 em.1.1.1.1 entries
    exact ⟨eq.symm ▸ em,eq.symm ▸ vals⟩
  refine_pack ⟨j,a',F',N',J',H,result,inj,read,jβ,δβ,fix,aa,carriers,ideals,⟨hH.1,hH.2.1⟩,arrows,?_,trace⟩
  intro i s is
  obtain_dep ⟨p,r,v,_,ip,rs,tuple,cert,_,_,_,_⟩ := (sat i s).mp (chosen i s is)
  exact_pack ⟨r,rs,p,v,ip,tuple,cert⟩

/-- 在任一已有实际行表的可数阶段执行下一次同时超幂。
    结果的高度是原各行序数高度的并，且新行表可直接再次输入同一定理。 -/
theorem Cl_limit_row_table_d.simultaneous_next_l {ω Ω z δ a E F N J X U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (sub : M.MemberSubset U X) (u : Sf_ultra_d X δ U) (norm : Cl_normal_d X δ U)
    (avoid : ∀ i L A, Rd_entry_d i L J → M.mem A L → ¬ M.mem A U) :
    ∃ W R G c P C T V e β j a' F' N' J' H,
      (∀ θ, M.mem θ W ↔ ∃ i Y, Rd_entry_d i Y N ∧ ∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
      M.IsUnionOf β W ∧ M.IsLimitOrdinal β ∧ M.mem β Ω ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) ∧
      Rp_model_d I δ X U R c G P C T ∧ Wc_iso_d C T V e ∧
      Cl_limit_row_table_d CM ω Ω z β a' E F' N' J' V ∧ M.IsSetInjectionFromTo I j X V ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e) ∧
      Rd_entry_d δ β j ∧ M.mem δ β ∧ (∀ t, M.mem t δ → Rd_entry_d t t j) ∧ Rd_entry_d a a' j ∧
      (∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j) ∧
      (∀ i L', Rd_entry_d i L' J' ↔ ∃ L, Rd_entry_d i L J ∧ Rd_entry_d L L' j) ∧
      (M.IsSetFunction I H ∧ M.IsDomainOf I ω H) ∧
      (∀ i Y A f c R d S, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d i f H →
        Smem_d I c Y R → Smem_d I d A S → Smap_d I ω c d Y A f ∧
        ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
      (∀ i s, Rd_entry_d i s F' → ∃ r, Rd_entry_d r s j ∧ Cl_limit_code_d ω z δ a E i r) ∧
      ∀ A y, M.MemberSubset A δ → Rd_entry_d A y j → (M.mem δ y ↔ M.mem A U) := by
  obtain_dep ⟨W,R,G,c,P,C,T,k,b,B,β,_,D,V,e,heights,rel,pool,model,raw,un,ord,_,count,iso,be⟩ :=
    h.simultaneous_successor_l CM wf hw zero hΩ ef sub u norm avoid
  obtain_dep ⟨j,a',F',N',J',H,next,inj,read,δj,δβ,fix,aa,models,ideals,hH,legs,archives,trace⟩ :=
    h.next_table_l CM wf hw zero ef u sub norm avoid rel pool model raw iso be count
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨A,ia⟩ := (next.models.2 i).mp iw
  obtain_dep ⟨L,iL⟩ := (next.ideals.2 i).mp iw
  obtain_dep ⟨_,_,_,src,_⟩ := next.theory i A L ia iL
  exact_pack ⟨W,R,G,c,P,C,T,V,e,β,j,a',F',N',J',H,heights,un,src.limit,(hΩ.2 β ord).mpr count,
    rel,pool,model,iso,next,inj,read,δj,δβ,fix,aa,models,ideals,hH,legs,archives,trace⟩

end YesMetaZFC.SetTheory.Pmax
