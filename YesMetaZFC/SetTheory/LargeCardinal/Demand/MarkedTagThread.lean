import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTagPool

/-! # 沿固定标签列推前保留整塔可数完备性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每项测试属于实际带标签表中由两个前缀选定的同一行。 -/
noncomputable def Td_tag_thread_large_d (L A h t G E : M.Domain) : Prop :=
  ∀ n Q, Rd_entry_d n Q E → ∃ k s v V,
    Td_tag_index_d n L A k s v ∧ M.MemberSubset s h ∧ M.MemberSubset v t ∧
      Rd_entry_d k V G ∧ M.mem Q V

private set_predicate Td_tag_pull_test_d / td_tag_pull_test_m
    (o L A B P F U₀ h t E n R) in M :=
  ⟪∃ Q s v k X Y U f,
    rd_entry0_sat_l(n,Q,E) ∧ Td_tag_index_d(n,L,A,k,s,v) ∧ s ⊆ h ∧ v ⊆ t ∧
    (∀ x, x ∈ X ↔ Fn0_d(n,B,x)) ∧ (∀ y, y ∈ Y ↔ Fn0_d(n,P,y)) ∧
    Td_tag_source_d(o,F,U₀,n,s,U) ∧ Td_tag_map_d(v,n,P,X,Y,f) ∧
    FilterZF.pull_sat_l(X,f,Q,R) ∧ R ∈ U⟫

/-- 同时拉回整张带标签测试表，在原塔取共同线程，再按固定标签逐坐标配对。 -/
theorem Td_tag_measure_pool_d.thread_l (CM : M.Models ZFC)
    {ω o L A B P T F U₀ K G U_t H h t C E : M.Domain}
    (pool : Td_tag_measure_pool_d Z ω o L A B P T F U₀ K G U_t)
    (pair : M.IsCartesianProduct I P A B)
    (words : Fseq_space_d I ω B H)
    (ft : Fn0_d ω A t) (complete : Td_thread_complete_d Z ω o L B H h F U₀)
    (tests : Fn0_d ω C E) (large : Td_tag_thread_large_d L A h t G E) :
    ∃ b, Fn0_d ω P b ∧
      ∀ n Q, Rd_entry_d n Q E → ∃ r, M.mem r Q ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 10 := ⟨fun i => [E,t,h,U₀,F,P,B,A,L,o].get i,fun _ => o⟩
  let φ : BinarySchema 10 := {code := closedₛ (td_tag_pull_test_m (.bound 11) (.bound 10) (.bound 9)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n R : φ.denote ρ n R ↔ Td_tag_pull_test_d o L A B P F U₀ h t E n R :=
    readₛ td_tag_pull_test_sat_l Z.1 ..
  obtain_dep ⟨C₀,A₀,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (by
    intro n nw
    obtain_dep ⟨Q,_,nQ⟩ := tests.2.1 n nw
    obtain_dep ⟨k,s,v,V,at₀,sh,vt,kV,qV⟩ := large n Q nQ
    obtain_dep ⟨n',s',v',X,Y,U,f,at₁,hX,hY,src,map,ed⟩ := pool.row k V kV
    obtain_dep ⟨es,ev⟩ := kpair_injective_l M at₁.1 at₀.1
    subst s' v'
    have eq := (fn0_function_l kp at₁.2.1).2.1.eq Z.1 (fn0_function_l kp at₀.2.1).2.1
    subst n'
    obtain_dep ⟨R,rR⟩ := ed_pull_l Z X f Q
    have sub := ((ed Q).mp qV).1
    exact ⟨R,(sat n R).mpr ⟨Q,s,v,k,X,Y,U,f,nQ,at₀,sh,vt,hX,hY,src,map,rR,
      (ed.member_l Z.1 sub rR).mp qV⟩⟩)
  obtain_dep ⟨D,power⟩ := ZF.exists_powerSet Z H
  have test := fun n R (nR : Rd_entry_d n R A₀) => (sat n R).mp (read n R nR)
  have dom : M.IsSetFunctionFromTo I A₀ ω D := by
    refine ⟨fn.1,fn.2.1,fun n nw => ?_⟩
    obtain_dep ⟨R,_,nR⟩ := fn.2.2 n nw
    obtain_dep ⟨_,_,_,_,X,_,_,f,_,_,_,_,hX,_,_,_,pull,_⟩ := test n R nR
    have small : M.MemberSubset R H := fun a ha =>
      (words a).mpr ⟨n,nw,fn0_function_l kp ((hX a).mp ((pull a).mp ha).1)⟩
    exact ⟨R,(power R).mpr small,nR⟩
  have orig : Td_thread_large_d o L h F U₀ A₀ := by
    intro n R nR
    obtain_dep ⟨Q,s,v,k,X,Y,U,f,nQ,idx,sh,vt,hX,hY,src,map,pull,rU⟩ := test n R nR
    rcases src with ⟨rfl,rfl⟩ | sU
    · exact .inl ⟨rfl,rU⟩
    · exact .inr ⟨s,U,idx.2.1,sh,sU,rU⟩
  obtain_dep ⟨a,fa,thread⟩ := complete D A₀ power (fn0_of_function_l kp dom) orig
  obtain_dep ⟨b,fb,zip⟩ := td_zip_exists_l Z pair ft (fn0_of_function_l kp fa)
  refine ⟨b,fb,fun n Q nQ => ?_⟩
  obtain_dep ⟨R,_,nR⟩ := dom.2.2 n (tests.bound_l nQ).1
  obtain_dep ⟨Q',s,v,k,X,Y,U,f,nQ',idx,sh,vt,hX,hY,src,map,pull,rU⟩ := test n R nR
  have e := (fn0_function_l kp tests).1.2 n Q' Q nQ' nQ
  subst Q'
  obtain_dep ⟨p,pR,fp,pa⟩ := thread n R nR
  obtain_dep ⟨pX,r,rQ,pr⟩ := (pull p).mp pR
  obtain_dep ⟨_,fr,rr⟩ := (map.1 p r).mp pr
  exact ⟨r,rQ,fr,(Td_zip_d.subset_l Z idx.2.2 fp fr rr zip).mpr ⟨vt,pa⟩⟩

private set_predicate Td_tag_tower_entry_d / td_tag_tower_entry_m (L A h t G n U) in M :=
  ⟪∃ k s v, Td_tag_index_d(n,L,A,k,s,v) ∧ s ⊆ h ∧ v ⊆ t ∧ rd_entry0_sat_l(k,U,G)⟫

/-- 整塔在任意两个相容的实际维数上具有同一前缀逆像方程。 -/
noncomputable def Td_coherent_tower_d (P N : M.Domain) : Prop :=
  ∀ n m U V, Rd_entry_d n U N → Rd_entry_d m V N → M.MemberSubset n m →
    ∃ X Y, (∀ a, M.mem a X ↔ Fn0_d n P a) ∧ (∀ a, M.mem a Y ↔ Fn0_d m P a) ∧
      ∀ D, M.MemberSubset D X → ∃ E,
        (∀ y, M.mem y E ↔ M.mem y Y ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
        (M.mem D U ↔ M.mem E V)

/-- 在实际标记枝和固定标签列上，整个推前测度序列由替换构造。
    原塔的投影律和整塔可数完备性一并保留。 -/
theorem Td_tag_measure_pool_d.tower_l (CM : M.Models ZFC)
    {ω o L A B P T F U₀ K G U_t H H' h t χ L' J γ S Uₚ : M.Domain}
    (tab : Td_tag_measure_pool_d Z ω o L A B P T F U₀ K G U_t)
    (old : Td_measure_pool_d Z ω χ o L' L J B γ S F U₀ Uₚ) (empty : ∀ x, ¬ M.mem x o)
    (hw : M.IsOmega ω) (mark : Fseq_space_d I ω L H') (words : Fseq_space_d I ω B H)
    (pair : M.IsCartesianProduct I P A B)
    (fh : M.IsSetFunctionFromTo I h ω L) (hb : Branch_d H' T h) (ft : Fn0_d ω A t)
    (complete : Td_thread_complete_d Z ω o L B H h F U₀) :
    ∃ N, Fn0_d ω U_t N ∧
      (∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ ∃ k s v,
        Td_tag_index_d n L A k s v ∧ M.MemberSubset s h ∧ M.MemberSubset v t ∧ Rd_entry_d k U G) ∧
      Td_coherent_tower_d P N ∧
      ∀ C E, Fn0_d ω C E →
        (∀ n Q, Rd_entry_d n Q E → ∃ U, Rd_entry_d n U N ∧ M.mem Q U) →
        ∃ b, Fn0_d ω P b ∧ ∀ n Q, Rd_entry_d n Q E →
          ∃ r, M.mem r Q ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 5 := ⟨fun i => [G,t,h,A,L].get i,fun _ => L⟩
  let φ : BinarySchema 5 := {code := closedₛ (td_tag_tower_entry_m (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n U : φ.denote ρ n U ↔ Td_tag_tower_entry_d L A h t G n U :=
    readₛ td_tag_tower_entry_sat_l Z.1 ..
  let tf := fn0_function_l kp ft
  obtain_dep ⟨N,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := U_t)
    (fun n nw => by
      obtain_dep ⟨s,sT,sh⟩ := (tree_branch_l I Z hw mark fh).mp hb n nw
      have fs := sh.isSetFunctionFromTo fh (hw.transitive kp n nw)
      obtain_dep ⟨v,fv,vt,_⟩ := ds_prefix_l I Z hw tf nw
      obtain_dep ⟨k,kv⟩ := (I).total s v
      have idx : Td_tag_index_d n L A k s v := ⟨kv,fn0_of_function_l kp fs,fn0_of_function_l kp fv⟩
      have kK := (tab.domain k).mpr ⟨n,s,v,nw,sT,idx⟩
      obtain_dep ⟨U,_,kU⟩ := tab.function.2.2 k kK
      exact ⟨U,(sat n U).mpr ⟨k,s,v,idx,
        (ds_restrict_iff_l I fs fh.1).mp sh,(ds_restrict_iff_l I fv tf.1).mp vt,kU⟩⟩)
    (fun n _ U V hU hV => by
      obtain_dep ⟨k,s,v,i,sh,vt,kU⟩ := (sat n U).mp hU
      obtain_dep ⟨l,s',v',j,sh',vt',lV⟩ := (sat n V).mp hV
      have es := ((ds_restrict_iff_l I (fn0_function_l kp j.2.1) fh.1).mpr sh').eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp i.2.1) fh.1).mpr sh)
      have ev := ((ds_restrict_iff_l I (fn0_function_l kp j.2.2) tf.1).mpr vt').eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp i.2.2) tf.1).mpr vt)
      subst s' v'
      have el := kpair_unique_l M Z.1 j.1 i.1
      exact tab.function.1.2 k U V kU (el ▸ lV))
    (fun n U nw row => by
      obtain_dep ⟨k,_,_,_,_,_,kU⟩ := (sat n U).mp row
      exact tab.function.output_mem_of_pairMember kU)
  have read n U := (graph n U).trans (and_congr_right fun _ => sat n U)
  refine ⟨N,fn0_of_function_l kp fn,read,?_,?_⟩
  · intro n m U V nU mV nm
    obtain_dep ⟨_,k,s,v,is,sh,vt,kU⟩ := (read n U).mp nU
    obtain_dep ⟨_,l,r,w,ir,rh,wt,lV⟩ := (read m V).mp mV
    have fs := fn0_function_l kp is.2.1
    have fv := fn0_function_l kp is.2.2
    have sr := ds_prefix_mono_l I fs (fn0_function_l kp ir.2.1).1 ((ds_restrict_iff_l I fs fh.1).mpr sh)
      ((ds_restrict_iff_l I (fn0_function_l kp ir.2.1) fh.1).mpr rh) nm
    have vw := ds_prefix_mono_l I fv (fn0_function_l kp ir.2.2).1 ((ds_restrict_iff_l I fv tf.1).mpr vt)
      ((ds_restrict_iff_l I (fn0_function_l kp ir.2.2) tf.1).mpr wt) nm
    obtain_dep ⟨X,Y,x,y,project⟩ := tab.project_l Z old empty is ir sr vw kU lV
    exact ⟨X,Y,fun z => (x z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,
      fun z => (y z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,project⟩
  · intro C E tests large
    apply tab.thread_l Z CM pair words ft complete tests
    intro n Q nQ
    obtain_dep ⟨U,nU,qU⟩ := large n Q nQ
    obtain_dep ⟨_,k,s,v,idx,sh,vt,kU⟩ := (read n U).mp nU
    exact_pack ⟨k,s,v,U,idx,sh,vt,kU,qU⟩

end YesMetaZFC.SetTheory.LargeCardinal
