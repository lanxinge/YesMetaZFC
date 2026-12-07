import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

section _merged_0_MeasureCommonPrefix
/-! # 候选测试沿全部前缀闭合 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_prefix_hit_d / rq_prefix_hit_m (P U_t K₀ F t v) in M :=
  ⟪∀ r ∈ K₀, r ⊆ t → ∀ l k D, Fn0_d(l,U_t,r) → KP.succ0_sat_l(l,k) →
    rd_entry0_sat_l(r,D,F) → ∃ u ∈ D, Fn0_d(k,P,u) ∧ u ⊆ v⟫

include Z in
/-- 缩短两个分量后，较早的测试仍由同一个支撑前缀见证。 -/
theorem Rq_prefix_hit_d.restrict_l {ω P U_t K₀ F t v s u n : M.Domain}
    (hw : M.IsOmega ω) (nw : M.mem n ω) (fs : Fn0_d n U_t s)
    (fu : M.IsSetFunctionFromTo I u n P) (vf : M.IsSetFunction I v)
    (st : M.MemberSubset s t) (uv : M.IsRestrictionOf I u v n)
    (hit : Rq_prefix_hit_d P U_t K₀ F t v) : Rq_prefix_hit_d P U_t K₀ F s u := by
  let kp := ZF.modelsKP Z
  intro r rK rs l k D fr suc rd
  obtain_dep ⟨U,_,kU⟩ := fr.2.1 k suc.predecessor_mem
  have kn := (fs.bound_l (kU.elim fun a h => ⟨a,h.1,rs a h.2⟩)).1
  obtain_dep ⟨p,pD,fp,pv⟩ := hit r rK (fun a h => st a (rs a h)) l k D fr suc rd
  have pf := fn0_function_l kp fp
  exact ⟨p,pD,fp,ds_prefix_mono_l I pf fu.1 ((ds_restrict_iff_l I pf vf).mpr pv) uv
    (((hw.isOrdinal kp).mem nw).transitive.memberSubset kn)⟩

private set_predicate Rq_prefix_pull_d / rq_prefix_pull_m (P U_t F t X U k E) in M :=
  ⟪E ∈ U ∧ ∃ l r D, Fn0_d(l,U_t,r) ∧ KP.succ0_sat_l(l,k) ∧ r ⊆ t ∧
    rd_entry0_sat_l(r,D,F) ∧ ∀ v, v ∈ E ↔ v ∈ X ∧ ∃ u ∈ D, Fn0_d(k,P,u) ∧ u ⊆ v⟫

include Z in
theorem Rq_common_table_d.row_at_l {ω P Q T x B G U_t K K₀ C F t D m n U : M.Domain}
    (c : Rq_common_table_d Z ω P Q T x B G U_t K K₀ C F)
    (hw : M.IsOmega ω) (mw : M.mem m ω) (ft : Fn0_d m U_t t) (s : M.SuccessorOf m n)
    (nU : Rd_entry_d n U t) (td : Rd_entry_d t D F) :
    M.mem D U ∧ ∀ v, M.mem v D → Fn0_d n P v ∧
      ∀ N, M.mem N B → M.MemberSubset t N → ∀ A R,
        Rd_entry_d N A G → Rd_entry_d n R A → M.mem v R := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨l,k,V,X,E,ft',s',kV,xx,_,du,law⟩ := c.row t D td
  have e := (fn0_function_l kp ft').2.1.eq Z.1 (fn0_function_l kp ft).2.1
  subst l
  have nk := hw.transitive kp m mw n s.predecessor_mem
  have e := s.predecessor_eq Z.1 ((hw.isOrdinal kp).mem nk) s'
  subst k
  have e := (fn0_function_l kp ft).1.2 n V U kV nU
  subst V
  exact ⟨du,fun v vd => ⟨(xx v).mp ((law v).mp vd).1,((law v).mp vd).2.2⟩⟩

/-- 固定实际候选 t，沿每个较短候选的投影把共同测试拉回最后一维。
    只需在最后一维对内部有限列取交。 -/
theorem Rq_common_table_d.prefix_large_l (CM : M.Models ZFC)
    {ω P Q T x B G U_t L K K₀ C F t m n U X : M.Domain}
    (c : Rq_common_table_d Z ω P Q T x B G U_t K K₀ C F)
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L) (tree : Tree_d L K)
    (cand : Rq_candidate_d ω P Q T x t) (tk : M.mem t K)
    (mw : M.mem m ω) (ft : Fn0_d m U_t t) (s : M.SuccessorOf m n)
    (nU : Rd_entry_d n U t) (xx : Rq_words_d n P X)
    (u : FilterZF.IsFilter_d (ℳ := M) X U) :
    ∃ D, M.mem D U ∧ ∀ v, M.mem v D ↔ M.mem v X ∧ Rq_prefix_hit_d P U_t K₀ F t v := by
  let kp := ZF.modelsKP Z
  have nw := hw.transitive kp m mw n s.predecessor_mem
  have tf := fn0_function_l kp ft
  have short k (km : M.mem k m) : M.MemberSubset k n :=
    ((s k).mp km).elim ((hw.isOrdinal kp).mem nw).transitive.memberSubset
      (fun e y hy => (e y).mp hy)
  let ρ : Env M 6 := ⟨fun i => [U,X,t,F,U_t,P].get i,fun _ => n⟩
  let φ : BinarySchema 6 := {code := closedₛ (rq_prefix_pull_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat k E : φ.denote ρ k E ↔ Rq_prefix_pull_d P U_t F t X U k E := readₛ rq_prefix_pull_sat_l Z.1 ..
  obtain_dep ⟨H,J,jf,table⟩ := ZFC.collect_choice_l I CM φ ρ m (fun k km => by
    have kw := hw.transitive kp m mw k km
    obtain_dep ⟨l,b,lw⟩ := hw.1.2 k kw
    have lm : M.MemberSubset l m := fun i il => ((b i).mp il).elim
      (fun ik => ((hw.isOrdinal kp).mem mw).transitive k km i ik) (fun e => (Z.1.eq_of_same_members i k e).symm ▸ km)
    obtain_dep ⟨r,cut⟩ := ZF.exists_restriction Z I t l
    have rf := cut.isSetFunctionFromTo tf lm
    have fr := fn0_of_function_l kp rf
    have rt := (ds_restrict_iff_l I rf tf.1).mp cut
    obtain_dep ⟨V,_,kV⟩ := rf.2.2 k b.predecessor_mem
    have ne : ∃ p, M.mem p r := kV.elim fun p h => ⟨p,h.2⟩
    have rk := tree.2 t tk r ((words r).mpr ⟨l,lw,rf⟩) rt
    obtain_dep ⟨D,_,rd⟩ := c.function.2.2 r ((c.domain r).mpr ⟨rk,ne⟩)
    obtain_dep ⟨dV,dx⟩ := c.row_at_l Z hw lw fr b kV rd
    have kV' := (cut.2 k V |>.mp kV).2
    obtain_dep ⟨Y,W,yy,ww,proj⟩ := cand.2 k n V U kV' nU (short k km)
    have eq := Z.1.eq_of_same_members W X fun v => (ww v).trans (xx v).symm
    subst W
    obtain_dep ⟨E,law,eu⟩ := proj D (fun v vd => (yy v).mpr (dx v vd).1)
    exact ⟨E,(sat k E).mpr ⟨eu.mp dV,l,r,D,fr,b,rt,rd,fun v =>
      (law v).trans (and_congr_right fun _ => exists_congr fun a => and_congr_right fun ad =>
        ⟨fun av => ⟨(dx a ad).1,av⟩,And.right⟩)⟩⟩)
  have read {k E} (ke : Rd_entry_d k E J) := (sat k E).mp (table k E ke)
  have all : Fn0_d m U J := fn0_of_function_l kp ⟨jf.1,jf.2.1,fun k km =>
    (jf.2.2 k km).imp fun E h => ⟨(read h.2).1,h.2⟩⟩
  obtain_dep ⟨A,aU,sub⟩ := FilterZF.finite_meet_l Z hw u.base_l m mw J all
  let ξ : Env M 5 := ⟨fun i => [t,F,K₀,U_t,P].get i,fun _ => n⟩
  let ψ : UnarySchema 5 := {code := closedₛ rq_prefix_hit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z ψ ξ X
  have val v : M.mem v D ↔ M.mem v X ∧ Rq_prefix_hit_d P U_t K₀ F t v :=
    (sep v).trans (and_congr_right fun _ => readₛ rq_prefix_hit_sat_l Z.1 (ξ.push v) ..)
  refine ⟨D,u.2.2.1 A D aU (fun v va => (val v).mpr ⟨u.1 A aU v va,?_⟩)
    (fun v vd => ((val v).mp vd).1),val⟩
  intro r _ rt l k S fr b rs
  have rf := fn0_function_l kp fr
  obtain_dep ⟨V,_,kV⟩ := rf.2.2 k b.predecessor_mem
  have km := tf.input_mem_of_pairMember (kV.elim fun p h => ⟨p,h.1,rt p h.2⟩)
  obtain_dep ⟨E,_,ke⟩ := jf.2.2 k km
  obtain_dep ⟨l',r',S',fr',b',rt',rs',law⟩ := (read ke).2
  have eq := b'.eq Z.1 b
  subst l'
  have eq := ((ds_restrict_iff_l I (fn0_function_l kp fr') tf.1).mpr rt').eq Z.1
    ((ds_restrict_iff_l I rf tf.1).mpr rt)
  subst r'
  have eq := c.function.1.2 r S' S rs' rs
  exact eq ▸ ((law v).mp (sub k E km ke v va)).2

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureCommonPrefix

section _merged_1_MeasurePairTree
/-! # 全部坏候选的同一棵配对树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem Td_zip_d.length_l {n m X Y W t v b : M.Domain} (zip : Td_zip_d t v b)
    (ft : Fn0_d n X t) (fv : Fn0_d n Y v) (fb : Fn0_d m W b) : m = n := by
  apply Z.1.eq_of_same_members
  intro i
  refine ⟨fun im => ?_,fun inn => ?_⟩
  · obtain_dep ⟨p,_,ip⟩ := fb.2.1 i im
    obtain_dep ⟨a,_,ia,_,_⟩ := (zip i p).mp ip
    exact (ft.bound_l ia).1
  · obtain_dep ⟨a,_,ia⟩ := ft.2.1 i inn
    obtain_dep ⟨u,_,iu⟩ := fv.2.1 i inn
    obtain_dep ⟨p,pr⟩ := (I).total a u
    exact (fb.bound_l ((zip i p).mpr ⟨a,u,ia,iu,pr⟩)).1

set_predicate Rq_pair_node_d / rq_pair_node_m (ω P U_t K K₀ F b) in M :=
  ⟪∃ n ∈ ω, ∃ t ∈ K, ∃ v, Fn0_d(n,U_t,t) ∧ Fn0_d(n,P,v) ∧
    Td_zip_d(t,v,b) ∧ Rq_prefix_hit_d(P,U_t,K₀,F,t,v)⟫

/-- 两列采用同长配对。长度为 n 的候选词只规定 k<n 的测试，
    在长度 n 的支撑词上已有足够坐标检验这些测试。 -/
theorem rq_pair_tree_l {ω P Q T x U_t L K K₀ C F B C' G Y H : M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L) (tree : Tree_d L K)
    (c : Rq_common_table_d Z ω P Q T x B G U_t K K₀ C F)
    (bad : Rq_bad_tests_d Z ω P U_t L K B C' G)
    (pair : M.IsCartesianProduct I Y U_t P) (space : Fseq_space_d I ω Y H) :
    ∃ R, Tree_d H R ∧ (∀ b, M.mem b R ↔ M.mem b H ∧ Rq_pair_node_d ω P U_t K K₀ F b) ∧
      ∀ f, M.IsSetFunctionFromTo I f ω Y → ¬ Branch_d H R f := by
  let kp := ZF.modelsKP Z
  let ξ : Env M 6 := ⟨fun i => [F,K₀,K,U_t,P,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 6 := {code := closedₛ (rq_pair_node_m (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain_dep ⟨R,sep⟩ := ZF.separation_exists_d Z φ ξ H
  have val b : M.mem b R ↔ M.mem b H ∧ Rq_pair_node_d ω P U_t K K₀ F b :=
    (sep b).trans (and_congr_right fun _ => readₛ rq_pair_node_sat_l Z.1 (ξ.push b) ..)
  refine ⟨R,⟨fun b hb => ((val b).mp hb).1,?_⟩,val,?_⟩
  · intro b bR d dH db
    obtain_dep ⟨bh,n,nw,t,tk,v,ft,fv,zip,hit⟩ := (val b).mp bR
    obtain_dep ⟨m,mw,bf⟩ := (space b).mp bh
    obtain_dep ⟨k,kw,df⟩ := (space d).mp dH
    have e := zip.length_l Z ft fv (fn0_of_function_l kp bf)
    subst m
    have dn := (ds_restrict_iff_l I df bf.1).mpr db
    have kn : M.MemberSubset k n := fun i ik => by
      obtain_dep ⟨p,_,ip⟩ := df.2.2 i ik
      exact bf.input_mem_of_pairMember ((dn.2 i p).mp ip).2
    obtain_dep ⟨s,rs⟩ := ZF.exists_restriction Z I t k
    obtain_dep ⟨u,ru⟩ := ZF.exists_restriction Z I v k
    have tf := fn0_function_l kp ft
    have vf := fn0_function_l kp fv
    have sf := rs.isSetFunctionFromTo tf kn
    have uf := ru.isSetFunctionFromTo vf kn
    have st := (ds_restrict_iff_l I sf tf.1).mp rs
    have sk := tree.2 t tk s ((words s).mpr ⟨k,kw,sf⟩) st
    refine (val d).mpr ⟨dH,k,kw,s,sk,u,fn0_of_function_l kp sf,fn0_of_function_l kp uf,
      zip.restrict_l Z rs ru dn,hit.restrict_l Z hw kw (fn0_of_function_l kp sf) uf vf.1 st ru⟩
  · intro f ff path
    obtain_dep ⟨i,j,fi,fj,read⟩ := cl_pair_maps_l Z pair
    obtain_dep ⟨N,nf,recode⟩ := ZF.fseq_compose_l I Z fi ff
    obtain_dep ⟨a,af,rec⟩ := ZF.fseq_compose_l I Z fj ff
    have full := td_zip_of_recode_l Z pair fi fj read ff recode rec
    have localize n (nw : M.mem n ω) : ∃ t v, M.mem t K ∧
        M.IsSetFunctionFromTo I t n U_t ∧ M.MemberSubset t N ∧
        M.MemberSubset v a ∧ Rq_prefix_hit_d P U_t K₀ F t v := by
      obtain_dep ⟨b,br,cut⟩ := (tree_branch_l I Z hw space ff).mp path n nw
      obtain_dep ⟨_,m,mw,t,tk,v,ft,fv,zip,hit⟩ := (val b).mp br
      have bf := cut.isSetFunctionFromTo ff (hw.transitive kp n nw)
      have e := zip.length_l Z ft fv (fn0_of_function_l kp bf)
      subst m
      obtain_dep ⟨tn,va⟩ := (zip.subset_l Z ft fv (fn0_of_function_l kp bf) full).mp
        ((ds_restrict_iff_l I bf ff.1).mp cut)
      exact_pack ⟨t,v,tk,fn0_function_l kp ft,tn,va,hit⟩
    have np : Branch_d L K N := (tree_branch_l I Z hw words nf).mpr (fun n nw => by
      obtain_dep ⟨t,v,tk,tf,tn,_,_⟩ := localize n nw
      exact ⟨t,tk,(ds_restrict_iff_l I tf nf.1).mpr tn⟩)
    have nb := (bad.branches N).mpr ⟨fn0_of_function_l kp nf,np⟩
    obtain_dep ⟨A,_,na⟩ := bad.function.2.2 N nb
    apply (bad.witness N A na).2.2
    refine ⟨a,fn0_of_function_l kp af,fun n D nd => ?_⟩
    obtain_dep ⟨U,nU,_⟩ := (bad.witness N A na).2.1 n D nd
    obtain_dep ⟨m,suc,mw⟩ := hw.1.2 n (nf.input_mem_of_pairMember nU)
    obtain_dep ⟨t,v,tk,tf,tn,va,hit⟩ := localize m mw
    have e := ((ds_restrict_iff_l I tf nf.1).mpr tn).2 n U |>.mpr ⟨suc.predecessor_mem,nU⟩
    have ne : ∃ p, M.mem p t := e.elim fun p h => ⟨p,h.2⟩
    have t₀ := (c.domain t).mpr ⟨tk,ne⟩
    obtain_dep ⟨S,_,ts⟩ := c.function.2.2 t t₀
    have ft := fn0_of_function_l kp tf
    obtain_dep ⟨p,ps,fp,pv⟩ := hit t t₀ (fun _ h => h) m n S ft suc ts
    exact ⟨p,(c.row_at_l Z hw mw ft suc e ts).2 p ps |>.2 N nb tn A D na nd,fp,
      fun w h => va w (pv w h)⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasurePairTree
