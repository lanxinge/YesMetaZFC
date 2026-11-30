import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonPrefix

/-! # 全部坏候选的同一棵配对树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem Td_zip_d.length_l {n m X Y W t v b : M.Domain} (zip : Td_zip_d t v b)
    (ft : Fn0_d n X t) (fv : Fn0_d n Y v) (fb : Fn0_d m W b) : m = n := by
  apply Z.1.eq_of_same_members
  intro i
  refine ⟨fun im => ?_,fun inn => ?_⟩
  · obtain ⟨p,_,ip⟩ := fb.2.1 i im
    obtain ⟨a,_,ia,_,_⟩ := (zip i p).mp ip
    exact (ft.bound_l ia).1
  · obtain ⟨a,_,ia⟩ := ft.2.1 i inn
    obtain ⟨u,_,iu⟩ := fv.2.1 i inn
    obtain ⟨p,pr⟩ := (I).total a u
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
  obtain ⟨R,sep⟩ := ZF.separation_exists_d Z φ ξ H
  have val b : M.mem b R ↔ M.mem b H ∧ Rq_pair_node_d ω P U_t K K₀ F b :=
    (sep b).trans (and_congr_right fun _ => readₛ rq_pair_node_sat_l Z.1 (ξ.push b) ..)
  refine ⟨R,⟨fun b hb => ((val b).mp hb).1,?_⟩,val,?_⟩
  · intro b bR d dH db
    obtain ⟨bh,n,nw,t,tk,v,ft,fv,zip,hit⟩ := (val b).mp bR
    obtain ⟨m,mw,bf⟩ := (space b).mp bh
    obtain ⟨k,kw,df⟩ := (space d).mp dH
    have e := zip.length_l Z ft fv (fn0_of_function_l kp bf)
    subst m
    have dn := (ds_restrict_iff_l I df bf.1).mpr db
    have kn : M.MemberSubset k n := fun i ik => by
      obtain ⟨p,_,ip⟩ := df.2.2 i ik
      exact bf.input_mem_of_pairMember ((dn.2 i p).mp ip).2
    obtain ⟨s,rs⟩ := ZF.exists_restriction Z I t k
    obtain ⟨u,ru⟩ := ZF.exists_restriction Z I v k
    have tf := fn0_function_l kp ft
    have vf := fn0_function_l kp fv
    have sf := rs.isSetFunctionFromTo tf kn
    have uf := ru.isSetFunctionFromTo vf kn
    have st := (ds_restrict_iff_l I sf tf.1).mp rs
    have sk := tree.2 t tk s ((words s).mpr ⟨k,kw,sf⟩) st
    refine (val d).mpr ⟨dH,k,kw,s,sk,u,fn0_of_function_l kp sf,fn0_of_function_l kp uf,
      zip.restrict_l Z rs ru dn,hit.restrict_l Z hw kw (fn0_of_function_l kp sf) uf vf.1 st ru⟩
  · intro f ff path
    obtain ⟨i,j,fi,fj,read⟩ := cl_pair_maps_l Z pair
    obtain ⟨N,nf,recode⟩ := ZF.fseq_compose_l I Z fi ff
    obtain ⟨a,af,rec⟩ := ZF.fseq_compose_l I Z fj ff
    have full := td_zip_of_recode_l Z pair fi fj read ff recode rec
    have localize n (nw : M.mem n ω) : ∃ t v, M.mem t K ∧
        M.IsSetFunctionFromTo I t n U_t ∧ M.MemberSubset t N ∧
        M.MemberSubset v a ∧ Rq_prefix_hit_d P U_t K₀ F t v := by
      obtain ⟨b,br,cut⟩ := (tree_branch_l I Z hw space ff).mp path n nw
      obtain ⟨_,m,mw,t,tk,v,ft,fv,zip,hit⟩ := (val b).mp br
      have bf := cut.isSetFunctionFromTo ff (hw.transitive kp n nw)
      have e := zip.length_l Z ft fv (fn0_of_function_l kp bf)
      subst m
      obtain ⟨tn,va⟩ := (zip.subset_l Z ft fv (fn0_of_function_l kp bf) full).mp
        ((ds_restrict_iff_l I bf ff.1).mp cut)
      exact ⟨t,v,tk,fn0_function_l kp ft,tn,va,hit⟩
    have np : Branch_d L K N := (tree_branch_l I Z hw words nf).mpr (fun n nw => by
      obtain ⟨t,v,tk,tf,tn,_,_⟩ := localize n nw
      exact ⟨t,tk,(ds_restrict_iff_l I tf nf.1).mpr tn⟩)
    have nb := (bad.branches N).mpr ⟨fn0_of_function_l kp nf,np⟩
    obtain ⟨A,_,na⟩ := bad.function.2.2 N nb
    apply (bad.witness N A na).2.2
    refine ⟨a,fn0_of_function_l kp af,fun n D nd => ?_⟩
    obtain ⟨U,nU,_⟩ := (bad.witness N A na).2.1 n D nd
    obtain ⟨m,suc,mw⟩ := hw.1.2 n (nf.input_mem_of_pairMember nU)
    obtain ⟨t,v,tk,tf,tn,va,hit⟩ := localize m mw
    have e := ((ds_restrict_iff_l I tf nf.1).mpr tn).2 n U |>.mpr ⟨suc.predecessor_mem,nU⟩
    have ne : ∃ p, M.mem p t := e.elim fun p h => ⟨p,h.2⟩
    have t₀ := (c.domain t).mpr ⟨tk,ne⟩
    obtain ⟨S,_,ts⟩ := c.function.2.2 t t₀
    have ft := fn0_of_function_l kp tf
    obtain ⟨p,ps,fp,pv⟩ := hit t t₀ (fun _ h => h) m n S ft suc ts
    exact ⟨p,(c.row_at_l Z hw mw ft suc e ts).2 p ps |>.2 N nb tn A D na nd,fp,
      fun w h => va w (pv w h)⟩

end YesMetaZFC.SetTheory.LargeCardinal
