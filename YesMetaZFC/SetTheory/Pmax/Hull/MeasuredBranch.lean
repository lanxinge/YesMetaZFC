import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallIntersection

/-! # 一条实际测度塔同时命中原树截面与全部旧壳测度迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (hE : Extensional M)

private set_predicate Mh_thread_test_d / mh_thread_test_m (ω P Q T x N X n B) in M using hE :=
  ⟪∃ U E, rd_entry0_sat_l(n,U,N) ∧ Td_section_test_d(ω,P,Q,T,x,N,n,E) ∧
    B ∈ U ∧ B ⊆ E ∧ ∀ A ∈ X, A ∈ U → B ⊆ A⟫

end

/-- 将真正的树截面与旧壳中所有测度一集共同交，再向同一完备塔索取线程。 -/
theorem mh_measured_branch_l {ω P Q T F x U_t X σ μ j : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F)
    (fx : Fn0_d ω ω x) (measured : Td_measured_projection_d ω P Q T U_t x)
    (pool : Rq_complete_pool_d ω P σ U_t) (μσ : M.mem μ σ) (small : M.IsSetInjectionFromTo I j X μ) :
    ∃ b q, Fn0_d ω P b ∧ Fn0_d ω Q q ∧ Td_zip_d x b q ∧ Branch_d F T q ∧
      ∀ n, M.mem n ω → ∃ U D r, M.mem U U_t ∧ Rq_words_d n P D ∧
        FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d σ D U ∧ M.mem r D ∧ M.MemberSubset r b ∧
        ∀ A, M.mem A X → M.mem A U → M.mem r A := by
  let kp := ZF.modelsKP Z
  obtain ⟨N,fN,sections,_,thread⟩ := measured
  have typed {n E} (sec : Td_section_test_d ω P Q T x N n E) :
      ∃ U D s, Rd_entry_d n U N ∧ M.mem U U_t ∧ M.mem E U ∧ Rq_words_d n P D ∧
        FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d σ D U ∧
        Fn0_d n ω s ∧ M.MemberSubset s x ∧ Td_tag_section_d n Q D T s E := by
    obtain ⟨U,D,s,nU,eU,ds,fs,sx,law⟩ := sec
    have u := (fN.bound_l nU).2
    obtain ⟨m,D',_,ds',ultra,complete⟩ := pool U u
    obtain ⟨a,aE⟩ := ultra.2.1 E eU
    have inD := ((law a).mp aE).1
    have inD' := ultra.1.1 E eU a aE
    have eq := (fn0_function_l kp ((ds' a).mp inD')).2.1.eq Z.1 (fn0_function_l kp ((ds a).mp inD)).2.1
    subst m
    have eq := Z.1.eq_of_same_members D' D fun v => (ds' v).trans (ds v).symm
    subst D'
    exact ⟨U,D,s,nU,u,eU,ds,ultra,complete,fs,sx,law⟩
  let ρ : Env M 7 := ⟨fun i => [X,N,x,T,Q,P,ω].get i,fun _ => x⟩
  let φ : BinarySchema 7 := {code := closedₛ (mh_thread_test_m (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n B : φ.denote ρ n B ↔ Mh_thread_test_d ω P Q T x N X n B := readₛ mh_thread_test_sat_l Z.1 ..
  obtain ⟨C,E,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (by
    intro n nw
    obtain ⟨B,sec⟩ := sections n nw
    obtain ⟨U,D,_,nU,_,bU,_,ultra,complete,_,_,_⟩ := typed sec
    obtain ⟨J,cap⟩ := KP.intersection_exists_d kp X U
    obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun A h => ((cap A).mp h).1)
    obtain ⟨k,ki⟩ := ZF.exists_compositionInjection Z I ii small
    -- 交集用真实的 J 到 U 的包含图；空迹的交就是原载体。
    let ψ : BinarySchema 0 := BinarySchema.identityValue
    let η : Env M 0 := ⟨Fin.elim0,fun _ => X⟩
    have same V W : ψ.denote η V W ↔ V = W := Formula.denote_identityValue_iff Z.1 ..
    obtain ⟨p,pp,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := J) (target := U)
      (fun V _ => ⟨V,(same V V).mpr rfl⟩)
      (fun V _ A B va vb => ((same V A).mp va).symm.trans ((same V B).mp vb))
      (fun V A vJ va => (same V A).mp va ▸ ((cap V).mp vJ).2)
    obtain ⟨A,aU,a⟩ := nm_indexed_intersection_l Z ultra.1.2.1 complete μσ ki (fn0_of_function_l kp pp)
    obtain ⟨L,lU,lb,la⟩ := ultra.1.2.2.2 B A bU aU
    refine ⟨L,(sat n L).mpr ⟨U,B,nU,sec,lU,lb,fun V vX vU r rL => ?_⟩⟩
    have vJ := (cap V).mpr ⟨vX,vU⟩
    exact ((a r).mp (la r rL)).2 V V ((graph V V).mpr ⟨vJ,(same V V).mpr rfl⟩))
  have test n B (nB : Rd_entry_d n B E) := (sat n B).mp (read n B nB)
  obtain ⟨b,fb,hit⟩ := thread C E (fn0_of_function_l kp fn) (fun n B nB => by
    obtain ⟨U,_,nU,_,bU,_,_⟩ := test n B nB
    exact ⟨U,nU,bU⟩)
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fx fb
  have qf := fn0_function_l kp fq
  have row n (nw : M.mem n ω) : ∃ U D r s t, M.mem U U_t ∧ Rq_words_d n P D ∧
      FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d σ D U ∧ M.mem r D ∧ Fn0_d n P r ∧
      M.MemberSubset r b ∧ Fn0_d n ω s ∧ M.MemberSubset s x ∧ M.mem t T ∧ Fn0_d n Q t ∧ Td_zip_d s r t ∧
      ∀ A, M.mem A X → M.mem A U → M.mem r A := by
    obtain ⟨B,_,nB⟩ := fn.2.2 n nw
    obtain ⟨U,E₀,nU,sec,_,sub,all⟩ := test n B nB
    obtain ⟨U',D,s,nU',u_t,_,ds,ultra,complete,fs,sx,law⟩ := typed sec
    have eq := (fn0_function_l kp fN).1.2 n U' U nU' nU
    subst U'
    obtain ⟨r,rB,fr,rb⟩ := hit n B nB
    obtain ⟨rD,t,tT,ft,z⟩ := (law r).mp (sub r rB)
    exact ⟨U,D,r,s,t,u_t,ds,ultra,complete,rD,fr,rb,fs,sx,tT,ft,z,fun A h k => all A h k r rB⟩
  refine ⟨b,q,fb,fq,zip,(tree_branch_l I Z hw words qf).mpr ?_,?_⟩
  · intro n nw
    obtain ⟨_,_,r,s,t,_,_,_,_,_,fr,rb,fs,sx,tT,ft,z,_⟩ := row n nw
    exact ⟨t,tT,(ds_restrict_iff_l I (fn0_function_l kp ft) qf.1).mpr
      ((Td_zip_d.subset_l Z fs fr ft z zip).mpr ⟨sx,rb⟩)⟩
  · intro n nw
    obtain ⟨U,D,r,_,_,u_t,ds,ultra,complete,rD,_,rb,_,_,_,_,_,all⟩ := row n nw
    exact ⟨U,D,r,u_t,ds,ultra,complete,rD,rb,all⟩

end YesMetaZFC.SetTheory.Pmax
