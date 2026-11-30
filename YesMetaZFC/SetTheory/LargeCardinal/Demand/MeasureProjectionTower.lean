import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionPool

/-! # 给定见证实数时，推前保留整个塔的相容性和可数完备性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 实际函数图索引原塔和见证实数在同一维数上的前缀。 -/
set_predicate Rq_proj_at_d / rq_proj_at_m (A t N G n V) in M :=
  ⟪∃ s μ k, Fn0_d(n,A,s) ∧ s ⊆ t ∧ rd_entry0_sat_l(n,μ,N) ∧
    kpair0_sat_l(k,s,μ) ∧ rd_entry0_sat_l(k,V,G)⟫

private set_predicate Rq_proj_test_d / rq_proj_test_m (A t N G L E P Q n B) in M :=
  ⟪∃ D V s μ k X Y f, rd_entry0_sat_l(n,D,E) ∧ rd_entry0_sat_l(n,V,L) ∧
    Fn0_d(n,A,s) ∧ s ⊆ t ∧ rd_entry0_sat_l(n,μ,N) ∧ kpair0_sat_l(k,s,μ) ∧ rd_entry0_sat_l(k,V,G) ∧
    Rq_words_d(n,P,X) ∧ Rq_words_d(n,Q,Y) ∧ Td_tag_map_d(s,n,Q,X,Y,f) ∧ Ed_push_d(X,Y,μ,f,V) ∧
    FilterZF.pull_sat_l(X,f,D,B) ∧ B ∈ μ⟫

/-- 用同一个池按见证实数的逐层前缀推前。
    原塔的前缀律直接给新塔的前缀律，任意新测试列沿同一标签映射拉回。 -/
theorem Rq_proj_pool_d.tower_l (CM : M.Models ZFC) {ω A P Q U D G V N t : M.Domain}
    (pool : Rq_proj_pool_d ω A P Q U D G V) (prod : M.IsCartesianProduct I Q A P)
    (hw : M.IsOmega ω) (ft : Fn0_d ω A t) (old : Fn0_d ω U N)
    (arity : ∀ n μ, Rd_entry_d n μ N → ∃ X, Rq_words_d n P X ∧ FilterZF.Maximal_d (ℳ := M) X μ)
    (coh : Td_coherent_tower_d P N)
    (complete : ∀ C E, Fn0_d ω C E →
      (∀ n B, Rd_entry_d n B E → ∃ μ, Rd_entry_d n μ N ∧ M.mem B μ) →
      ∃ a, Fn0_d ω P a ∧ ∀ n B, Rd_entry_d n B E →
        ∃ r, M.mem r B ∧ Fn0_d n P r ∧ M.MemberSubset r a) :
    ∃ L, Fn0_d ω V L ∧
      (∀ n E, Rd_entry_d n E L → ∃ s μ X Y f, Fn0_d n A s ∧ M.MemberSubset s t ∧
        Rd_entry_d n μ N ∧ Rq_words_d n P X ∧ Rq_words_d n Q Y ∧
        Td_tag_map_d s n Q X Y f ∧ Ed_push_d X Y μ f E) ∧
      Td_coherent_tower_d Q L ∧
      ∀ C E, Fn0_d ω C E →
        (∀ n B, Rd_entry_d n B E → ∃ μ, Rd_entry_d n μ L ∧ M.mem B μ) →
        ∃ a, Fn0_d ω Q a ∧ ∀ n B, Rd_entry_d n B E →
          ∃ r, M.mem r B ∧ Fn0_d n Q r ∧ M.MemberSubset r a := by
  let tf := fn0_function_l K ft
  let ρ : Env M 4 := ⟨fun i => [G,N,t,A].get i,fun _ => t⟩
  let φ : BinarySchema 4 := {code := closedₛ rq_proj_at_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n E : φ.denote ρ n E ↔ Rq_proj_at_d A t N G n E := readₛ rq_proj_at_sat_l Z.1 ..
  obtain ⟨L,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := V)
    (fun n nw => by
      obtain ⟨s,fs,st,_⟩ := ds_prefix_l I Z hw tf nw
      obtain ⟨μ,μU,nμ⟩ := old.2.1 n nw
      obtain ⟨X,wX,uX⟩ := arity n μ nμ
      obtain ⟨k,key⟩ := (I).total s μ
      obtain ⟨E,_,_,kE,_,_,_⟩ := pool.tag_l Z prod nw (fn0_of_function_l K fs) μU ((rq_words_l Z).mp wX) uX key
      exact ⟨E,(sat n E).mpr ⟨s,μ,k,fn0_of_function_l K fs,(ds_restrict_iff_l I fs tf.1).mp st,nμ,key,kE⟩⟩)
    (fun n _ E F e f => by
      obtain ⟨s,μ,k,fs,st,nμ,key,kE⟩ := (sat n E).mp e
      obtain ⟨s',μ',k',fs',st',nμ',key',kF⟩ := (sat n F).mp f
      obtain rfl := ((ds_restrict_iff_l I (fn0_function_l K fs') tf.1).mpr st').eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l K fs) tf.1).mpr st)
      obtain rfl := (fn0_function_l K old).1.2 n μ μ' nμ nμ'
      exact (fn0_function_l K pool.function).1.2 k E F kE (kpair_unique_l M Z.1 key' key ▸ kF))
    (fun n E _ h => by
      obtain ⟨_,_,k,_,_,_,_,kE⟩ := (sat n E).mp h
      exact (pool.range E).mpr ⟨k,kE⟩)
  have read n E (nE : Rd_entry_d n E L) := (sat n E).mp ((graph n E).mp nE).2
  have data n E (nE : Rd_entry_d n E L) :
      ∃ s μ X Y f, Fn0_d n A s ∧ M.MemberSubset s t ∧ Rd_entry_d n μ N ∧ Rq_words_d n P X ∧
        Rq_words_d n Q Y ∧ Td_tag_map_d s n Q X Y f ∧ Ed_push_d X Y μ f E := by
    obtain ⟨s,μ,k,fs,st,nμ,key,kE⟩ := read n E nE
    obtain ⟨m,_,s',μ',X,Y,f,key',_,fs',wX,wY,_,hf,he⟩ := pool.row k E kE
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    have eq := (fn0_function_l K fs').2.1.eq Z.1 (fn0_function_l K fs).2.1
    subst m
    exact ⟨s,μ,X,Y,f,fs,st,nμ,wX,wY,hf,he⟩
  refine ⟨L,fn0_of_function_l K fn,data,?_,?_⟩
  · intro n m E F nE mF nm
    obtain ⟨s,μ,X,Y,f,fs,st,nμ,wX,wY,tag,hE⟩ := data n E nE
    obtain ⟨s',ν,X',Y',f',fs',st',mν,wX',wY',tag',hF⟩ := data m F mF
    obtain ⟨B,B',wB,wB',proj⟩ := coh n m μ ν nμ mν nm
    obtain rfl := Z.1.eq_of_same_members B X fun p => (wB p).trans (wX p).symm
    obtain rfl := Z.1.eq_of_same_members B' X' fun p => (wB' p).trans (wX' p).symm
    have ssub : M.MemberSubset s s' := by
      intro p hp
      obtain ⟨i,hi,u,_,iu⟩ := fs.1 p hp
      obtain ⟨q,qp,hq⟩ := ((ds_restrict_iff_l I (fn0_function_l K fs') tf.1).mpr st').2 i u |>.mpr
        ⟨nm i hi,p,iu,st p hp⟩
      exact kpair_unique_l M Z.1 qp iu ▸ hq
    exact ⟨Y,Y',wY,wY',Td_tag_map_d.project_l Z fs fs' ssub ((rq_words_l Z).mp wX) ((rq_words_l Z).mp wX')
      ((rq_words_l Z).mp wY) ((rq_words_l Z).mp wY') tag tag' hE hF proj⟩
  · intro C E fe test
    let η : Env M 8 := ⟨fun i => [Q,P,E,L,G,N,t,A].get i,fun _ => t⟩
    let ψ : BinarySchema 8 := {code := closedₛ (rq_proj_test_m (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    have sat n B : ψ.denote η n B ↔ Rq_proj_test_d A t N G L E P Q n B := readₛ rq_proj_test_sat_l Z.1 ..
    have choose (n : M.Domain) (nw : M.mem n ω) : ∃ B, ψ.denote η n B := by
      obtain ⟨D,_,nD⟩ := fe.2.1 n nw
      obtain ⟨V,nV,dV⟩ := test n D nD
      obtain ⟨s,μ,k,fs,st,nμ,key,kV⟩ := read n V nV
      obtain ⟨m,_,s',μ',X,Y,f,key',_,fs',wX,wY,_,tag,push⟩ := pool.row k V kV
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
      have eq := (fn0_function_l K fs').2.1.eq Z.1 (fn0_function_l K fs).2.1
      subst m
      obtain ⟨B,pull⟩ := ed_pull_l Z X f D
      have bμ := (push.member_l Z.1 ((push D).mp dV).1 pull).mp dV
      exact ⟨B,(sat n B).mpr ⟨D,V,s,μ,k,X,Y,f,nD,nV,fs,st,nμ,key,kV,wX,wY,tag,push,pull,bμ⟩⟩
    obtain ⟨C',E',fe',graph'⟩ := ZFC.collect_choice_l I CM ψ η ω choose
    have hit n B (nB : Rd_entry_d n B E') := (sat n B).mp (graph' n B nB)
    obtain ⟨a,fa,thread⟩ := complete C' E' (fn0_of_function_l K fe') (fun n B nB => by
      obtain ⟨_,_,_,μ,_,_,_,_,_,_,_,_,nμ,_,_,_,_,_,_,_,bμ⟩ := hit n B nB
      exact ⟨μ,nμ,bμ⟩)
    obtain ⟨b,fb,zip⟩ := td_zip_exists_l Z prod ft fa
    refine ⟨b,fb,fun n D nD => ?_⟩
    obtain ⟨B,_,nB⟩ := fe'.2.2 n (fe.bound_l nD).1
    obtain ⟨D',V,s,μ,k,X,Y,f,nD',nV,fs,st,nμ,key,kV,wX,wY,tag,push,pull,bμ⟩ := hit n B nB
    have eq := (fn0_function_l K fe).1.2 n D' D nD' nD
    subst D'
    obtain ⟨r,rB,fr,ra⟩ := thread n B nB
    obtain ⟨_,p,pD,rp⟩ := (pull r).mp rB
    obtain ⟨_,fp,zp⟩ := (tag.1 r p).mp rp
    exact ⟨p,pD,fp,(Td_zip_d.subset_l Z fs fr fp zp zip).mpr ⟨st,ra⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
