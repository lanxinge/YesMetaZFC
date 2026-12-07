import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests
import YesMetaZFC.SetTheory.Card.CountablePair

section _merged_0_MeasureProjectionPool
/-! # 实数量词投影时按有限见证词推前的可数测度池 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Rq_proj_row_d / rq_proj_row_m (ω A P Q U k V) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, ∃ t μ X Y f, kpair0_sat_l(k,t,μ) ∧ μ ∈ U ∧ Fn0_d(n,A,t) ∧
    Rq_words_d(n,P,X) ∧ Rq_words_d(n,Q,Y) ∧ FilterZF.maximal_sat_d(X,μ) ∧
    Td_tag_map_d(t,n,Q,X,Y,f) ∧ Ed_push_d(X,Y,μ,f,V)⟫

structure Rq_proj_pool_d (ω A P Q U D G V : M.Domain) : Prop where
  domain : ∀ k, M.mem k D ↔ ∃ E, Rq_proj_row_d ω A P Q U k E
  function : Fn0_d D V G
  range : ∀ E, M.mem E V ↔ ∃ k, Rd_entry_d k E G
  row : ∀ k E, Rd_entry_d k E G → Rq_proj_row_d ω A P Q U k E

/-- 将所有有限见证词和同维原超滤配对，在地面一次构造其实际推前图。 -/
theorem rq_proj_pool_l (CM : M.Models ZFC)
    {ω A P Q U : M.Domain} (hw : M.IsOmega ω) (smallA : M.CardinalLessOrEqual I A ω)
    (smallU : M.CardinalLessOrEqual I U ω) :
    ∃ D G V, Rq_proj_pool_d ω A P Q U D G V ∧ M.CardinalLessOrEqual I V ω := by
  obtain_dep ⟨L,space⟩ := ZF.fseq_space_exists_l I Z hw A
  obtain_dep ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I L U
  have smallB := ZF.countable_product_l I Z hw (ZF.countable_fseq_l I Z hw smallA space) smallU prod
  let ρ : Env M 5 := ⟨fun i => [U,Q,P,A,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 5 := {
    code := closedₛ rq_proj_row_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ψ : UnarySchema 5 := {code := .existsE φ.code}
  have sat k E : φ.denote ρ k E ↔ Rq_proj_row_d ω A P Q U k E := readₛ rq_proj_row_sat_l Z.1 ..
  have ask k : ψ.denote ρ k ↔ ∃ E, Rq_proj_row_d ω A P Q U k E :=
    exists_congr (sat k)
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z ψ ρ B
  have domain k : M.mem k D ↔ ∃ E, Rq_proj_row_d ω A P Q U k E := by
    refine (sep k).trans ((and_congr_right fun _ => ask k).trans ⟨And.right,?_⟩)
    intro h
    obtain_dep ⟨E,n,nw,t,μ,X,Y,f,kt,tU,ft,rest⟩ := h
    exact_pack ⟨(prod k).mpr ⟨t,(space t).mpr ⟨n,nw,fn0_function_l K ft⟩,μ,tU,kt⟩,
      E,n,nw,t,μ,X,Y,f,kt,tU,ft,rest⟩
  obtain_dep ⟨J,G,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ D (fun k dk => by
    obtain_dep ⟨E,h⟩ := (domain k).mp dk
    exact ⟨E,(sat k E).mpr h⟩)
  obtain_dep ⟨V,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have F : M.IsSetFunctionFromTo I G D V :=
    ⟨fn.1,fn.2.1,fun k hk => (fn.2.2 k hk).imp fun E h => ⟨(range E).mpr ⟨k,h.2⟩,h.2⟩⟩
  have sur : M.IsSetSurjectiveOnto I G D V := fun E h => ((range E).mp h).imp fun k hk =>
    ⟨F.input_mem_of_pairMember hk,hk⟩
  obtain_dep ⟨a,ai⟩ := ZFC.surjection_bound_l I CM F sur
  obtain_dep ⟨b,bi⟩ := ZF.exists_inclusionInjection Z I (source := D) (target := B) (fun k dk => ((sep k).mp dk).1)
  obtain_dep ⟨c,ci⟩ := smallB
  obtain_dep ⟨d,di⟩ := ZF.exists_compositionInjection Z I bi ci
  have count := ZF.exists_compositionInjection Z I ai di
  exact ⟨D,G,V,⟨domain,fn0_of_function_l K F,range,fun k E h => (sat k E).mp (read k E h)⟩,count⟩

/-- 在指定有限见证词上读取原超滤的唯一维数，并得到同一来源的实际推前。 -/
theorem Rq_proj_pool_d.tag_l {ω A P Q U D G V n t μ X k : M.Domain}
    (p : Rq_proj_pool_d ω A P Q U D G V) (prod : M.IsCartesianProduct I Q A P)
    (nw : M.mem n ω) (tag : Fn0_d n A t) (μU : M.mem μ U)
    (words : M.IsFunctionSpace I X n P) (ultra : FilterZF.Maximal_d (ℳ := M) X μ)
    (key : KPair_d M k t μ) :
    ∃ E Y f, Rd_entry_d k E G ∧ M.IsFunctionSpace I Y n Q ∧
      Td_tag_map_d t n Q X Y f ∧ Ed_push_d X Y μ f E := by
  obtain_dep ⟨Y,yY⟩ := ZF.exists_functionSpace Z I n Q
  obtain_dep ⟨f,hf⟩ := td_tag_map_l Z prod tag words yY
  obtain_dep ⟨E,he,_⟩ := ed_push_measure_l Z ultra hf.2
  have kD := (p.domain k).mpr ⟨E,n,nw,t,μ,X,Y,f,key,μU,tag,(rq_words_l Z).mpr words,
    (rq_words_l Z).mpr yY,ultra,hf,he⟩
  obtain_dep ⟨F,_,kF⟩ := p.function.2.1 k kD
  obtain_dep ⟨m,_,s,ν,X₀,Y₀,f₀,ks,_,ts,w₀,y₀,_,hf₀,he₀⟩ := p.row k F kF
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key ks
  have eq := (fn0_function_l K tag).2.1.eq Z.1 (fn0_function_l K ts).2.1
  subst m
  have eX : X₀ = X := Z.1.eq_of_same_members X₀ X fun p => (w₀ p).trans
    ((rq_words_l Z).mpr words p).symm
  subst X₀
  exact_pack ⟨F,Y₀,f₀,kF,(rq_words_l Z).mp y₀,hf₀,he₀⟩

include Z in
/-- 推前池中没有额外的维数或额外的完备度要求。 -/
theorem Rq_proj_pool_d.complete_l {ω A P Q U D G V κ : M.Domain}
    (p : Rq_proj_pool_d ω A P Q U D G V) (pool : Rq_complete_pool_d ω P κ U) :
    Rq_complete_pool_d ω Q κ V := by
  intro E eV
  obtain_dep ⟨k,kE⟩ := (p.range E).mp eV
  obtain_dep ⟨n,nw,t,μ,X,Y,f,_,μU,_,wX,wY,ultra,hf,he⟩ := p.row k E kE
  obtain_dep ⟨m,X₀,_,w₀,u₀,c₀⟩ := pool μ μU
  obtain_dep ⟨p,hp⟩ := ultra.2.1 X ultra.1.2.1
  have h₀ := u₀.1.1 X ultra.1.2.1 p hp
  have eq := (fn0_function_l K ((wX p).mp hp)).2.1.eq Z.1 (fn0_function_l K ((w₀ p).mp h₀)).2.1
  subst m
  have eX := Z.1.eq_of_same_members X₀ X fun p => (w₀ p).trans (wX p).symm
  subst X₀
  obtain_dep ⟨E₀,he₀,maximal⟩ := ed_push_measure_l Z ultra hf.2
  have eE := Z.1.eq_of_same_members E₀ E fun v => (he₀ v).trans (he v).symm
  exact_pack ⟨n,Y,nw,wY,eE ▸ maximal,ed_push_complete_l Z ultra.1 hf.2 he c₀⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureProjectionPool

section _merged_1_MeasureProjectionTower
/-! # 给定见证实数时，推前保留整个塔的相容性和可数完备性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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
  obtain_dep ⟨L,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := V)
    (fun n nw => by
      obtain_dep ⟨s,fs,st,_⟩ := ds_prefix_l I Z hw tf nw
      obtain_dep ⟨μ,μU,nμ⟩ := old.2.1 n nw
      obtain_dep ⟨X,wX,uX⟩ := arity n μ nμ
      obtain_dep ⟨k,key⟩ := (I).total s μ
      obtain_dep ⟨E,_,_,kE,_,_,_⟩ := pool.tag_l Z prod nw (fn0_of_function_l K fs) μU ((rq_words_l Z).mp wX) uX key
      exact ⟨E,(sat n E).mpr ⟨s,μ,k,fn0_of_function_l K fs,(ds_restrict_iff_l I fs tf.1).mp st,nμ,key,kE⟩⟩)
    (fun n _ E F e f => by
      obtain_dep ⟨s,μ,k,fs,st,nμ,key,kE⟩ := (sat n E).mp e
      obtain_dep ⟨s',μ',k',fs',st',nμ',key',kF⟩ := (sat n F).mp f
      obtain rfl := ((ds_restrict_iff_l I (fn0_function_l K fs') tf.1).mpr st').eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l K fs) tf.1).mpr st)
      obtain rfl := (fn0_function_l K old).1.2 n μ μ' nμ nμ'
      exact (fn0_function_l K pool.function).1.2 k E F kE (kpair_unique_l M Z.1 key' key ▸ kF))
    (fun n E _ h => by
      obtain_dep ⟨_,_,k,_,_,_,_,kE⟩ := (sat n E).mp h
      exact (pool.range E).mpr ⟨k,kE⟩)
  have read n E (nE : Rd_entry_d n E L) := (sat n E).mp ((graph n E).mp nE).2
  have data n E (nE : Rd_entry_d n E L) :
      ∃ s μ X Y f, Fn0_d n A s ∧ M.MemberSubset s t ∧ Rd_entry_d n μ N ∧ Rq_words_d n P X ∧
        Rq_words_d n Q Y ∧ Td_tag_map_d s n Q X Y f ∧ Ed_push_d X Y μ f E := by
    obtain_dep ⟨s,μ,k,fs,st,nμ,key,kE⟩ := read n E nE
    obtain_dep ⟨m,_,s',μ',X,Y,f,key',_,fs',wX,wY,_,hf,he⟩ := pool.row k E kE
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    have eq := (fn0_function_l K fs').2.1.eq Z.1 (fn0_function_l K fs).2.1
    subst m
    exact_pack ⟨s,μ,X,Y,f,fs,st,nμ,wX,wY,hf,he⟩
  refine ⟨L,fn0_of_function_l K fn,data,?_,?_⟩
  · intro n m E F nE mF nm
    obtain_dep ⟨s,μ,X,Y,f,fs,st,nμ,wX,wY,tag,hE⟩ := data n E nE
    obtain_dep ⟨s',ν,X',Y',f',fs',st',mν,wX',wY',tag',hF⟩ := data m F mF
    obtain_dep ⟨B,B',wB,wB',proj⟩ := coh n m μ ν nμ mν nm
    obtain rfl := Z.1.eq_of_same_members B X fun p => (wB p).trans (wX p).symm
    obtain rfl := Z.1.eq_of_same_members B' X' fun p => (wB' p).trans (wX' p).symm
    have ssub : M.MemberSubset s s' := by
      intro p hp
      obtain_dep ⟨i,hi,u,_,iu⟩ := fs.1 p hp
      obtain_dep ⟨q,qp,hq⟩ := ((ds_restrict_iff_l I (fn0_function_l K fs') tf.1).mpr st').2 i u |>.mpr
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
      obtain_dep ⟨D,_,nD⟩ := fe.2.1 n nw
      obtain_dep ⟨V,nV,dV⟩ := test n D nD
      obtain_dep ⟨s,μ,k,fs,st,nμ,key,kV⟩ := read n V nV
      obtain_dep ⟨m,_,s',μ',X,Y,f,key',_,fs',wX,wY,_,tag,push⟩ := pool.row k V kV
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
      have eq := (fn0_function_l K fs').2.1.eq Z.1 (fn0_function_l K fs).2.1
      subst m
      obtain_dep ⟨B,pull⟩ := ed_pull_l Z X f D
      have bμ := (push.member_l Z.1 ((push D).mp dV).1 pull).mp dV
      exact ⟨B,(sat n B).mpr ⟨D,V,s,μ,k,X,Y,f,nD,nV,fs,st,nμ,key,kV,wX,wY,tag,push,pull,bμ⟩⟩
    obtain_dep ⟨C',E',fe',graph'⟩ := ZFC.collect_choice_l I CM ψ η ω choose
    have hit n B (nB : Rd_entry_d n B E') := (sat n B).mp (graph' n B nB)
    obtain_dep ⟨a,fa,thread⟩ := complete C' E' (fn0_of_function_l K fe') (fun n B nB => by
      obtain_dep ⟨_,_,_,μ,_,_,_,_,_,_,_,_,nμ,_,_,_,_,_,_,_,bμ⟩ := hit n B nB
      exact ⟨μ,nμ,bμ⟩)
    obtain_dep ⟨b,fb,zip⟩ := td_zip_exists_l Z prod ft fa
    refine ⟨b,fb,fun n D nD => ?_⟩
    obtain_dep ⟨B,_,nB⟩ := fe'.2.2 n (fe.bound_l nD).1
    obtain_dep ⟨D',V,s,μ,k,X,Y,f,nD',nV,fs,st,nμ,key,kV,wX,wY,tag,push,pull,bμ⟩ := hit n B nB
    have eq := (fn0_function_l K fe).1.2 n D' D nD' nD
    subst D'
    obtain_dep ⟨r,rB,fr,ra⟩ := thread n B nB
    obtain_dep ⟨_,p,pD,rp⟩ := (pull r).mp rB
    obtain_dep ⟨_,fp,zp⟩ := (tag.1 r p).mp rp
    exact ⟨p,pD,fp,(Td_zip_d.subset_l Z fs fr fp zp zip).mpr ⟨st,ra⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureProjectionTower
