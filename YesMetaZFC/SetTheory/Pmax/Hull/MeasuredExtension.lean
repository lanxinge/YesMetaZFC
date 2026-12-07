import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullFiniteBase
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Stationary.CountableEndExtensionOps
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallIntersection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainUnion
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementary
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullGrowth
import YesMetaZFC.SetTheory.Card.CountableUnion

section _merged_0_BranchNodes
/-! # 实际配对节点由原有限实词和标号词生成 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Mh_zip_node_d / mh_zip_node_m (ω P Q s r t) in M :=
  ⟪(∀ w ∈ t, ∃ i ∈ ω, ∃ p ∈ Q, ∃ a ∈ ω, ∃ b ∈ P,
    kpair0_sat_l(w,i,p) ∧ rd_entry0_sat_l(i,a,s) ∧ rd_entry0_sat_l(i,b,r) ∧ kpair0_sat_l(p,a,b)) ∧
    ∀ i ∈ ω, ∀ a ∈ ω, ∀ b ∈ P, rd_entry0_sat_l(i,a,s) ∧ rd_entry0_sat_l(i,b,r) →
      ∃ p ∈ Q, kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(i,p,t)⟫

private theorem mh_zip_node_delta_l {n} (ω P Q s r t : Term n) : (mh_zip_node_m ω P Q s r t).IsDelta0 := by
  refine .conj ?_ ?_
  · refine .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
    exact .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))
  · refine .forallMem _ (.forallMem _ (.forallMem _ (.imp ?_ (.existsMem _ ?_))))
    · exact .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)
    · exact .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 配对节点的传递闭包由函数图界住，真实节点沿原初等性进入壳。 -/
theorem mh_zip_node_mem_l {ω χ H c R Y d S P Q n s r t : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R Y S) (elem : Selem_d I ω c d)
    (wY : M.mem ω Y) (pY : M.mem P Y) (qY : M.mem Q Y) (sY : M.mem s Y) (rY : M.mem r Y)
    (pair : M.IsCartesianProduct I Q ω P) (nw : M.mem n ω)
    (fs : Fn0_d n ω s) (fr : Fn0_d n P r) (ft : Fn0_d n Q t) (zip : Td_zip_d s r t) : M.mem t Y := by
  let tr := ZF.h_transitive_l I Z hH
  let kp := ZF.modelsKP Z
  have nH := tr ω (sub.subset ω wY) n nw
  have wh := (hw.isOrdinal kp).transitive.memberSubset nw
  have tH := ZFC.h_function_l CM hw reg wχ hH nH
    ((fn0_function_l kp ft).mono_target_l I (tr Q (sub.subset Q qY)))
  have law : Mh_zip_node_d ω P Q s r t := by
    constructor
    · intro w wt
      obtain_dep ⟨i,ni,p,pQ,pr⟩ := ft.1 w wt
      obtain_dep ⟨a,b,sa,rb,pab⟩ := (zip i p).mp ⟨w,pr,wt⟩
      exact_pack ⟨i,wh i ni,p,pQ,a,(fs.bound_l sa).2,b,(fr.bound_l rb).2,pr,sa,rb,pab⟩
    · intro i _ a aw b bp h
      obtain_dep ⟨p,pab⟩ := (I).total a b
      exact ⟨p,(pair p).mpr ⟨a,aw,b,bp,pab⟩,pab,(zip i p).mpr ⟨a,b,h.1,h.2,pab⟩⟩
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,s,r].get i,fun _ => ω⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ mh_zip_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ mh_zip_node_delta_l .. }
  have read v : φ.toUnarySchema.denote ρ v ↔ Mh_zip_node_d ω P Q s r v := readₛ mh_zip_node_sat_l Z.1 ..
  obtain_dep ⟨v,vY,same⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ
    (Fin.cases wY (Fin.cases pY (Fin.cases qY (Fin.cases sY (Fin.cases rY (fun i => Fin.elim0 i))))))
    tH ((read t).mpr law)
  have h := (read v).mp same
  have eq : v = t := Z.1.eq_of_same_members v t fun w => by
    constructor
    · intro wv
      obtain_dep ⟨i,_,p,_,a,_,b,_,pr,sa,rb,pab⟩ := h.1 w wv
      obtain_dep ⟨z,zp,zt⟩ := (zip i p).mpr ⟨a,b,sa,rb,pab⟩
      exact kpair_unique_l M Z.1 zp pr ▸ zt
    · intro wt
      obtain_dep ⟨i,ni,p,_,pr⟩ := ft.1 w wt
      obtain_dep ⟨a,b,sa,rb,pab⟩ := (zip i p).mp ⟨w,pr,wt⟩
      obtain_dep ⟨p',_,pp,ip⟩ := h.2 i (wh i ni) a (fs.bound_l sa).2 b (fr.bound_l rb).2 ⟨sa,rb⟩
      obtain_dep ⟨z,zp,zv⟩ := ip
      have pe := kpair_unique_l M Z.1 pp pab
      exact kpair_unique_l M Z.1 (pe ▸ zp) pr ▸ zv
  exact eq ▸ vY

end YesMetaZFC.SetTheory.Pmax
end _merged_0_BranchNodes

section _merged_1_PrefixEvaluation
/-! # 沿实际有限前缀的评价壳包含 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive Stationary
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 较长前缀到较短前缀的限制函数属于旧壳，所以同枝的评价壳递增。 -/
theorem mh_eval_prefix_l {ω χ c d H R X S P n m D E a b A B : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (dX : M.mem D X) (eX : M.mem E X) (ds : M.IsFunctionSpace I D n P) (es : M.IsFunctionSpace I E m P)
    (nm : M.MemberSubset n m) (aD : M.mem a D) (bE : M.mem b E) (ab : M.MemberSubset a b)
    (ev₀ : Mh_eval_d D H X a A) (ev₁ : Mh_eval_d E H X b B) : M.MemberSubset A B := by
  let kp := ZF.modelsKP Z
  let tr := ZF.h_transitive_l I Z hH
  obtain_dep ⟨p,fp,graph⟩ := rq_prefix_map_l Z nm ds es
  have pH := ZFC.h_function_l CM hw reg wχ hH (sub.subset E eX)
    ((fn0_function_l kp fp).mono_target_l I (tr D (sub.subset D dX)))
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => D),fun _ => E⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (fn0_m (.bound 1) (.bound 2) .newest)
      (Formula.forallMem (.bound 1) (Formula.forallMem (.bound 3)
        (.imp (Formula.subset .newest (.bound 1)) (rd_entry0_m (.bound 1) .newest (.bound 2)))))
    delta0 := deltaₛ .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (.atom ..) (rd_entry0_delta_l ..)))) }
  have read u : φ.toUnarySchema.denote ρ u ↔ Fn0_d E D u ∧
      ∀ v, M.mem v E → ∀ w, M.mem w D → M.MemberSubset w v → Rd_entry_d v w u := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,
      Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨q,qX,rq⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ (Fin.cases eX (fun _ => dX)) pH
    ((read p).mpr ⟨fp,fun v hv w hw h => (graph v w).mpr ⟨hv,hw,h⟩⟩)
  obtain_dep ⟨fq,proj⟩ := (read q).mp rq
  intro y hy
  obtain_dep ⟨f,fX,ff,ay⟩ := (ev₀ y).mp hy
  obtain_dep ⟨g,gX,comp⟩ := ce_comp_mem_l CM hw reg wχ hH model sub elem eX dX qX fX fq ff
  exact (ev₁ y).mpr ⟨g,gX,comp.1,(comp.value_l fq ff (proj b bE a aD ab)).mpr ay⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PrefixEvaluation

section _merged_2_MeasuredBranch
/-! # 一条实际测度塔同时命中原树截面与全部旧壳测度迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨N,fN,sections,_,thread⟩ := measured
  have typed {n E} (sec : Td_section_test_d ω P Q T x N n E) :
      ∃ U D s, Rd_entry_d n U N ∧ M.mem U U_t ∧ M.mem E U ∧ Rq_words_d n P D ∧
        FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d σ D U ∧
        Fn0_d n ω s ∧ M.MemberSubset s x ∧ Td_tag_section_d n Q D T s E := by
    obtain_dep ⟨U,D,s,nU,eU,ds,fs,sx,law⟩ := sec
    have u := (fN.bound_l nU).2
    obtain_dep ⟨m,D',_,ds',ultra,complete⟩ := pool U u
    obtain_dep ⟨a,aE⟩ := ultra.2.1 E eU
    have inD := ((law a).mp aE).1
    have inD' := ultra.1.1 E eU a aE
    have eq := (fn0_function_l kp ((ds' a).mp inD')).2.1.eq Z.1 (fn0_function_l kp ((ds a).mp inD)).2.1
    subst m
    have eq := Z.1.eq_of_same_members D' D fun v => (ds' v).trans (ds v).symm
    subst D'
    exact_pack ⟨U,D,s,nU,u,eU,ds,ultra,complete,fs,sx,law⟩
  let ρ : Env M 7 := ⟨fun i => [X,N,x,T,Q,P,ω].get i,fun _ => x⟩
  let φ : BinarySchema 7 := {code := closedₛ (mh_thread_test_m (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n B : φ.denote ρ n B ↔ Mh_thread_test_d ω P Q T x N X n B := readₛ mh_thread_test_sat_l Z.1 ..
  obtain_dep ⟨C,E,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (by
    intro n nw
    obtain_dep ⟨B,sec⟩ := sections n nw
    obtain_dep ⟨U,D,_,nU,_,bU,_,ultra,complete,_,_,_⟩ := typed sec
    obtain_dep ⟨J,cap⟩ := KP.intersection_exists_d kp X U
    obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun A h => ((cap A).mp h).1)
    obtain_dep ⟨k,ki⟩ := ZF.exists_compositionInjection Z I ii small
    -- 交集用真实的 J 到 U 的包含图；空迹的交就是原载体。
    let ψ : BinarySchema 0 := BinarySchema.identityValue
    let η : Env M 0 := ⟨Fin.elim0,fun _ => X⟩
    have same V W : ψ.denote η V W ↔ V = W := Formula.denote_identityValue_iff Z.1 ..
    obtain_dep ⟨p,pp,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := J) (target := U)
      (fun V _ => ⟨V,(same V V).mpr rfl⟩)
      (fun V _ A B va vb => ((same V A).mp va).symm.trans ((same V B).mp vb))
      (fun V A vJ va => (same V A).mp va ▸ ((cap V).mp vJ).2)
    obtain_dep ⟨A,aU,a⟩ := nm_indexed_intersection_l Z ultra.1.2.1 complete μσ ki (fn0_of_function_l kp pp)
    obtain_dep ⟨L,lU,lb,la⟩ := ultra.1.2.2.2 B A bU aU
    refine ⟨L,(sat n L).mpr ⟨U,B,nU,sec,lU,lb,fun V vX vU r rL => ?_⟩⟩
    have vJ := (cap V).mpr ⟨vX,vU⟩
    exact ((a r).mp (la r rL)).2 V V ((graph V V).mpr ⟨vJ,(same V V).mpr rfl⟩))
  have test n B (nB : Rd_entry_d n B E) := (sat n B).mp (read n B nB)
  obtain_dep ⟨b,fb,hit⟩ := thread C E (fn0_of_function_l kp fn) (fun n B nB => by
    obtain_dep ⟨U,_,nU,_,bU,_,_⟩ := test n B nB
    exact ⟨U,nU,bU⟩)
  obtain_dep ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fx fb
  have qf := fn0_function_l kp fq
  have row n (nw : M.mem n ω) : ∃ U D r s t, M.mem U U_t ∧ Rq_words_d n P D ∧
      FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d σ D U ∧ M.mem r D ∧ Fn0_d n P r ∧
      M.MemberSubset r b ∧ Fn0_d n ω s ∧ M.MemberSubset s x ∧ M.mem t T ∧ Fn0_d n Q t ∧ Td_zip_d s r t ∧
      ∀ A, M.mem A X → M.mem A U → M.mem r A := by
    obtain_dep ⟨B,_,nB⟩ := fn.2.2 n nw
    obtain_dep ⟨U,E₀,nU,sec,_,sub,all⟩ := test n B nB
    obtain_dep ⟨U',D,s,nU',u_t,_,ds,ultra,complete,fs,sx,law⟩ := typed sec
    have eq := (fn0_function_l kp fN).1.2 n U' U nU' nU
    subst U'
    obtain_dep ⟨r,rB,fr,rb⟩ := hit n B nB
    obtain_dep ⟨rD,t,tT,ft,z⟩ := (law r).mp (sub r rB)
    exact_pack ⟨U,D,r,s,t,u_t,ds,ultra,complete,rD,fr,rb,fs,sx,tT,ft,z,fun A h k => all A h k r rB⟩
  refine_pack ⟨b,q,fb,fq,zip,(tree_branch_l I Z hw words qf).mpr ?_,?_⟩
  · intro n nw
    obtain_dep ⟨_,_,r,s,t,_,_,_,_,_,fr,rb,fs,sx,tT,ft,z,_⟩ := row n nw
    exact ⟨t,tT,(ds_restrict_iff_l I (fn0_function_l kp ft) qf.1).mpr
      ((Td_zip_d.subset_l Z fs fr ft z zip).mpr ⟨sx,rb⟩)⟩
  · intro n nw
    obtain_dep ⟨U,D,r,_,_,u_t,ds,ultra,complete,rD,_,rb,_,_,_,_,_,all⟩ := row n nw
    exact_pack ⟨U,D,r,u_t,ds,ultra,complete,rD,rb,all⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_MeasuredBranch

section _merged_3_MeasureTrace
/-! # 实际测度迹控制单点评价壳的低片段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 旧初等壳含滤子时，也含这个滤子的真实载体。 -/
theorem mh_filter_domain_mem_l {ω c d H R X S D U : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (uX : M.mem U X) (filter : FilterZF.IsFilter_d (ℳ := M) D U) : M.mem D X := by
  let ρ : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .conj (.mem .newest (.bound 1)) (Formula.forallMem (.bound 1) (Formula.subset .newest (.bound 1)))
    delta0 := deltaₛ .conj (.mem ..) (.forallMem _ (.atom ..)) }
  have read A : φ.toUnarySchema.denote ρ A ↔ M.mem A U ∧ ∀ B, M.mem B U → M.MemberSubset B A := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_subset_iff]
    rfl
  have dH := tr U (sub.subset U uX) D filter.2.1
  obtain_dep ⟨A,aX,h⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ (fun _ => uX) dH
    ((read D).mpr ⟨filter.2.1,filter.1⟩)
  obtain_dep ⟨aU,top⟩ := (read A).mp h
  exact (Z.1.eq_of_same_members A D (fun x => ⟨filter.1 A aU x,top D filter.2.1 x⟩)) ▸ aX

/-- 一条旧壳测度迹上的共同点已经保持任意小集合的迹。
    大纤维的值和该纤维集合自身均由原初等性取回。 -/
theorem mh_eval_measure_trace_l {ω χ c d H R X S D U C σ ν j a Y : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (dX : M.mem D X) (uX : M.mem U X) (cX : M.mem C X)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d σ D U)
    (νσ : M.mem ν σ) (small : M.IsSetInjectionFromTo I j C ν)
    (ad : M.mem a D) (hit : ∀ E, M.mem E X → M.mem E U → M.mem a E)
    (eval : Mh_eval_d D H X a Y) :
    ∀ y, M.mem y Y ∧ M.mem y C ↔ M.mem y X ∧ M.mem y C := by
  let tr := ZF.h_transitive_l I Z hH
  have old := eval.contains_l CM hw reg wχ hH model sub elem dX ad
  intro y
  refine ⟨?_,fun h => ⟨old y h.1,h.2⟩⟩
  rintro ⟨yY,yC⟩
  obtain_dep ⟨f,fX,ff,ay⟩ := (eval y).mp yY
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  let φ : Delta0UnarySchema 1 := {code := .mem 0 1,delta0 := .mem ..}
  obtain_dep ⟨o,oX,oc⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ (fun _ => cX) (ff.bound_l ay).2 yC
  obtain_dep ⟨g,gX,cut⟩ := mh_cut_mem_l CM hw reg wχ hH model sub elem dX cX fX oX ff oc
  obtain_dep ⟨b,E,_,eU,fiber,_⟩ := nm_small_fiber_l Z ultra complete νσ small cut.1
  have bX := mh_value_mem_l I Z hw tr model sub elem dX uX gX ultra.1 ultra.2.1 cut.1 ⟨E,eU,fiber⟩
  let η : Env M 4 := ⟨fun i => [b,g,D,U].get i,fun _ => b⟩
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ .conj (mh_fiber0_m (.bound 3) (.bound 2) (.bound 1) .newest) (.mem .newest (.bound 4))
    delta0 := deltaₛ .conj (mh_fiber0_delta_l ..) (.mem ..) }
  have read E : ψ.toUnarySchema.denote η E ↔ Mf_fiber_d D g b E ∧ M.mem E U := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,mh_fiber0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨E',eX,e'⟩ := mh_delta_witness_l I Z hw tr model sub elem ψ η
    (Fin.cases bX (Fin.cases gX (Fin.cases dX (Fin.cases uX (fun i => Fin.elim0 i)))))
    (tr U (sub.subset U uX) E eU) ((read E).mpr ⟨fiber,eU⟩)
  obtain_dep ⟨f',e'U⟩ := (read E').mp e'
  have ab := ((f' a).mp (hit E' eX e'U)).2
  have eq := (fn0_function_l (ZF.modelsKP Z) cut.1).1.2 a y b (cut.2.1 a ad y yC ay) ab
  exact ⟨eq.symm ▸ bX,yC⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_3_MeasureTrace

section _merged_4_MeasuredExtension
/-! # 单实数的实际测度扩壳 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Mh_eval_row_d / mh_eval_row_m (X H P b n A) in M :=
  ⟪∃ D r, Rq_words_d(n,P,D) ∧ Fn0_d(n,P,r) ∧ r ⊆ b ∧ Mh_eval_d(D,H,X,r,A)⟫

/-- 给定一个实数的实际集中完备塔，扩壳捕获同一分支的全部有限节点。
    旧壳和小集合分别有严格低于完备界的实际大小界。 -/
theorem mh_measured_extension_l {ω χ H c R X d S P Q T F x U_t L C σ μ ν j k : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (wX : M.mem ω X) (pX : M.mem P X) (qX : M.mem Q X) (cX : M.mem C X)
    (realWords : Fseq_space_d I ω ω L) (oldWords : M.MemberSubset L X) (oldPool : M.MemberSubset U_t X)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F)
    (fx : Fn0_d ω ω x) (measured : Td_measured_projection_d ω P Q T U_t x)
    (pool : Rq_complete_pool_d ω P σ U_t)
    (inf : M.IsInfiniteCardinal I ω μ) (μσ : M.mem μ σ) (νσ : M.mem ν σ)
    (smallX : M.IsSetInjectionFromTo I j X μ) (smallC : M.IsSetInjectionFromTo I k C ν) :
    ∃ Y e V b q, Ssub_d I c e H R Y V ∧ Selem_d I ω c e ∧ M.MemberSubset X Y ∧
      M.CardinalLessOrEqual I Y μ ∧
      (∀ y, M.mem y Y ∧ M.mem y C ↔ M.mem y X ∧ M.mem y C) ∧
      Fn0_d ω P b ∧ Fn0_d ω Q q ∧ Td_zip_d x b q ∧ Branch_d F T q ∧
      ∀ n, M.mem n ω → ∃ t, M.mem t Y ∧ M.mem t T ∧ M.IsRestrictionOf I t q n := by
  let kp := ZF.modelsKP Z
  let tr := ZF.h_transitive_l I Z hH
  obtain_dep ⟨b,q,fb,fq,zip,path,stages⟩ := mh_measured_branch_l CM hw pair words fx measured pool μσ smallX
  let bf := fn0_function_l kp fb
  have space {n D} (d : Rq_words_d n P D) : M.IsFunctionSpace I D n P := (rq_words_l Z).mp d
  have same {n a r : M.Domain} (fa : Fn0_d n P a) (fr : Fn0_d n P r)
      (ab : M.MemberSubset a b) (rb : M.MemberSubset r b) : a = r :=
    ((ds_restrict_iff_l I (fn0_function_l kp fa) bf.1).mpr ab).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l kp fr) bf.1).mpr rb)
  let ρ : Env M 4 := ⟨fun i => [b,P,H,X].get i,fun _ => X⟩
  let φ : BinarySchema 4 := {code := closedₛ (mh_eval_row_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n A : φ.denote ρ n A ↔ Mh_eval_row_d X H P b n A := readₛ mh_eval_row_sat_l Z.1 ..
  obtain_dep ⟨B,pow⟩ := ZF.exists_powerSet Z H
  obtain_dep ⟨G,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := B) (by
    intro n nw
    obtain_dep ⟨U,D,r,_,ds,_,_,rD,rb,_⟩ := stages n nw
    obtain_dep ⟨A,ev⟩ := mh_eval_exists_l Z D H X r
    exact ⟨A,(sat n A).mpr ⟨D,r,ds,(ds r).mp rD,rb,ev⟩⟩)
    (fun n _ A B ha hb => by
      obtain_dep ⟨D,r,ds,fr,rb,ev⟩ := (sat n A).mp ha
      obtain_dep ⟨E,s,es,fs,sb,ev'⟩ := (sat n B).mp hb
      have eq := Z.1.eq_of_same_members E D (fun z => (es z).trans (ds z).symm)
      subst E
      have eq := same fs fr sb rb
      subst s
      exact Z.1.eq_of_same_members A B (fun y => (ev y).trans (ev' y).symm))
    (fun n A _ ha => (pow A).mpr (fun y hy => by
      obtain_dep ⟨_,_,_,_,_,ev⟩ := (sat n A).mp ha
      exact ev.subset_l y hy))
  have atStage {n A} (na : Rd_entry_d n A G) : ∃ D r, Rq_words_d n P D ∧ M.mem D X ∧ M.mem r D ∧
      M.MemberSubset r b ∧ Mh_eval_d D H X r A ∧
      ∀ y, M.mem y A ∧ M.mem y C ↔ M.mem y X ∧ M.mem y C := by
    obtain_dep ⟨nw,h⟩ := (graph n A).mp na
    obtain_dep ⟨D,r,ds,fr,rb,ev⟩ := (sat n A).mp h
    obtain_dep ⟨U,E,s,u_t,es,ultra,complete,sE,sb,test⟩ := stages n nw
    have eq := Z.1.eq_of_same_members E D (fun z => (es z).trans (ds z).symm)
    subst E
    have eq := same ((es s).mp sE) fr sb rb
    subst s
    have uX := oldPool U u_t
    have dX := mh_filter_domain_mem_l CM hw tr model sub elem uX ultra.1
    exact_pack ⟨D,r,ds,dX,sE,rb,ev,mh_eval_measure_trace_l CM hw reg wχ hH model sub elem dX uX cX
      ultra complete νσ smallC sE test ev⟩
  have mono {n m A B} (na : Rd_entry_d n A G) (mb : Rd_entry_d m B G) (nm : M.MemberSubset n m) :
      M.MemberSubset A B := by
    obtain_dep ⟨D,r,ds,dX,rD,rb,ev,_⟩ := atStage na
    obtain_dep ⟨E,s,es,eX,sE,sb,ev',_⟩ := atStage mb
    have fr := space ds r |>.mp rD
    have fs := space es s |>.mp sE
    have rs := ds_prefix_mono_l I fr fs.1 ((ds_restrict_iff_l I fr bf.1).mpr rb)
      ((ds_restrict_iff_l I fs bf.1).mpr sb) nm
    exact mh_eval_prefix_l CM hw reg wχ hH model sub elem dX eX (space ds) (space es) nm rD sE rs ev ev'
  obtain_dep ⟨E,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨Y,union⟩ := KP.exists_union kp E
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨A₀,_,oa⟩ := fn.2.2 o ow
  have aE := (range A₀).mpr ⟨o,oa⟩
  have cardE : M.CardinalLessOrEqual I E μ := by
    have fnE : M.IsSetFunctionFromTo I G ω E := ⟨fn.1,fn.2.1,fun n nw =>
      (fn.2.2 n nw).imp fun A h => ⟨(range A).mpr ⟨n,h.2⟩,h.2⟩⟩
    obtain_dep ⟨a,ai⟩ := ZFC.surjection_bound_l I CM fnE (fun A ha => ((range A).mp ha).imp
      fun n na => ⟨fn.input_mem_of_pairMember na,na⟩)
    obtain_dep ⟨i,ii⟩ := inf.2
    exact ZF.exists_compositionInjection Z I ai ii
  have smallY := ZFC.infinite_union_l I CM hw inf cardE union (fun A h => by
    obtain_dep ⟨n,na⟩ := (range A).mp h
    obtain_dep ⟨_,_,_,_,rD,_,ev,_⟩ := atStage na
    exact ev.small_l Z rD inf.1.1 smallX)
  have old : M.MemberSubset X Y := by
    obtain_dep ⟨_,_,_,dX,rD,_,ev,_⟩ := atStage oa
    exact fun x hx => (union x).mpr ⟨A₀,aE,ev.contains_l CM hw reg wχ hH model sub elem dX rD x hx⟩
  obtain_dep ⟨e,V,sy,ey⟩ := mh_elementary_union_l I Z hw model.1 ⟨A₀,aE⟩ union (by
      intro A B hA hB
      obtain_dep ⟨n,na⟩ := (range A).mp hA
      obtain_dep ⟨m,mb⟩ := (range B).mp hB
      have oω := hw.isOrdinal kp
      rcases oω.wellOrder.linear.compare n (fn.input_mem_of_pairMember na) m (fn.input_mem_of_pairMember mb) with eq | lt | gt
      · have edge : Rd_entry_d m A G := Z.1.eq_of_same_members n m eq ▸ na
        have e := fn.1.2 m A B edge mb
        exact ⟨B,hB,fun _ hx => e ▸ hx,fun _ hx => hx⟩
      · exact ⟨B,hB,mono na mb ((oω.mem (fn.input_mem_of_pairMember mb)).transitive.memberSubset lt),fun _ hx => hx⟩
      · exact ⟨A,hA,fun _ hx => hx,mono mb na ((oω.mem (fn.input_mem_of_pairMember na)).transitive.memberSubset gt)⟩)
    (fun A ha => by
      obtain_dep ⟨n,na⟩ := (range A).mp ha
      obtain_dep ⟨_,_,_,dX,rD,_,ev,_⟩ := atStage na
      exact mh_eval_elementary_l CM hw reg wχ hH model sub elem dX rD ev)
  refine_pack ⟨Y,e,V,b,q,sy,ey,old,smallY,?_,fb,fq,zip,path,?_⟩
  · intro y
    refine ⟨?_,fun h => ⟨old y h.1,h.2⟩⟩
    rintro ⟨hy,hC⟩
    obtain_dep ⟨A,ha,yA⟩ := (union y).mp hy
    obtain_dep ⟨n,na⟩ := (range A).mp ha
    obtain_dep ⟨_,_,_,_,_,_,_,trace⟩ := atStage na
    exact (trace y).mp ⟨yA,hC⟩
  · intro n nw
    obtain_dep ⟨A,_,na⟩ := fn.2.2 n nw
    obtain_dep ⟨D,r,ds,dX,rD,rb,ev,_⟩ := atStage na
    have fr := (ds r).mp rD
    have rY := (union r).mpr ⟨A,(range A).mpr ⟨n,na⟩,ev.point_l CM hw reg wχ hH model sub elem dX rD⟩
    obtain_dep ⟨s,fs,sx,_⟩ := ds_prefix_l I Z hw (fn0_function_l kp fx) nw
    obtain_dep ⟨t,ft,tq,_⟩ := ds_prefix_l I Z hw (fn0_function_l kp fq) nw
    have rt := (ds_restrict_iff_l I (fn0_function_l kp fr) bf.1).mpr rb
    have node := mh_zip_node_mem_l CM hw reg wχ hH model sy ey (old ω wX) (old P pX) (old Q qX)
      (old s (oldWords s ((realWords s).mpr ⟨n,nw,fs⟩))) rY pair nw
      (fn0_of_function_l kp fs) fr (fn0_of_function_l kp ft) (zip.restrict_l Z sx rt tq)
    exact ⟨t,node,path t ((words t).mpr ⟨n,nw,ft⟩) ((ds_restrict_iff_l I ft (fn0_function_l kp fq).1).mp tq),tq⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_4_MeasuredExtension
