import YesMetaZFC.SetTheory.Pmax.Hull.MeasureTrace
import YesMetaZFC.SetTheory.Pmax.Hull.MeasuredBranch
import YesMetaZFC.SetTheory.Pmax.Hull.PrefixEvaluation
import YesMetaZFC.SetTheory.Pmax.Hull.BranchNodes
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainUnion
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementary
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullGrowth
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 单实数的实际测度扩壳 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨b,q,fb,fq,zip,path,stages⟩ := mh_measured_branch_l CM hw pair words fx measured pool μσ smallX
  let bf := fn0_function_l kp fb
  have space {n D} (d : Rq_words_d n P D) : M.IsFunctionSpace I D n P := (rq_words_l Z).mp d
  have same {n a r : M.Domain} (fa : Fn0_d n P a) (fr : Fn0_d n P r)
      (ab : M.MemberSubset a b) (rb : M.MemberSubset r b) : a = r :=
    ((ds_restrict_iff_l I (fn0_function_l kp fa) bf.1).mpr ab).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l kp fr) bf.1).mpr rb)
  let ρ : Env M 4 := ⟨fun i => [b,P,H,X].get i,fun _ => X⟩
  let φ : BinarySchema 4 := {code := closedₛ (mh_eval_row_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n A : φ.denote ρ n A ↔ Mh_eval_row_d X H P b n A := readₛ mh_eval_row_sat_l Z.1 ..
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z H
  obtain ⟨G,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := B) (by
    intro n nw
    obtain ⟨U,D,r,_,ds,_,_,rD,rb,_⟩ := stages n nw
    obtain ⟨A,ev⟩ := mh_eval_exists_l Z D H X r
    exact ⟨A,(sat n A).mpr ⟨D,r,ds,(ds r).mp rD,rb,ev⟩⟩)
    (fun n _ A B ha hb => by
      obtain ⟨D,r,ds,fr,rb,ev⟩ := (sat n A).mp ha
      obtain ⟨E,s,es,fs,sb,ev'⟩ := (sat n B).mp hb
      have eq := Z.1.eq_of_same_members E D (fun z => (es z).trans (ds z).symm)
      subst E
      have eq := same fs fr sb rb
      subst s
      exact Z.1.eq_of_same_members A B (fun y => (ev y).trans (ev' y).symm))
    (fun n A _ ha => (pow A).mpr (fun y hy => by
      obtain ⟨_,_,_,_,_,ev⟩ := (sat n A).mp ha
      exact ev.subset_l y hy))
  have atStage {n A} (na : Rd_entry_d n A G) : ∃ D r, Rq_words_d n P D ∧ M.mem D X ∧ M.mem r D ∧
      M.MemberSubset r b ∧ Mh_eval_d D H X r A ∧
      ∀ y, M.mem y A ∧ M.mem y C ↔ M.mem y X ∧ M.mem y C := by
    obtain ⟨nw,h⟩ := (graph n A).mp na
    obtain ⟨D,r,ds,fr,rb,ev⟩ := (sat n A).mp h
    obtain ⟨U,E,s,u_t,es,ultra,complete,sE,sb,test⟩ := stages n nw
    have eq := Z.1.eq_of_same_members E D (fun z => (es z).trans (ds z).symm)
    subst E
    have eq := same ((es s).mp sE) fr sb rb
    subst s
    have uX := oldPool U u_t
    have dX := mh_filter_domain_mem_l CM hw tr model sub elem uX ultra.1
    exact ⟨D,r,ds,dX,sE,rb,ev,mh_eval_measure_trace_l CM hw reg wχ hH model sub elem dX uX cX
      ultra complete νσ smallC sE test ev⟩
  have mono {n m A B} (na : Rd_entry_d n A G) (mb : Rd_entry_d m B G) (nm : M.MemberSubset n m) :
      M.MemberSubset A B := by
    obtain ⟨D,r,ds,dX,rD,rb,ev,_⟩ := atStage na
    obtain ⟨E,s,es,eX,sE,sb,ev',_⟩ := atStage mb
    have fr := space ds r |>.mp rD
    have fs := space es s |>.mp sE
    have rs := ds_prefix_mono_l I fr fs.1 ((ds_restrict_iff_l I fr bf.1).mpr rb)
      ((ds_restrict_iff_l I fs bf.1).mpr sb) nm
    exact mh_eval_prefix_l CM hw reg wχ hH model sub elem dX eX (space ds) (space es) nm rD sE rs ev ev'
  obtain ⟨E,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain ⟨Y,union⟩ := KP.exists_union kp E
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨A₀,_,oa⟩ := fn.2.2 o ow
  have aE := (range A₀).mpr ⟨o,oa⟩
  have cardE : M.CardinalLessOrEqual I E μ := by
    have fnE : M.IsSetFunctionFromTo I G ω E := ⟨fn.1,fn.2.1,fun n nw =>
      (fn.2.2 n nw).imp fun A h => ⟨(range A).mpr ⟨n,h.2⟩,h.2⟩⟩
    obtain ⟨a,ai⟩ := ZFC.surjection_bound_l I CM fnE (fun A ha => ((range A).mp ha).imp
      fun n na => ⟨fn.input_mem_of_pairMember na,na⟩)
    obtain ⟨i,ii⟩ := inf.2
    exact ZF.exists_compositionInjection Z I ai ii
  have smallY := ZFC.infinite_union_l I CM hw inf cardE union (fun A h => by
    obtain ⟨n,na⟩ := (range A).mp h
    obtain ⟨_,_,_,_,rD,_,ev,_⟩ := atStage na
    exact ev.small_l Z rD inf.1.1 smallX)
  have old : M.MemberSubset X Y := by
    obtain ⟨_,_,_,dX,rD,_,ev,_⟩ := atStage oa
    exact fun x hx => (union x).mpr ⟨A₀,aE,ev.contains_l CM hw reg wχ hH model sub elem dX rD x hx⟩
  obtain ⟨e,V,sy,ey⟩ := mh_elementary_union_l I Z hw model.1 ⟨A₀,aE⟩ union (by
      intro A B hA hB
      obtain ⟨n,na⟩ := (range A).mp hA
      obtain ⟨m,mb⟩ := (range B).mp hB
      have oω := hw.isOrdinal kp
      rcases oω.wellOrder.linear.compare n (fn.input_mem_of_pairMember na) m (fn.input_mem_of_pairMember mb) with eq | lt | gt
      · have edge : Rd_entry_d m A G := Z.1.eq_of_same_members n m eq ▸ na
        have e := fn.1.2 m A B edge mb
        exact ⟨B,hB,fun _ hx => e ▸ hx,fun _ hx => hx⟩
      · exact ⟨B,hB,mono na mb ((oω.mem (fn.input_mem_of_pairMember mb)).transitive.memberSubset lt),fun _ hx => hx⟩
      · exact ⟨A,hA,fun _ hx => hx,mono mb na ((oω.mem (fn.input_mem_of_pairMember na)).transitive.memberSubset gt)⟩)
    (fun A ha => by
      obtain ⟨n,na⟩ := (range A).mp ha
      obtain ⟨_,_,_,dX,rD,_,ev,_⟩ := atStage na
      exact mh_eval_elementary_l CM hw reg wχ hH model sub elem dX rD ev)
  refine ⟨Y,e,V,b,q,sy,ey,old,smallY,?_,fb,fq,zip,path,?_⟩
  · intro y
    refine ⟨?_,fun h => ⟨old y h.1,h.2⟩⟩
    rintro ⟨hy,hC⟩
    obtain ⟨A,ha,yA⟩ := (union y).mp hy
    obtain ⟨n,na⟩ := (range A).mp ha
    obtain ⟨_,_,_,_,_,_,_,trace⟩ := atStage na
    exact (trace y).mp ⟨yA,hC⟩
  · intro n nw
    obtain ⟨A,_,na⟩ := fn.2.2 n nw
    obtain ⟨D,r,ds,dX,rD,rb,ev,_⟩ := atStage na
    have fr := (ds r).mp rD
    have rY := (union r).mpr ⟨A,(range A).mpr ⟨n,na⟩,ev.point_l CM hw reg wχ hH model sub elem dX rD⟩
    obtain ⟨s,fs,sx,_⟩ := ds_prefix_l I Z hw (fn0_function_l kp fx) nw
    obtain ⟨t,ft,tq,_⟩ := ds_prefix_l I Z hw (fn0_function_l kp fq) nw
    have rt := (ds_restrict_iff_l I (fn0_function_l kp fr) bf.1).mpr rb
    have node := mh_zip_node_mem_l CM hw reg wχ hH model sy ey (old ω wX) (old P pX) (old Q qX)
      (old s (oldWords s ((realWords s).mpr ⟨n,nw,fs⟩))) rY pair nw
      (fn0_of_function_l kp fs) fr (fn0_of_function_l kp ft) (zip.restrict_l Z sx rt tq)
    exact ⟨t,node,path t ((words t).mpr ⟨n,nw,ft⟩) ((ds_restrict_iff_l I ft (fn0_function_l kp fq).1).mp tq),tq⟩

end YesMetaZFC.SetTheory.Pmax
