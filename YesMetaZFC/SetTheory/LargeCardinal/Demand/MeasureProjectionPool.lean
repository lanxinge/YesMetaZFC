import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 实数量词投影时按有限见证词推前的可数测度池 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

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
  obtain ⟨L,space⟩ := ZF.fseq_space_exists_l I Z hw A
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I L U
  have smallB := ZF.countable_product_l I Z hw (ZF.countable_fseq_l I Z hw smallA space) smallU prod
  let ρ : Env M 5 := ⟨fun i => [U,Q,P,A,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 5 := {
    body := rq_proj_row_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ψ : UnarySchema 5 := {body := .existsE φ.body}
  have sat k E : φ.denote ρ k E ↔ Rq_proj_row_d ω A P Q U k E := rq_proj_row_sat_l Z.1 ..
  have ask k : ψ.denote ρ k ↔ ∃ E, Rq_proj_row_d ω A P Q U k E :=
    (Formula.satisfies_exists_iff ..).trans (exists_congr (sat k))
  obtain ⟨D,sep⟩ := ZF.separation_exists_d Z ψ ρ B
  have domain k : M.mem k D ↔ ∃ E, Rq_proj_row_d ω A P Q U k E := by
    refine (sep k).trans ((and_congr_right fun _ => ask k).trans ⟨And.right,?_⟩)
    intro h
    obtain ⟨E,n,nw,t,μ,X,Y,f,kt,tU,ft,rest⟩ := h
    exact ⟨(prod k).mpr ⟨t,(space t).mpr ⟨n,nw,fn0_function_l K ft⟩,μ,tU,kt⟩,
      E,n,nw,t,μ,X,Y,f,kt,tU,ft,rest⟩
  obtain ⟨J,G,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ D (fun k dk => by
    obtain ⟨E,h⟩ := (domain k).mp dk
    exact ⟨E,(sat k E).mpr h⟩)
  obtain ⟨V,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have F : M.IsSetFunctionFromTo I G D V :=
    ⟨fn.1,fn.2.1,fun k hk => (fn.2.2 k hk).imp fun E h => ⟨(range E).mpr ⟨k,h.2⟩,h.2⟩⟩
  have sur : M.IsSetSurjectiveOnto I G D V := fun E h => ((range E).mp h).imp fun k hk =>
    ⟨F.input_mem_of_pairMember hk,hk⟩
  obtain ⟨a,ai⟩ := ZFC.surjection_bound_l I CM F sur
  obtain ⟨b,bi⟩ := ZF.exists_inclusionInjection Z I (source := D) (target := B) (fun k dk => ((sep k).mp dk).1)
  obtain ⟨c,ci⟩ := smallB
  obtain ⟨d,di⟩ := ZF.exists_compositionInjection Z I bi ci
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
  obtain ⟨Y,yY⟩ := ZF.exists_functionSpace Z I n Q
  obtain ⟨f,hf⟩ := td_tag_map_l Z prod tag words yY
  obtain ⟨E,he,_⟩ := ed_push_measure_l Z ultra hf.2
  have kD := (p.domain k).mpr ⟨E,n,nw,t,μ,X,Y,f,key,μU,tag,(rq_words_l Z).mpr words,
    (rq_words_l Z).mpr yY,ultra,hf,he⟩
  obtain ⟨F,_,kF⟩ := p.function.2.1 k kD
  obtain ⟨m,_,s,ν,X₀,Y₀,f₀,ks,_,ts,w₀,y₀,_,hf₀,he₀⟩ := p.row k F kF
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key ks
  have eq := (fn0_function_l K tag).2.1.eq Z.1 (fn0_function_l K ts).2.1
  subst m
  have eX : X₀ = X := Z.1.eq_of_same_members X₀ X fun p => (w₀ p).trans
    ((rq_words_l Z).mpr words p).symm
  subst X₀
  exact ⟨F,Y₀,f₀,kF,(rq_words_l Z).mp y₀,hf₀,he₀⟩

include Z in
/-- 推前池中没有额外的维数或额外的完备度要求。 -/
theorem Rq_proj_pool_d.complete_l {ω A P Q U D G V κ : M.Domain}
    (p : Rq_proj_pool_d ω A P Q U D G V) (pool : Rq_complete_pool_d ω P κ U) :
    Rq_complete_pool_d ω Q κ V := by
  intro E eV
  obtain ⟨k,kE⟩ := (p.range E).mp eV
  obtain ⟨n,nw,t,μ,X,Y,f,_,μU,_,wX,wY,ultra,hf,he⟩ := p.row k E kE
  obtain ⟨m,X₀,_,w₀,u₀,c₀⟩ := pool μ μU
  obtain ⟨p,hp⟩ := ultra.2.1 X ultra.1.2.1
  have h₀ := u₀.1.1 X ultra.1.2.1 p hp
  have eq := (fn0_function_l K ((wX p).mp hp)).2.1.eq Z.1 (fn0_function_l K ((w₀ p).mp h₀)).2.1
  subst m
  have eX := Z.1.eq_of_same_members X₀ X fun p => (w₀ p).trans (wX p).symm
  subst X₀
  obtain ⟨E₀,he₀,maximal⟩ := ed_push_measure_l Z ultra hf.2
  have eE := Z.1.eq_of_same_members E₀ E fun v => (he₀ v).trans (he v).symm
  exact ⟨n,Y,nw,wY,eE ▸ maximal,ed_push_complete_l Z ultra.1 hf.2 he c₀⟩

end YesMetaZFC.SetTheory.LargeCardinal
