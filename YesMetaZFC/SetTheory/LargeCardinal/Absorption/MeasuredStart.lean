import YesMetaZFC.SetTheory.LargeCardinal.Absorption.BoundedLimit
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRoot
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRealLimit
import YesMetaZFC.SetTheory.KP.OrdinalLimit
open scoped YesMetaZFC.Tactic.Slim

/-! # 携带正规测度的返回图及反例吸收极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从同一个携带正规测度的可数壳启动原反例的吸收列。返回的高层图
在每个后继和最终极限上都限制为同一低层返回图。 -/
theoremₛ nm_counterexample_run_l {Ω A κ B₀ U₀} (hw : M.IsOmega Ω)
    (seq : Wd_sequence_d I Ω A) (bound : M.IsSetFunctionFromTo I A Ω κ)
    (meas : Measurable_d I κ) (space : Baire_d I Ω B₀) (sub : M.MemberSubset U₀ B₀)
    (bad : ¬ (lar_model_l Z U₀).SatisfiesSentence Axioms.ad_axiom) :
    ∃ x : Fin 18 → M.Domain, ∃ U Y d a X T b V W j, Smem_d I b V W ∧ V_d I κ V ∧
    ∃ src : Smem_d I a X T, ∃ cert : Zc_model_d I Ω a X T,
      M.TransitiveSet X ∧
      let N := smdl_structure_l I (R := T) src.1.2.1
      let native := ZFC.models_zf_l (cert.native_l I Z hw)
      let J := kp_pair_l (ZF.modelsKP native)
    ∃ w A₁ μ o ξ p Q G U₁ : N.Domain, Rd_entry_d U₁.val U₀ j ∧
      w.val = Ω ∧ p.val = x 4 ∧ Bc_binary_d w p ∧
      N.IsSetFunctionFromTo J A₁ w μ ∧ (∀ t, ¬ N.mem t o) ∧ Entry_d N o ξ A₁ ∧
      ∃ K o₀, (∀ t, ¬ M.mem t o₀) ∧ Rd_entry_d o₀ K A ∧ Rd_entry_d ξ.val K j ∧
      ∃ T₀ β V₀ d₀ S₀ P₀ c₀ R₀ π₀, ∃ z : Fin 27 → M.Domain,
      Rf_hull_d Z Ω T₀ (ab_test_queries_l (jp_counter_m lr_payoff_m) (jp_counter_closed_l lr_payoff_closed_l) ++ ab_measured_queries_l) z β V₀ d₀ S₀ P₀ c₀ R₀ π₀ ∧
      ∃ γ ℓ, Oh_bound_d P₀ γ ∧ M.IsLimitOrdinal ℓ ∧ M.mem γ ℓ ∧
      ∃ y : Fin 18 → M.Domain, (∀ k, Rd_entry_d (y k) (x k) π₀) ∧ y 0 = Ω ∧ y 4 = x 4 ∧
      ∃ U₂, (∀ t, M.mem t U₂ ↔ M.mem t (y 2) ∧ M.mem t U₀) ∧
        Lar_tc_d U₂ (y 2) (y 1) ∧ Fseq_space_d I Ω Ω (y 3) ∧
        Jp_counter_d lr_payoff_m U₂ y ∧ Gs_number_d I Ω (y 3) (y 7) ∧
        ¬ Gs_det_d Ω (y 2) (y 3) (y 7) (y 8) (y 6) ∧
      ∃ i p F r s, ∃ v : Fin 26 → M.Domain,
        (∀ t, ¬ M.mem t i) ∧ Rd_entry_d i p F ∧ KPair_d M p r s ∧ Rt_tuple_d v r ∧
        v 0 = a ∧ v 1 = X ∧ v 2 = T ∧ v 3 = j ∧ v 4 = A₁.val ∧ v 5 = Q.val ∧ v 6 = G.val ∧
        ∃ C V' W', Ab_measured_final_d hZFC Ω P₀ C V' W' π₀ b V d Y κ U F (y 2) ℓ := by
  obtain ⟨S₀,tc₀⟩ := lar_tc_exists_l Z U₀ B₀
  have seed : Lar_seed_d Z Ω U₀ B₀ S₀ := ⟨space,tc₀⟩
  rw [lar_model_eq_l Z seed] at bad
  obtain ⟨x,ew,_,eb,data,number⟩ := lar_counterexample_data_l Z seed sub bad
  have binary : Bc_binary_d Ω (x 4) := ew ▸ data.binary
  have reg := meas.regular_l I Z
  have strong := meas.strong_limit_l I hZFC
  haveₛ⟨o,K,_,V,μ,empty,first,woodin,_,_,wκ,rank,fa,aV,mV,pV⟩ := wd_bounded_rank_l via []
  have originalFirst := first
  haveₛ⟨U,ultra,nonprincipal,complete,normal⟩ := measurable_normal_l I (ZFC.models_zfdc_l hZFC) meas
  have measure : Nm_measure_d κ U := ⟨ultra,nonprincipal,complete,normal⟩
  haveₛ wV := ZF.v_ordinal_mem_l via [Z]
  haveₛ ends := rd_entry_transitive_l via [v_transitive_l I rank]
  -- 只需多放入地面谓词。配对名在吸收极限中由其像重新构造。
  have bV := ZF.v_function_space_mem_l I Z rank reg.isLimitOrdinal wV (fun _ h => h) space.2
  have uV := v_subset_mem_l I rank bV sub
  let z : Fin 7 → M.Domain := Fin.cases U₀ [Ω,A,o,K,μ,x 4].get
  have inside : ∀ i, M.mem (z i) V := Fin.cases uV (by rowₛ)
  haveₛ⟨α,Y,d,S,P,c,R,π,model,rankY,regular,top,pt,count₀,map,ww,theory,collect,power,
    k,u,kk,uu,hm,a,X,T,b,W,j,target,ct,src,cert,ab,xV,tw,xP,rankX,xt,count,low,cut,wj,params⟩ :=
    nm_root_l hZFC hw wκ reg strong measure rank z inside
  obtain ⟨u₁,imageU⟩ := params 0
  let U₁ : (smdl_structure_l I (R := T) src.1.2.1).Domain :=
    ⟨u₁,low.1.1.input_mem_of_pairMember imageU⟩
  haveₛ⟨w,A₁,μ₁,o₁,ξ,p,Q,G,σ,wΩ,px,_,clock,binary₁,seq₁,fn,_,zero,initial,image,product,name,H,generic⟩ :=
    wd_prepare_rank_l hZFC hw binary rank reg.isLimitOrdinal seq fa empty first target ct src cert xt count low
      (by chaseₛ) (fun i => params i.succ)
  haveₛ⟨i,F₀,r,v,zero',vr,old,vi,_,head⟩ := ab_original_zero_l Z hw cert src xt count target low clock seq₁ product generic
  have ev₀ : v 0 = a := head 0
  have ev₁ : v 1 = X := head 1
  have ev₂ : v 2 = T := head 2
  have ev₃ : v 3 = j := head 3
  have ev₄ : v 4 = A₁.val := head 4
  have ev₅ : v 5 = Q.val := head 5
  have ev₆ : v 6 = G.val := head 6
  let h : Fin 6 → M.Domain := fun i => [c,P,R,π,k.val,u.val].get i
  obtainₛ s from rt_tuple_exists_l (ZF.modelsKP Z) h
  obtain ⟨p₀,ps⟩ := (I).total r s
  have root : Ab_measured_record_d Z Ω b V W d Y κ U i (v 13) p₀ := by
    exact_pack ⟨r,s,ps,v,⟨vr,old.machine,vi,rfl⟩,h,hs,top,pt,map,kk,uu,ev₁.symm ▸ xV,
      ev₁.symm ▸ ev₃.symm ▸ cut⟩
  have native := ZFC.models_zf_l (cert.native_l I Z hw)
  have subG : M.MemberSubset H X := by
    have sub := ((src.generic_code_l I Z.1 xt (ZF.modelsKP native) Q G Q H).mp generic).1
    exact fun t ht => xt Q.val Q.property t (sub t ht)
  let z : Fin 27 → M.Domain := Fin.cases U₀ (Fin.addCases (m := 8) (n := 18) (motive := fun _ => M.Domain)
    (fun k => [b,V,W,d,Y,κ,U,p₀].get k) x)
  haveₛ⟨T₀,β,V₀,d₀,S₀,P₀,c₀,R₀,π₀,test,hωP,hXP,subX,_,_,fixedX,fixedG,fixed,_⟩ :=
    ab_test_l hZFC hw src xt (by chaseₛ) (ZF.modelsKP native) count subG
      (jp_counter_m lr_payoff_m) (jp_counter_closed_l lr_payoff_closed_l) Fin.elim0 (fun k => k.elim0) z ab_measured_queries_l
  haveₛ⟨γ,height,_⟩ := oh_countable_l Z test.transitive test.count
  haveₛ⟨ℓ,lim,γℓ⟩ := kp_ordinal_limit_above_l (ZF.modelsKP Z) (ZF.separates_l Z) hw height.ordinal
  have yt := v_transitive_l I rankY
  have support := nm_support_height_l hZFC hw reg.isCardinal wκ lim.1 measure
    (yt κ (by chaseₛ))
  haveₛ limit := nm_support_trans_limit_l via [reg.isCardinal.1]
  have params (k : Fin 8) : ∃ t, Rd_entry_d t ([b,V,W,d,Y,κ,U,p₀].get k) π₀ := by
    simpa only [z,Fin.cases_succ,Fin.addCases_left] using test.params (k.castAdd 18).succ
  have source (k : Fin 7) : ∃ t, Rd_entry_d t ([b,V,W,d,Y,κ,U].get k) π₀ := by
    have e : [b,V,W,d,Y,κ,U,p₀].get k.castSucc = [b,V,W,d,Y,κ,U].get k :=
      by revert k; rowₛ
    exact e ▸ params k.castSucc
  obtain ⟨y,images⟩ := Classical.axiomOfChoice (fun k : Fin 18 => by
    simpa only [z,Fin.cases_succ,Fin.addCases_right] using test.params (Fin.natAdd 8 k).succ)
  have yi (k : Fin 18) : Rd_entry_d (y k) (x k) π₀ := images k
  obtain ⟨U₂,au⟩ := test.params 0
  change Rd_entry_d U₂ U₀ π₀ at au
  obtain ⟨eω,ea,reals,tc,finite,bad',present,no⟩ :=
    test.counterexample_l Z hw hωP lr_payoff_closed_l ew yi au (eb.symm ▸ space) data
  have trace := test.pred_trace_l Z hw hωP au (yi 2) reals (eb.symm ▸ sub)
  have number' := test.game_number_l Z hw hωP finite (yi 3) (yi 7) (ew ▸ number)
  let B := y 2
  have fx := old.machine.queue.frame.real
  have hx : M.mem (v 13) B := (reals _).mpr ⟨subX _ (ev₁ ▸ old.real_inside),fx⟩
  letₛ f := ⟪B ↪ P₀⟫ using I via (fun t h => ((reals t).mp h).1) with jf
  haveₛ⟨l,jl⟩ := test.count
  letₛ g := ⟪l ∘ f⟫ via jf, jl with fg, ge
  have jg : M.IsSetInjectionFromTo I g B Ω := ⟨fg, fun x₁ x₂ z hx₁ hx₂ => by
    chaseₛ⟩
  haveₛ⟨E',fe,onto⟩ := countable_surjection_zf_l Z ⟨g,jg⟩ ⟨v 13,hx⟩
  have succ : M.SuccessorOf (v 7) i := vi ▸ old.machine.queue.stage
  haveₛ⟨E,enum,first,tail⟩ := ce_prefix_l Z hw old.machine.queue.frame.index hx fe onto
  haveₛ⟨D,F,runFn,start,rows,steps⟩ := ab_measured_hull_run_l hZFC test hw hωP zero' target rank reg
    model rankY regular measure source reals enum (params 7) ⟨v 13,first i succ.predecessor_mem,root⟩
  have onto : M.IsSetSurjectiveOnto I E Ω B := fun t ht => (tail t ht).elim fun i hi => ⟨i,hi.1,hi.2.2⟩
  haveₛ⟨C,cC⟩ := source 0
  haveₛ⟨V',vV⟩ := source 1
  haveₛ⟨W',wW⟩ := source 2
  have finish := ab_measured_real_limit_l hZFC test hw hωP
    (C := ⟨C,by chaseₛ [test.map.1.1]⟩)
    (Y := ⟨V',by chaseₛ [test.map.1.1]⟩)
    (W₀ := ⟨W',by chaseₛ [test.map.1.1]⟩)
    cC vV wW target rank reg model rankY regular measure lim limit reals enum onto runFn rows steps
  exact_pack ⟨x,U,Y,d,a,X,T,b,V,W,j,target,rank,src,cert,xt,
    w,A₁,μ₁,o₁,ξ,p,Q,G,U₁,imageU,wΩ,px,binary₁,fn,zero,initial,K,o,empty,originalFirst,image,
    T₀,β,V₀,d₀,S₀,P₀,c₀,R₀,π₀,z,test,γ,ℓ,height,lim,γℓ,
    y,yi,eω,ea,U₂,trace,tc,finite,bad',number',no,i,p₀,F,r,s,v,zero',start,ps,vr,
    ev₀,ev₁,ev₂,ev₃,ev₄,ev₅,ev₆,C,V',W',finish⟩

end YesMetaZFC.SetTheory.LargeCardinal
