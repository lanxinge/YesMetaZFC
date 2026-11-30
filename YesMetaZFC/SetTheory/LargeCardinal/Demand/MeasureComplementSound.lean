import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementTree

/-! # 原集中完备塔排斥实际互补枝 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Rq_follow_row_d / rq_follow_row_m (ω P Q T U_t N e J x f n g) in M :=
  ⟪∃ t i U a, Rq_ready_d(ω,P,Q,T,U_t,e,ω,x,t,n,U,i) ∧ t ⊆ N ∧
    rd_entry0_sat_l(n,U,N) ∧ rd_entry0_sat_l(i,a,f) ∧ Rq_label_value_d(J,U,g,a)⟫

/-- 沿任意原集中完备塔，完整标签图给出整条实际下降代表列。 -/
theorem Rq_checks_d.not_measured_l (CM : M.Models ZFC)
    {ω P Q T U_t e θ C J Λ L x f : M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L)
    (ef : M.IsSetFunctionFromTo I e L ω) (ff : Fn0_d ω Λ f)
    (pool : Rq_measure_pool_d ω P U_t) (charts : Rq_pool_quotients_d Z ω P θ U_t C J)
    (checks : Rq_checks_d ω P Q T U_t e θ J ω x f) :
    ¬ Td_measured_projection_d ω P Q T U_t x := by
  intro h
  let kp := ZF.modelsKP Z
  have ow := hw.isOrdinal kp
  obtain ⟨K,_,nodes,path⟩ := rq_candidates_l Z hw words (P := P) (Q := Q) (D := T) (x := x)
  obtain ⟨N,fn,nb,complete⟩ := (rq_measured_candidates_l path).mp h
  have cand := (path N fn).mp nb
  have tower := cand.tower_l Z pool fn
  let nf := fn0_function_l kp fn
  let ρ : Env M 10 := ⟨fun i => [f,x,J,e,N,U_t,T,Q,P,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 10 := {code := closedₛ (rq_follow_row_m (.bound 11) (.bound 10) (.bound 9)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n g : φ.denote ρ n g ↔ Rq_follow_row_d ω P Q T U_t N e J x f n g := readₛ rq_follow_row_sat_l Z.1 ..
  obtain ⟨S,F,fg,law⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    obtain ⟨m,s,mw⟩ := hw.1.2 n nw
    obtain ⟨t,tf,cut,_⟩ := ds_prefix_l I Z hw nf mw
    have tl := (words t).mpr ⟨m,mw,tf⟩
    have tn := (ds_restrict_iff_l I tf nf.1).mp cut
    have tc := ((nodes t).mp (nb t tl tn)).2
    obtain ⟨i,iw,ti⟩ := ef.2.2 t tl
    obtain ⟨U,u_t,nU⟩ := fn.2.1 n nw
    have nU' := (cut.2 n U).mpr ⟨s.predecessor_mem,nU⟩
    have ready : Rq_ready_d ω P Q T U_t e ω x t n U i :=
      ⟨iw,ti,m,mw,s,fn0_of_function_l kp tf,nU',tc⟩
    obtain ⟨a,_,ia⟩ := ff.2.1 i iw
    obtain ⟨c,X,G,δ,q,uc,code,aδ⟩ := checks.1 t n U i ready a ia
    obtain ⟨d,Y,H,γ,r,ud,code',_,_,quot⟩ := charts.at_l Z u_t cand nU nf.1.2
    have eq := (fn0_function_l kp charts.function).1.2 U c d uc ud
    subst c
    have eδ := (code.unique_l code').2.2.1
    have ar : M.mem a γ := eδ ▸ aδ
    obtain ⟨g,_,ga⟩ := quot.onto a ar
    exact ⟨g,(sat n g).mpr ⟨t,i,U,a,ready,tn,nU,ia,(rq_label_value_l Z charts.function ud code').mpr ga⟩⟩)
  have row {n g} (ng : Rd_entry_d n g F) := (sat n g).mp (law n g ng)
  refine (Rq_desc_reps_d.not_complete_l Z CM
    (show Rq_desc_reps_d ω P θ N S F from ⟨fn0_of_function_l kp fg,?_,?_⟩) hw tower) complete
  · intro n g ng
    obtain ⟨t,i,U,a,ready,tn,nU,ia,ga⟩ := row ng
    obtain ⟨c,X,G,δ,q,uc,code,xx,_,quot⟩ := charts.at_l Z (fn.bound_l nU).2 cand nU nf.1.2
    have gq := (rq_label_value_l Z charts.function uc code).mp ga
    exact ⟨X,xx,fn0_of_function_l kp ((quot.space g).mp (quot.function.input_mem_of_pairMember gq))⟩
  · intro n m g g' s ng mg
    obtain ⟨t,i,U,a,ready,tn,nU,ia,ga⟩ := row ng
    obtain ⟨t',j,V,b,ready',tn',mV,jb,gb⟩ := row mg
    have ⟨_,_,l,lw,s₁,ft,_,_⟩ := ready
    have ⟨_,_,k,kw,s₂,ft',_,_⟩ := ready'
    have lm : M.MemberSubset l m := fun a al => by
      rcases (s₁ a).mp al with an | eq
      · exact (s a).mpr (.inl an)
      · exact (Z.1.eq_of_same_members a n eq).symm ▸ s.predecessor_mem
    have lk : M.MemberSubset l k := fun a al => (s₂ a).mpr (.inl (lm a al))
    have tf := fn0_function_l kp ft
    have tf' := fn0_function_l kp ft'
    have tt := ds_prefix_mono_l I tf tf'.1 ((ds_restrict_iff_l I tf nf.1).mpr tn)
      ((ds_restrict_iff_l I tf' nf.1).mpr tn') lk
    have ab := checks.2 t t' n m U V i j ready ready' s tt a b ia jb
    obtain ⟨c,X,G,δ,q,uc,code,xx,u,h⟩ := charts.at_l Z (fn.bound_l nU).2 cand nU nf.1.2
    obtain ⟨d,Y,H,γ,r,vd,code',yy,v,h'⟩ := charts.at_l Z (fn.bound_l mV).2 cand mV nf.1.2
    have gq := (rq_label_value_l Z charts.function uc code).mp ga
    have gr := (rq_label_value_l Z charts.function vd code').mp gb
    obtain ⟨B,bV,lower⟩ := (rq_chart_step_l Z cand.2 charts.function uc vd code code' nU mV xx yy
      u.1 v.1 h h' gq gr (fun a an => (s a).mpr (.inl an))).mp ab
    exact ⟨V,B,mV,bV,lower⟩

end YesMetaZFC.SetTheory.LargeCardinal
