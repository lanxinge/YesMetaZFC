import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 第一主码的有界截面

将原生查询的默认值、公式、位置与赋值列一起命名。这样原生公式即使使用
内部非标准有限多参数，也能由同一个低序数名字及其规范取值回放。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 先取出查询的四个实参，再核验原生真值。编译所得查询只使用有限低序数和默认值。 -/
theorem Ra_r1_gen_d.recode_l (Z : M.Models ZF) {ω A α e Y R ρ u v a i s n F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ Y) (uY : M.mem u Y)
    (gen : Ra_r1_gen_d (ZF.modelsKP Z) ω e Y ρ u) (vY : M.mem v Y)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (iw : M.mem i ω) (sY : M.mem s Y) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ b m G l j d S, Ss1_formula_d I ω b m G l ∧ M.mem j ω ∧ M.mem d ω ∧
      M.IsSetFunctionFromTo I S d ρ ∧ ∀ x, M.mem x Y →
        (Ssk_wit_d I ω e Y u b j S x ↔ Ssk_wit_d I ω e Y v a i s x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let tr := ja_value_trans_l K hY
  let cl := (ja_value_closed_l K oa hY).1
  have ωρ := ra_limit_omega_l Z hw lim
  have iY := low i (ωρ i iw)
  have aY := rd_sformula_mem_l Z hw cl (fun j jw => low j (ωρ j jw)) ha.1
  let v₀ : Fin 4 → N.Domain := fun j => [⟨v,vY⟩,⟨a,aY⟩,⟨i,iY⟩,⟨s,sY⟩].get j
  let p : Fin 4 → M.Domain := fun j => (v₀ j).val
  obtain_dep ⟨w,wY,tuple⟩ := rt_tuple_closed_l k cl p (fun j => (v₀ j).property)
  obtain_dep ⟨γ,L,og,hL⟩ := ja_order_rep_l Z oa hY
  obtain_dep ⟨P,pY,fin,small,val⟩ := gen.name_l Z hw oa hY hs og hL lim low uY wY
  let slots (j : Fin 4) : Term 20 := .bound ⟨12+j.succ.val,by omega⟩
  let q := rt_tuple0_m slots (.bound 12)
  let c : Formula 1 20 := pr_nv_eval_m (fun j => .bound ⟨j.val,by omega⟩) (.bound 12) (.bound 19) (.bound 18)
  let a₀ : Formula 1 20 := .conj (pr_base_m q) c
  let arg : Fin 5 → Term 20 := Fin.cases (.bound 17) slots
  have ar j : (arg j).freeSupport = [] := Fin.cases rfl (fun _ => rfl) j
  have dq : q.IsDelta0 := rt_tuple0_delta_l ..
  have da : Pr_delta_d a₀ := .conj (.pure dq) (pr_nv_eval_delta_l ..)
  have ca : a₀.FreeClosed := ⟨pr_base_closed_l _ (rt_tuple0_closed_l _ _ (fun _ => rfl) rfl),
    pr_nv_eval_closed_l _ _ _ _ (fun _ => rfl) rfl rfl rfl⟩
  obtain_dep ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l da ca (pr_swt_sigma1_l.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg ar pr_swt_m).mpr pr_swt_closed_l)
  let φ : Formula 1 3 := rt_exists_m 5 (rt_exists_m 12 ψ)
  have hφ : Pr_sigma1_d φ := (hψ.rt_exists_l (n := 12)).rt_exists_l (n := 5)
  have cφ : φ.FreeClosed := (rt_exists_closed_l _).mpr ((rt_exists_closed_l _).mpr cψ)
  have test (x : N.Domain) :
      Formula.satisfies (⟨fun j => [x,⟨P,pY⟩,⟨u,uY⟩].get j,fun _ => ⟨u,uY⟩⟩ : Env N 3) φ ↔
        Ssk_wit_d I ω e Y v a i s x.val := by
    let η : Env N 3 := ⟨fun j => [x,⟨P,pY⟩,⟨u,uY⟩].get j,fun _ => ⟨u,uY⟩⟩
    let ξ (d : Fin 5 → N.Domain) := rt_push_d η 5 d
    let σ (d : Fin 5 → N.Domain) (l : Fin 12 → N.Domain) := rt_push_d (ξ d) 12 l
    let η' : Env N 5 := ⟨Fin.cases x v₀,fun _ => ⟨u,uY⟩⟩
    have row (d : Fin 5 → N.Domain) (l : Fin 12 → N.Domain) :
        Formula.satisfies (σ d l) ψ ↔
          (Rt_tuple_d (fun j => (d j.succ).val) (d 0).val ∧
            Formula.satisfies (σ d l) c) ∧
          Formula.satisfies (⟨Fin.cases x (fun j => d j.succ),fun _ => ⟨u,uY⟩⟩ : Env N 5) pr_swt_m := by
      have args j : (slots j).eval (σ d l) = d j.succ :=
        (rt_push_old_l (ξ d) l (j.succ.castAdd 3)).trans (rt_push_new_l η d j.succ)
      refine (read (σ d l)).trans ?_
      change (Formula.satisfies (σ d l) (.conj (pr_base_m q) c) ∧ _) ↔ _
      rw [Formula.satisfies_conj_iff,pr_base_sat_l I k hs tr _ _ dq]
      refine and_congr (and_congr_left fun _ => ?_) ?_
      · dsimp only [q]
        simp only [rt_tuple0_sat_l Z.1,pr_eval_l,args]
        rfl
      · refine (Formula.satisfies_bind_closed_l ⟨pr_swt_m,pr_swt_closed_l⟩ _ (.bound 19) arg).trans ?_
        apply Formula.closed_env_l _ pr_swt_closed_l
        funext j
        exact Fin.cases rfl args j
    have lookup (d : Fin 5 → N.Domain) :
        (∃ l, Formula.satisfies (σ d l) c) ↔ Ra_nv_val_d k A Y L u P (d 0).val :=
      pr_nv_eval_read_l Z oa hY og hL hs (ξ d) (.bound 0) (.bound 7) (.bound 6)
    have truth := pr_swt_read_l Z hw oa hY hs (fun _ _ => Iff.rfl) η' ha iw
    change Formula.satisfies η φ ↔ _
    simp only [φ,rt_exists_sat_l]
    constructor
    · rintro ⟨d,l,h⟩
      obtain ⟨⟨t,cert⟩,h⟩ := (row d l).mp h
      have eq := ((lookup d).mp ⟨l,cert⟩).unique_l Z hw (ra_order_coherence_l K og hL).2.1 val
      have ht := rt_tuple_inj_l (eq ▸ t : Rt_tuple_d (fun j => (d j.succ).val) w) tuple
      apply truth.mp
      refine (Formula.closed_env_l _ pr_swt_closed_l (funext (Fin.cases rfl ?_))).mp h
      exact fun j => Subtype.ext (congrFun ht j)
    · intro h
      let d : Fin 5 → N.Domain := Fin.cases ⟨w,wY⟩ v₀
      obtain_dep ⟨l,cert⟩ := (lookup d).mpr val
      exact ⟨d,l,(row d l).mpr ⟨⟨tuple,cert⟩,truth.mpr h⟩⟩
  -- 将有限支持写成一列，再添上一个界，供编译器恢复整个支持集合。
  obtain_dep ⟨d,dw,len⟩ := fin
  obtain_dep ⟨m,S,mw,_,fs⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) dw len
  have un : M.IsUnionOf ρ ρ := fun x => ⟨lim.2.2 x,fun ⟨b,br,xb⟩ => lim.1.transitive b br x xb⟩
  obtain_dep ⟨t,tr',cap⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 ⟨d,dw,len⟩ small
  obtain_dep ⟨b,n,G,l,j,d,form,jw,dw,md,run⟩ := pr_s1_finite_value_l I Z hw mw hφ cφ
  obtain_dep ⟨T,fT,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem mw) md (fs.1.1.mono_target_l I small) tr'
  exact ⟨b,n,G,l,j,d,T,form,jw,dw,fT,fun x xY =>
    (run fs.1.1 fs.2 cap (fT.mono_target_l I low) app hs tr uY pY ⟨x,xY⟩).trans (test ⟨x,xY⟩)⟩

/-- 投影界内的任意 Σ₁ 子集都是同一张主码上的一列，截取只涉及一个序数界。 -/
theorem Ra_mc_d.bounded_section_l (Z : M.Models ZF) {ω A α e Y R ρ u Q ξ D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ Y) (uY : M.mem u Y)
    (gen : Ra_r1_gen_d (ZF.modelsKP Z) ω e Y ρ u) (code : Ra_mc_d (ZF.modelsKP Z) ω e Y ρ u Q)
    (sub : M.MemberSubset ξ ρ) (hD : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω e Y ξ D) :
    ∃ j s t n, M.mem j ω ∧ M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n ρ ∧
      KPair_d M t j s ∧ ∀ x, M.mem x D ↔ M.mem x ξ ∧ Rd_entry_d x t Q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨a,l,F,r,n,s,v,i,ha,nw,fs,vY,iw,cut⟩ := hD
  have sY := rd_finite_seq_mem_l Z hw (ja_value_closed_l (ZF.models_kpi_l Z) oa hY).1 vY nw fs
  obtain_dep ⟨b,m,G,l,i,n,S,hb,iw,nw,fS,read⟩ := gen.recode_l Z hw oa hY hs lim low uY vY ha iw sY
  obtain_dep ⟨z,num⟩ := sc_num_exists_l I Z hw hb.1
  have zw := sc_num_natural_l I Z hw num
  obtain_dep ⟨j,idx⟩ := oc_pair_exists_l I Z ((hw.isOrdinal k).mem zw) ((hw.isOrdinal k).mem iw)
  obtain_dep ⟨t,kt⟩ := I.total j S
  exact ⟨j,S,t,n,oc_pair_natural_l I Z hw zw iw idx,nw,fS,kt,fun x =>
    (cut x).trans (and_congr_right fun hx => (read x (low x (sub x hx))).symm.trans
      ((code.section_l Z hw kt nw fS iw idx num hb).trans (and_iff_right (sub x hx))).symm)⟩

/-- 在低层构造装下整段查询的实际乘积。主码在这个乘积上的迹经一次取纤维恢复原子集。 -/
theorem Ra_mc_d.bounded_trace_l (Z : M.Models ZF) {ω A α e Y R ρ u Q B ξ D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ Y) (uY : M.mem u Y)
    (gen : Ra_r1_gen_d (ZF.modelsKP Z) ω e Y ρ u) (code : Ra_mc_d (ZF.modelsKP Z) ω e Y ρ u Q)
    (cl : Rd_closed_d B) (base : M.MemberSubset ρ B) (lt : M.mem ξ ρ)
    (hD : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω e Y ξ D) :
    ∃ W t T, M.mem W B ∧ M.mem t B ∧ Rd_fun_d .pair t t t T ∧ Rd_fun_d .prod ξ T ξ W ∧
      ∀ V, Ra_cut_d Q W V → Rd_fiber_d V t D := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨j,s,t,n,jw,nw,fn,kt,read⟩ :=
    code.bounded_section_l Z hw oa hY hs lim low uY gen (lim.1.transitive ξ lt) hD
  have jB := base j (ra_limit_omega_l Z hw lim j jw)
  have ξB := base ξ lt
  have sB := rd_finite_seq_mem_l Z hw cl ξB nw (fn.mono_target_l I base)
  have tB := cl .opair j s j jB sB jB t (rd_opair_value_l Z.1 kt)
  obtain_dep ⟨T,tT,single⟩ := cl.exists_l k .pair tB tB tB
  have tag y : M.mem y T ↔ y = t := (single y).trans ⟨fun h => h.elim id id,Or.inl⟩
  obtain_dep ⟨W,wB,box⟩ := cl.exists_l k .prod ξB tT ξB
  refine ⟨W,t,T,wB,tB,single,box,fun V cut x => (read x).trans ⟨?_,?_⟩⟩
  · rintro ⟨xξ,q,kq,qQ⟩
    exact ⟨q,kq,(ra_cut_iff_l.mp cut q).mpr ⟨(box q).mpr ⟨x,t,xξ,(tag t).mpr rfl,kq⟩,qQ⟩⟩
  · rintro ⟨q,kq,qV⟩
    obtain ⟨qW,qQ⟩ := ra_cut_iff_l.mp cut q |>.mp qV
    obtain_dep ⟨y,z,yξ,zT,ky⟩ := (box q).mp qW
    have eq := (kpair_injective_l M ky kq).1
    exact ⟨eq ▸ yξ,q,kq,qQ⟩

end YesMetaZFC.SetTheory.InnerModel
