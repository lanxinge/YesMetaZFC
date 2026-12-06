import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredMachine

/-! # 整个测度吸收列的高层返回像 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Ab_high_image_d / ab_high_image_m (F i D) in M using I :=
  ⟪∃ p r s, esp_entry(i,p,F) ∧ eb_pair(p,r,s) ∧
    (∃ a : 6, rt_tuple_sat_l(a,s) ∧ Formula.satisfies_isRange_iff(D,a[3]))⟫

private set_predicate Ab_image_order_d / ab_image_order_m (H i) in M :=
  ⟪∀ j ∈ i, ∀ C D, esp_entry(j,C,H) → esp_entry(i,D,H) → C ⊆ D⟫

private set_predicate Ab_measured_history_d / ab_measured_history_m (F i t) in M using I :=
  ⟪∃ p r s, esp_entry(i,p,F) ∧ eb_pair(p,r,s) ∧ ab_history_sat_l(r,t)⟫

/-- 从同一测度运行提取原历史。相邻保持来自每一实际低层机器边。 -/
theorem ab_measured_history_l {ω cV V W cU U κ μ F E C : M.Domain}
    (hw : M.IsOmega ω) (seq : M.IsSequenceOfLength I F ω)
    (enum : M.IsSetFunctionFromTo I E ω C)
    (rows : ∀ i p, Rd_entry_d i p F → ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x p)
    (steps : ∀ i j p q x, M.SuccessorOf j i → Rd_entry_d i p F → Rd_entry_d j q F →
      Rd_entry_d j x E → Ab_measured_step_d Z ω p q x) :
    ∃ D H, Wi_history_d Z ω cV V W ω D H ∧
      ∀ i p r s (v : Fin 26 → M.Domain), Rd_entry_d i p F → KPair_d M p r s → Rt_tuple_d v r →
        Wi_at_d H i (v 22) (v 23) (v 24) (v 25) := by
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => ω⟩
  let φ : BinarySchema 1 := { code := closedₛ ab_measured_history_m (.bound 2) (.bound 1) .newest }
  have sat i t : φ.denote ρ i t ↔ Ab_measured_history_d F i t :=
    readₛ ab_measured_history_sat_l Z.1 ..
  have total i (hi : M.mem i ω) : ∃ t, φ.denote ρ i t := by
    obtain ⟨p,ip⟩ := (seq.2.2 i).mp hi
    obtain ⟨_,_,r,s,ps,v,vr,_,_⟩ := rows i p ip
    obtain ⟨t,quad⟩ := rd_quad_exists_l (ZF.modelsKP Z) (v 22) (v 23) (v 24) (v 25)
    exact ⟨t,(sat i t).mpr ⟨p,r,s,ip,ps,v,vr.1,quad⟩⟩
  have unique i (_ : M.mem i ω) t u (ht : φ.denote ρ i t) (hu : φ.denote ρ i u) : t = u := by
    obtain ⟨p,r,s,ip,ps,rt⟩ := (sat i t).mp ht
    obtain ⟨q,r',s',iq,qs,ru⟩ := (sat i u).mp hu
    have eq := seq.2.1.2 i q p iq ip
    subst q
    obtain ⟨eq,_⟩ := kpair_injective_l M ps qs
    subst r'
    exact rt.unique_l Z.1 ru
  obtain ⟨D,ran⟩ := ZF.exists_functionalImageOn Z φ ρ ω total unique
  obtain ⟨H,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unique
    (fun i t hi ht => (ran t).mpr ⟨i,hi,ht⟩)
  have hf := fn0_of_function_l (ZF.modelsKP Z) fn
  have read i t (it : Rd_entry_d i t H) := (sat i t).mp ((graph i t).mp it).2
  refine ⟨D,H,⟨hf,?_,wi_chain_past_l Z hw hf ?_ ?_⟩,?_⟩
  · intro i t it
    obtain ⟨p,r,s,ip,ps,v,vr,quad⟩ := read i t it
    obtain ⟨_,_,r',s',ps',w,⟨wr,frame,wi,_⟩,_,_⟩ := rows i p ip
    obtain ⟨eq,_⟩ := kpair_injective_l M ps ps'
    subst r'
    have eq : w = v := rt_tuple_inj_l wr vr
    subst w
    exact ⟨v 7,v 22,v 23,v 24,v 25,wi ▸ frame.queue.stage,quad,frame.history⟩
  · intro i t it
    obtain ⟨_,_,_,_,_,v,_,quad⟩ := read i t it
    exact ⟨v 22,v 23,v 24,v 25,quad⟩
  · intro i j T Q G P T' Q' G' P' ij h₀ h₁
    obtain ⟨t,it,quad⟩ := h₀
    obtain ⟨u,ju,quad'⟩ := h₁
    obtain ⟨p,r,s,ip,ps,v,vr,rt⟩ := read i t it
    obtain ⟨q,r',s',jq,qs,w,wr,ru⟩ := read j u ju
    obtain ⟨rfl,rfl,rfl,rfl⟩ := quad.unique_l rt
    obtain ⟨rfl,rfl,rfl,rfl⟩ := quad'.unique_l ru
    obtain ⟨x,_,jx⟩ := enum.2.2 j (fn.input_mem_of_pairMember ju)
    obtain ⟨r₁,s₁,r₂,s₂,_,_,_,ps',qs',a,b,_,_,ar,br,move,_⟩ := steps i j p q x ij ip jq jx
    obtain ⟨eq,_⟩ := kpair_injective_l M ps ps'
    obtain ⟨eq',_⟩ := kpair_injective_l M qs qs'
    subst r₁ r₂
    have ea : a = v := rt_tuple_inj_l ar vr
    have eb : b = w := rt_tuple_inj_l br wr
    subst a b
    exact move.2.2.1
  · intro i p r s v ip ps vr
    obtain ⟨t,quad⟩ := rd_quad_exists_l (ZF.modelsKP Z) (v 22) (v 23) (v 24) (v 25)
    exact ⟨t,(graph i t).mpr ⟨(seq.2.2 i).mpr ⟨p,ip⟩,(sat i t).mpr ⟨p,r,s,ip,ps,v,vr,quad⟩⟩,quad⟩

/-- 从实际测度运行取出整张高层返回像表。相容性沿背景内部归纳
从每个实际后继推广到任意两个轮次。 -/
theorem ab_high_images_l {ω cV V W cU U κ μ F E C : M.Domain} (hw : M.IsOmega ω)
    (seq : M.IsSequenceOfLength I F ω) (enum : M.IsSetFunctionFromTo I E ω C)
    (rows : ∀ i p, Rd_entry_d i p F → ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x p)
    (steps : ∀ i j p q x, M.SuccessorOf j i → Rd_entry_d i p F → Rd_entry_d j q F →
      Rd_entry_d j x E → Ab_measured_step_d Z ω p q x) :
    ∃ H, M.IsSequenceOfLength I H ω ∧
      (∀ i D, Rd_entry_d i D H ↔ M.mem i ω ∧ Ab_high_image_d Z F i D) ∧
      ∀ i j A B, M.mem i j → Rd_entry_d i A H → Rd_entry_d j B H → M.MemberSubset A B := by
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => ω⟩
  let φ : BinarySchema 1 := { code := closedₛ ab_high_image_m (.bound 2) (.bound 1) .newest }
  have sat i D : φ.denote ρ i D ↔ Ab_high_image_d Z F i D := readₛ ab_high_image_sat_l Z Z.1 ..
  have total i (hi : M.mem i ω) : ∃ D, φ.denote ρ i D := by
    obtain ⟨p,ip⟩ := (seq.2.2 i).mp hi
    obtain ⟨_,_,r,s,ps,v,_,a,as,_,_,em,_⟩ := rows i p ip
    obtain ⟨D,ds⟩ := ZF.exists_range_of_setFunction Z I em.1.1.1 em.1.1.2.1
    exact ⟨D,(sat i D).mpr ⟨p,r,s,ip,ps,a,as,ds⟩⟩
  have unique i (_ : M.mem i ω) C D (hc : φ.denote ρ i C) (hd : φ.denote ρ i D) : C = D := by
    obtain ⟨p,r,s,ip,ps,a,as,rc⟩ := (sat i C).mp hc
    obtain ⟨q,r',s',iq,qs,b,bs,rd⟩ := (sat i D).mp hd
    have eq := seq.2.1.2 i q p iq ip
    subst q
    obtain ⟨_,eq⟩ := kpair_injective_l M ps qs
    subst s'
    have eq : a = b := rt_tuple_inj_l as bs
    subst b
    exact Z.1.eq_of_same_members C D (fun x => (rc x).trans (rd x).symm)
  obtain ⟨A,ra⟩ := ZF.exists_functionalImageOn Z φ ρ ω total unique
  obtain ⟨H,hH,hs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unique
    (fun i D hi hd => (ra D).mpr ⟨i,hi,hd⟩)
  have spec i D := (hs i D).trans (and_congr_right fun _ => sat i D)
  have advance {i j A B} (ij : M.SuccessorOf j i) (ia : Rd_entry_d i A H) (jb : Rd_entry_d j B H) :
      M.MemberSubset A B := by
    obtain ⟨p,r,s,ip,ps,a,as,ra⟩ := ((spec i A).mp ia).2
    obtain ⟨q,r',s',jq,qs,b,bs,rb⟩ := ((spec j B).mp jb).2
    obtain ⟨x,_,jx⟩ := enum.2.2 j (hH.input_mem_of_pairMember jb)
    obtain ⟨r₁,s₁,r₂,s₂,_,_,f,ps',qs',_,_,a',b',_,_,_,as',bs',_,comp,_⟩ := steps i j p q x ij ip jq jx
    obtain ⟨_,pEq⟩ := kpair_injective_l M ps ps'
    obtain ⟨_,qEq⟩ := kpair_injective_l M qs qs'
    subst s₁ s₂
    have ea : a = a' := rt_tuple_inj_l as as'
    have eb : b = b' := rt_tuple_inj_l bs bs'
    subst a' b'
    intro y hy
    obtain ⟨x,xy⟩ := (ra y).mp hy
    obtain ⟨z,_,zy⟩ := (comp.2 x y).mp xy
    exact (rb y).mpr ⟨z,zy⟩
  refine ⟨H,⟨hw.isOrdinal (ZF.modelsKP Z),hH.1,hH.2.1⟩,spec,?_⟩
  let η : Env M 2 := ⟨Fin.cases H (fun _ => ω),fun _ => ω⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ .imp (.mem .newest (.bound 2)) (ab_image_order_m (.bound 1) .newest) }
  have read j : ψ.denote η j ↔ M.mem j ω → Ab_image_order_d H j := by
    simp only [ψ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,ab_image_order_sat_l Z.1]
    rfl
  have all j : ψ.denote η j := by
    apply ZF.mem_ind_l M Z I ψ η ?_ j
    intro j ih
    apply (read j).mpr
    intro jw i ij A B ia jb
    rcases omega_cases_l (ZF.modelsKP Z) hw jw with empty | ⟨k,kw,jk⟩
    · exact (empty i ij).elim
    · rcases (jk i).mp ij with ik | eq
      · obtain ⟨C,ki⟩ := (hH.2.1 k).mp kw
        exact fun y hy => advance jk ki jb y ((read k).mp (ih k jk.predecessor_mem) kw i ik A C ia ki y hy)
      · have eq := Z.1.eq_of_same_members i k eq
        subst i
        exact advance jk ia jb
  intro i j A B ij ia jb
  exact (read j).mp (all j) (hH.input_mem_of_pairMember jb) i ij A B ia jb

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 高层直接极限限制为同一运行的指定低层极限。各阶段的比较只读取
同一个测度记录中的原帧和高层返回图。 -/
theorem ab_measured_limit_l
    {ω cV V W κ cU U S α μ F E C T Q G P d N R L η : M.Domain}
    (hw : M.IsOmega ω) (mv : Smem_d I cV V W) (rankV : V_d I κ V)
    (mt : Smem_d I cU U S) (rankU : V_d I α U)
    (regU : M.IsRegularCardinal I α) (regκ : M.IsRegularCardinal I κ)
    (measure : Nm_measure_d κ μ)
    (seq : M.IsSequenceOfLength I F ω) (enum : M.IsSetFunctionFromTo I E ω C)
    (rows : ∀ i p, Rd_entry_d i p F → ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x p)
    (steps : ∀ i j p q x, M.SuccessorOf j i → Rd_entry_d i p F → Rd_entry_d j q F →
      Rd_entry_d j x E → Ab_measured_step_d Z ω p q x)
    (history : Wi_state_d I ω ω T Q G cV V W P) (cone : It_cone_d I ω ω Q G d N R L)
    (mn : Smem_d I d N R) (nt : M.TransitiveSet N) (ret : Smap_d I ω d cV N V η)
    (law : ∀ i p r s (v : Fin 26 → M.Domain), Rd_entry_d i p F → KPair_d M p r s → Rt_tuple_d v r →
      ∃ l, Rd_entry_d i l L ∧ It_comp_d l η (v 3)) :
    ∃ c Y S τ, ∃ m : Smem_d I c Y S, M.TransitiveSet Y ∧ M.mem N Y ∧
      Smap_d I ω c cU Y U τ ∧ M.IsRestrictionOf I η τ N ∧ Rd_entry_d N V τ ∧
    ∃ k u : (smdl_structure_l I (R := S) m.1.2.1).Domain,
      Rd_entry_d k.val κ τ ∧ Rd_entry_d u.val μ τ ∧ Vr_d Y k.val N ∧ Nm_measure_d k u := by
  let kp := ZF.modelsKP Z
  have ut := v_transitive_l I rankU
  obtain ⟨H,hH,hs,mono⟩ := ab_high_images_l Z hw seq enum rows steps
  have state i A (ia : Rd_entry_d i A H) :
      ∃ p r s, ∃ v : Fin 26 → M.Domain, ∃ a : Fin 6 → M.Domain,
        Rd_entry_d i p F ∧ KPair_d M p r s ∧ Rt_tuple_d v r ∧
        Ab_machine_d Z ω cV V W v ∧ Rt_tuple_d a s ∧
        Smem_d I (a 0) (a 1) (a 2) ∧ M.TransitiveSet (a 1) ∧
        Smap_d I ω (a 0) cU (a 1) U (a 3) ∧ M.IsRangeOf I A (a 3) ∧
        Rd_entry_d (a 4) κ (a 3) ∧ Rd_entry_d (a 5) μ (a 3) ∧
        Rd_entry_d (v 1) V (a 3) ∧ M.IsRestrictionOf I (v 3) (a 3) (v 1) := by
    obtain ⟨p,r,s,ip,ps,a,as,ra⟩ := ((hs i A).mp ia).2
    obtain ⟨_,_,r',s',ps',v,⟨vr,old,_,_⟩,b,bs,mB,tB,em,bk,bu,vV,cut⟩ := rows i p ip
    obtain ⟨er,es⟩ := kpair_injective_l M ps ps'
    subst r' s'
    have eq : b = a := rt_tuple_inj_l bs as
    subst b
    exact ⟨p,r,s,v,a,ip,ps,vr,old,as,mB,tB,em,ra,bk,bu,vV,cut⟩
  have present i A (ia : Rd_entry_d i A H) : ∃ c t, Nm_range_model_d Z ω cU U A c t := by
    obtain ⟨_,_,_,_,a,_,_,_,_,_,m,trans,em,ra,_⟩ := state i A ia
    exact ⟨a 0,a 3,a 1,a 2,m,trans,em,ra⟩
  have nested i j A B (ij : Rd_entry_d i j T) (ia : Rd_entry_d i A H) (jb : Rd_entry_d j B H) :
      M.MemberSubset A B := by
    rcases history.diagram.order.forward i j ij with eq | ij'
    · subst j
      exact fun y hy => hH.2.1.2 i A B ia jb ▸ hy
    · exact mono i j A B ij' ia jb
  have branch := history.branch_l Z
  obtain ⟨Q₁,G₁,P₁,diagram,back,read⟩ := nm_range_diagram_l Z hw history.diagram.order branch mt hH present nested
  have paired i (hi : M.mem i ω) :
      ∃ A B p r s, ∃ v : Fin 26 → M.Domain, ∃ a : Fin 6 → M.Domain,
        Rd_entry_d i A H ∧ Rd_entry_d i p F ∧ KPair_d M p r s ∧ Rt_tuple_d v r ∧
        Ab_machine_d Z ω cV V W v ∧ Rd_entry_d i (a 0) Q₁ ∧ Rd_entry_d i (a 3) P₁ ∧
        Smem_d I (a 0) (a 1) (a 2) ∧ M.TransitiveSet (a 1) ∧ Smap_d I ω (a 0) cU (a 1) U (a 3) ∧
        M.IsRangeOf I A (a 3) ∧ Rd_entry_d (a 4) κ (a 3) ∧ Rd_entry_d (a 5) μ (a 3) ∧
        Rd_entry_d (v 1) V (a 3) ∧ M.IsRestrictionOf I (v 3) (a 3) (v 1) ∧
        Rd_entry_d i B L ∧ It_comp_d B η (v 3) := by
    obtain ⟨A,ia⟩ := (hH.2.2 i).mp hi
    obtain ⟨p,r,s,v,a,ip,ps,vr,frame,_,ma,at₀,ea,ra,kκ,uμ,xV,cut⟩ := state i A ia
    obtain ⟨c,ic⟩ := (diagram.model_domain i).mp hi
    obtain ⟨t,it⟩ := (back.domain i).mp hi
    obtain ⟨Y,S,mY,yt,et,rt⟩ := read i A c t ia ic it
    obtain ⟨eq,eτ⟩ := nm_range_return_unique_l Z hw mY ma mt yt at₀ et ea rt ra
    subst Y t
    have eq := (smem_unique_l I Z.1 mY ma).1
    subst c
    obtain ⟨l,il,square⟩ := law i p r s v ip ps vr
    exact ⟨A,l,p,r,s,v,a,ia,ip,ps,vr,frame,ic,it,ma,at₀,ea,ra,kκ,uμ,xV,cut,il,square⟩
  obtain ⟨o,o₀,ho⟩ := hw.1.1
  obtain ⟨_,_,_,_,_,v,a,_,_,_,_,frame,oq,or₀,ma,at₀,ea,_,kκ,uμ,xV,_,_,_⟩ := paired o ho
  have wY := at₀ (v 1) (ea.1.1.input_mem_of_pairMember xV) ω frame.queue.frame.inside.1
  have wU := ea.1.1.output_mem_of_pairMember (ea.omega_l I Z hw at₀ ut ma mt wY)
  obtain ⟨_,S',full⟩ := ic_regular_model_l hZFC hw
    (ZF.v_ordinal_height_l Z rankU (hw.isOrdinal kp) wU) regU rankU
  obtain ⟨_,mt'⟩ := full.source.code
  obtain ⟨_,eS⟩ := smem_unique_l I Z.1 mt' mt
  subst S'
  obtain ⟨_,up⟩ := full.source.pull_l Z at₀ wY ma mt ea wY (hw.isOrdinal kp) (fun _ h => h)
  let k : (smdl_structure_l I (R := a 2) ma.1.2.1).Domain := ⟨a 4,ea.1.1.input_mem_of_pairMember kκ⟩
  let u : (smdl_structure_l I (R := a 2) ma.1.2.1).Domain := ⟨a 5,ea.1.1.input_mem_of_pairMember uμ⟩
  have κU := ea.1.1.output_mem_of_pairMember kκ
  have μU := ea.1.1.output_mem_of_pairMember uμ
  have nm : Nm_measure_d k u := (nm_measure_map_l Z hw at₀ ut ma mt ea (k := k) (u := u) kκ uμ).mpr
    (nm_target_measure_l hZFC mt rankU κU μU measure)
  obtain ⟨D,F',du,fu,vr,_⟩ := vr_source_l Z rankU regU.isLimitOrdinal
    (ZF.v_ordinal_height_l Z rankU regκ.isCardinal.1 κU) rankV
  have rk : Vr_d (a 1) k.val (v 1) :=
    (ea.hierarchy_l Z hw at₀ ut ma mt kκ xV).mpr ⟨D,F',du,fu,fun z _ => vr z⟩
  obtain ⟨c,Y,S',τ,m,yt,ny,em,cut,nV,_,_,_,k₁,u₁,kk,uu,vr,nm'⟩ :=
    ab_paired_limit_l Z hw diagram branch ho oq (it_source_mem_l Z ma up) mt mv mn nt cone ret back
      (fun i hi => by
        obtain ⟨_,l,_,_,_,v,a,_,_,_,_,frame,ic,it,ma,_,_,_,_,_,yv,cut,il,sq⟩ := paired i hi
        obtain ⟨id,fn,ids⟩ := fn0_identity_l kp (v 1)
        have bj : M.IsSetBijectionFromTo I id (v 1) (v 1) :=
          ⟨⟨fn0_function_l kp fn,fun x y z xz yz => ((ids x z).mp xz).2.trans ((ids y z).mp yz).2.symm⟩,
            fun x hx => ⟨x,hx,(ids x x).mpr ⟨hx,rfl⟩⟩⟩
        have read x y : Rd_entry_d x y (v 3) ↔ ∃ z, Rd_entry_d x z id ∧ Rd_entry_d z y (a 3) := by
          refine (cut.2 x y).trans ⟨?_,?_⟩
          · rintro ⟨hx,xy⟩
            exact ⟨x,(ids x x).mpr ⟨hx,rfl⟩,xy⟩
          · rintro ⟨z,xz,zy⟩
            obtain ⟨hx,rfl⟩ := (ids x z).mp xz
            exact ⟨hx,zy⟩
        exact ⟨v 1,v 1,a 0,a 1,a 2,l,v 3,a 3,id,ic,ma,il,it,yv,bj,sq,
          frame.queue.frame.returns.1.1.1.1,read⟩)
      ma at₀ k u rk nm or₀ xV kκ uμ
  exact ⟨c,Y,S',τ,m,yt,ny,em,cut,nV,k₁,u₁,kk,uu,vr,nm'⟩

/-- 同一运行生成低层历史与两个传递极限。高层返回图在低层载体上的
限制等式使用原低层极限的分解律。 -/
theorem ab_measured_run_limit_l
    {ω cV V W κ cU U S α μ F E C : M.Domain}
    (hw : M.IsOmega ω) (mv : Smem_d I cV V W) (rankV : V_d I κ V)
    (mt : Smem_d I cU U S) (rankU : V_d I α U)
    (regU : M.IsRegularCardinal I α) (regκ : M.IsRegularCardinal I κ)
    (measure : Nm_measure_d κ μ)
    (seq : M.IsSequenceOfLength I F ω) (enum : M.IsSetFunctionFromTo I E ω C)
    (rows : ∀ i p, Rd_entry_d i p F → ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x p)
    (steps : ∀ i j p q x, M.SuccessorOf j i → Rd_entry_d i p F → Rd_entry_d j q F →
      Rd_entry_d j x E → Ab_measured_step_d Z ω p q x) :
    ∃ T Q G P d N R L η, Wi_state_d I ω ω T Q G cV V W P ∧ It_cone_d I ω ω Q G d N R L ∧
      Smem_d I d N R ∧ M.TransitiveSet N ∧ Smap_d I ω d cV N V η ∧
      (∀ i p r s (v : Fin 26 → M.Domain), Rd_entry_d i p F → KPair_d M p r s → Rt_tuple_d v r →
        Rd_entry_d i (v 0) Q ∧ Rd_entry_d i (v 3) P ∧ ∃ l, Rd_entry_d i l L ∧ It_comp_d l η (v 3)) ∧
    ∃ c Y S τ, ∃ m : Smem_d I c Y S, M.TransitiveSet Y ∧ M.mem N Y ∧
      Smap_d I ω c cU Y U τ ∧ M.IsRestrictionOf I η τ N ∧ Rd_entry_d N V τ ∧
    ∃ k u : (smdl_structure_l I (R := S) m.1.2.1).Domain,
      Rd_entry_d k.val κ τ ∧ Rd_entry_d u.val μ τ ∧ Vr_d Y k.val N ∧ Nm_measure_d k u := by
  obtain ⟨D,H,hist,atH⟩ := ab_measured_history_l Z hw seq enum rows steps
  obtain ⟨T,Q,G,P,state,keep⟩ := hist.union_l Z (hw.isLimitOrdinal (ZF.modelsKP Z))
  have entries {i p r s : M.Domain} {v : Fin 26 → M.Domain} (ip : Rd_entry_d i p F)
      (ps : KPair_d M p r s) (vr : Rt_tuple_d v r) : Rd_entry_d i (v 0) Q ∧ Rd_entry_d i (v 3) P := by
    obtain ⟨_,_,r',s',ps',w,⟨wr,frame,wi,_⟩,_,_⟩ := rows i p ip
    obtain ⟨eq,_⟩ := kpair_injective_l M ps ps'
    subst r'
    have eq : w = v := rt_tuple_inj_l wr vr
    subst w
    have k := keep i _ _ _ _ (atH i p r s v ip ps vr)
    exact ⟨k.1 i (v 0) (wi ▸ frame.code),k.2.2 i (v 3) (wi ▸ frame.returns)⟩
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨p,op⟩ := (seq.2.2 o).mp ho
  obtain ⟨_,_,r,s,ps,v,vr,_,_⟩ := rows o p op
  have oq := (entries op ps vr.1).1
  obtain ⟨_,_,_,mo,src⟩ := state.sources o (v 0) oq
  obtain ⟨_,_,_,_,_,_,d,N,R,L,η,_,_,mn,cone,⟨_,source⟩,ret,_,square,_,_⟩ :=
    it_embedding_limit_l Z hw state.diagram (state.branch_l Z) ho oq (it_source_mem_l Z mo src) mv state.returns
  have law i p r s (v : Fin 26 → M.Domain) (ip : Rd_entry_d i p F) (ps : KPair_d M p r s)
      (vr : Rt_tuple_d v r) : ∃ l, Rd_entry_d i l L ∧ It_comp_d l η (v 3) := by
    obtain ⟨l,il⟩ := (cone.domain i).mp ((seq.2.2 i).mpr ⟨p,ip⟩)
    exact ⟨l,il,square i (v 3) l (entries ip ps vr).2 il⟩
  exact ⟨T,Q,G,P,d,N,R,L,η,state,cone,mn,source.transitive,ret,
    fun i p r s v ip ps vr => ⟨(entries ip ps vr).1,(entries ip ps vr).2,law i p r s v ip ps vr⟩,
    ab_measured_limit_l hZFC hw mv rankV mt rankU regU regκ measure seq enum rows steps
      state cone mn source.transitive ret law⟩

end YesMetaZFC.SetTheory.LargeCardinal
