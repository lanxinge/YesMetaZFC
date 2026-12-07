import YesMetaZFC.SetTheory.LargeCardinal.Demand.Corollary712
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyBranchLimit

/-! # 一张响应表为全部有限输入同时选择背景复制 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 联合状态保存原状态及其完整复制框架；原状态必须属于原响应域。 -/
set_predicate Td_copy_pair_d / td_copy_pair_m (g:10 X v) in M using Z,Z.1 :=
  ⟪∃ s t, kpair0_sat_l(v,s,t) ∧ s ∈ X ∧ td_state_code_sat_l(g,s) ∧ td_copy_record_sat_l(g[0] ,s,t)⟫

/-- 原状态沿同一原响应图前进，复制历史沿实际图包含延长。 -/
set_predicate Td_copy_reply_d / td_copy_reply_m (K u x w) in M using Z.1 :=
  ⟪∃ s t s' t' p, kpair0_sat_l(u,s,t) ∧ kpair0_sat_l(w,s',t') ∧
    kpair0_sat_l(p,s,x) ∧ rd_entry0_sat_l(p,s',K) ∧ ic_extend_sat_l(t,t')⟫

structure Td_copy_response_d (g : Fin 10 → M.Domain) (A X K r t q V D J : M.Domain) : Prop where
  root : KPair_d M q r t
  member : M.mem q V
  valid : Td_copy_pair_d Z g X q
  product : M.IsCartesianProduct I D V A
  function : Fn0_d D V J
  step : ∀ u x w p, KPair_d M p u x → Rd_entry_d p w J → Td_copy_pair_d Z g X u →
    Td_copy_pair_d Z g X w ∧ Td_copy_reply_d K u x w

/-- 固定首份复制之后，每个有限输入只从这一份实际表读取背景复制。 -/
noncomputable def Td_copy_pool_d (g : Fin 10 → M.Domain) (A X K r a F t L : M.Domain) : Prop :=
  ∃ q V D J C, Td_copy_response_d Z g A X K r t q V D J ∧ Td_history_table_d Z (g 0) V J q a A F C L

/-- 用原响应的实际后继更新联合状态。集合反射及一次集合选择给出共用复制响应。 -/
theorem Td_choice_d.copy_pool_l (CM : M.Models ZFC) {g : Fin 10 → M.Domain}
    {A X D K r a F t : M.Domain} (choice : Td_choice_d Z g A r X D K)
    (ha : M.mem a A) (space : Fseq_space_d I (g 0) A F) (initial : Td_copy_record_d Z (g 0) r t) :
    ∃ L, Td_copy_pool_d Z g A X K r a F t L := by
  have hw := choice.initial.elim fun _ h => h.2.tree.omega
  obtain_dep ⟨q,pair⟩ := (I).total r t
  have hq : Td_copy_pair_d Z g X q := ⟨r,t,pair,choice.member,choice.initial,initial⟩
  let ρ : Env M 12 := ⟨Fin.cases X (Fin.cases K g),fun _ => q⟩
  let V : UnarySchema 12 := { code := closedₛ td_copy_pair_m (fun i => .bound ⟨i.val+3,by omega⟩) (.bound 1) .newest }
  let ψ : UnarySchema 14 := { code := closedₛ td_copy_reply_m (.bound 4) (.bound 2) (.bound 1) .newest }
  have valid u : V.denote ρ u ↔ Td_copy_pair_d Z g X u := readₛ td_copy_pair_sat_l Z ..
  have reply u x w : ψ.denote ((ρ.push u).push x) w ↔ Td_copy_reply_d K u x w := readₛ td_copy_reply_sat_l Z ..
  obtain_dep ⟨V₀,D₀,J,hqV,prod,fn,step⟩ := ZFC.class_response_l I CM V ψ ρ (a := q) hw (by
    intro u x hu hx
    obtain_dep ⟨s,t,us,sX,ss,v,H,S,Q,G,code,quad,frame⟩ := (valid u).mp hu
    obtain_dep ⟨p,sx⟩ := (I).total s x
    obtain_dep ⟨s',s'X,ps⟩ := choice.function.2.1 p ((choice.product p).mpr ⟨s,sX,x,hx,sx⟩)
    obtain_dep ⟨s'valid,edge⟩ := choice.step s x s' p ss sx ps
    obtain_dep ⟨v',w,code',wc,rule⟩ := edge
    obtain rfl := rt_tuple_inj_l code code'
    obtain_dep ⟨H',S',Q',G',next,subH,subQ,subG⟩ := rule.1 H S Q G frame
    obtain_dep ⟨t',qt'⟩ := rd_quad_exists_l (ZF.modelsKP Z) H' S' Q' G'
    obtain_dep ⟨b,sb⟩ := (I).total s' t'
    exact ⟨b,(valid b).mpr ⟨s',t',sb,s'X,s'valid,w,H',S',Q',G',wc,qt',next⟩,
      (reply u x b).mpr ⟨s,t,s',t',p,us,sb,sx,ps,H,S,Q,G,H',S',Q',G',quad,qt',subH,subQ,subG⟩⟩)
  have response := fn0_of_function_l (ZF.modelsKP Z) fn
  obtain_dep ⟨C,L,table⟩ := td_history_table_l Z CM hw prod response hqV ha space
  refine_pack ⟨L,q,V₀,D₀,J,C,⟨pair,hqV,hq,prod,response,?_⟩,table⟩
  intro u x w p px pw hu
  obtain_dep ⟨a,b⟩ := step u x w p px pw ((valid u).mpr hu)
  exact ⟨(valid w).mp a,(reply u x w).mp b⟩

private set_predicate Td_copy_aligned_d / td_copy_aligned_m (g:10 X H G i) in M using Z,Z.1 :=
  ⟪∀ s w, rd_entry0_sat_l(i,s,H) → rd_entry0_sat_l(i,w,G) →
    (∃ t, kpair0_sat_l(w,s,t)) ∧ td_copy_pair_sat_l(g,X,w)⟫

/-- 联合运行的第一列逐轮等于原运行，第二列逐轮保存真实复制。 -/
private theorem Td_copy_response_d.aligned_l {g : Fin 10 → M.Domain}
    {A X K r t q V D J a f H G : M.Domain}
    (resp : Td_copy_response_d Z g A X K r t q V D J) (kf : M.IsSetFunction I K)
    (ff : M.IsSetFunction I f) (hw : M.IsOmega (g 0))
    (orig : Gi_d Z true (g 0) X K r a f H) (copy : Gi_d Z true (g 0) V J q a f G) :
    ∀ i, M.mem i (g 0) → Td_copy_aligned_d Z g X H G i := by
  let ρ : Env M 13 := ⟨Fin.cases X (Fin.cases H (Fin.cases G g)),fun _ => H⟩
  let φ : UnarySchema 13 := { code := closedₛ (td_copy_aligned_m (fun i => .bound ⟨i.val+4,by omega⟩)
    (.bound 1) (.bound 2) (.bound 3) .newest) }
  have sat i : φ.denote ρ i ↔ Td_copy_aligned_d Z g X H G i := readₛ td_copy_aligned_sat_l Z ..
  have ofn := fn0_function_l (ZF.modelsKP Z) orig.1
  have cfn := fn0_function_l (ZF.modelsKP Z) copy.1
  apply hw.induction (Td_copy_aligned_d Z g X H G)
  · obtain_dep ⟨P,sep⟩ := ZF.separation_exists_d Z φ ρ (g 0)
    exact ⟨P,fun i => (sep i).trans (and_congr_right fun _ => sat i)⟩
  · intro o empty s w os ow
    obtain rfl := ofn.1.2 o s r os (orig.2.1 o empty)
    obtain rfl := cfn.1.2 o w q ow (copy.2.1 o empty)
    exact ⟨⟨t,resp.root⟩,resp.valid⟩
  · intro i iw ih j su s' w' js' jw'
    obtain_dep ⟨s,_,is⟩ := orig.1.2.1 i iw
    obtain_dep ⟨w,_,iw'⟩ := copy.1.2.1 i iw
    obtain_dep ⟨⟨p,ws⟩,valid⟩ := ih s w is iw'
    obtain_dep ⟨x,b,ix,sx,bs⟩ := orig.2.2 i j s s' su is js'
    obtain_dep ⟨y,c,iy,wy,cw⟩ := copy.2.2 i j w w' su iw' jw'
    obtain rfl := ix.unique_l Z ff iy
    obtain_dep ⟨next,u,p',v',t',b',wu,wv,ux,bt,_⟩ := resp.step w x w' c wy cw valid
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ws wu
    obtain rfl := kpair_unique_l M Z.1 sx ux
    obtain rfl := kf.2 b s' v' bs bt
    exact ⟨⟨t',wv⟩,next⟩

private set_predicate Td_copy_project_d / td_copy_project_m (G i t) in M using Z.1 :=
  ⟪∃ w s, rd_entry0_sat_l(i,w,G) ∧ kpair0_sat_l(w,s,t)⟫

/-- 有界阶段内，三个复制图的全部条目精确等于所选有限复制。 -/
structure Td_work_cut_d (H Q G n H₀ Q₀ G₀ : M.Domain) : Prop where
  rows : ∀ i r, M.mem i n → (Rd_entry_d i r H ↔ Rd_entry_d i r H₀)
  models : ∀ i a, M.mem i n → (Rd_entry_d i a Q ↔ Rd_entry_d i a Q₀)
  maps : ∀ i j f, M.mem j n → (It_map_d G i j f ↔ It_map_d G₀ i j f)

private theorem td_work_cut_l {ω T Q G E L n H₀ S Q₀ G₀ H Q' G' : M.Domain}
    (finite : Ic_history_d Z ω T Q G E L n H₀ S Q₀ G₀)
    (whole : Ic_history_d Z ω T Q G E L ω H T Q' G')
    (subH : M.MemberSubset H₀ H) (subQ : M.MemberSubset Q₀ Q') (subG : M.MemberSubset G₀ G') :
    Td_work_cut_d H Q' G' n H₀ Q₀ G₀ := by
  have push {X Y i a : M.Domain} (sub : M.MemberSubset X Y) : Rd_entry_d i a X → Rd_entry_d i a Y :=
    fun ⟨p,pair,h⟩ => ⟨p,pair,sub p h⟩
  refine ⟨?_,?_,?_⟩
  · intro i r hi
    refine ⟨fun ir => ?_,push subH⟩
    obtain_dep ⟨s,is⟩ := (finite.domain i).mp hi
    exact whole.function.2 i s r (push subH is) ir ▸ is
  · intro i a hi
    refine ⟨fun ia => ?_,push subQ⟩
    obtain_dep ⟨b,ib⟩ := (finite.diagram.model_domain i).mp hi
    exact whole.diagram.model_function.2 i b a (push subQ ib) ia ▸ ib
  · intro i j f hj
    have lift {g} : It_map_d G₀ i j g → It_map_d G' i j g := fun ⟨q,pair,iq⟩ => ⟨q,pair,push subG iq⟩
    refine ⟨fun hf => ?_,lift⟩
    have edge := whole.diagram.map_bound_l Z hf
    obtain_dep ⟨g,hg⟩ := finite.diagram.map_l Z ((finite.order i j).mpr ⟨((whole.order i j).mp edge).1,hj⟩)
    exact whole.diagram.map_unique_l Z (lift hg) hf ▸ hg

/-- 所有完整输入在共用复制表上运行。取并保留每个有限输入的确定复制，
    包括阶段模型码、原模型到工作秩段的图以及背景树上的过渡图。 -/
theorem Td_copy_pool_d.history_l (CM : M.Models ZFC) {g : Fin 10 → M.Domain}
    {A X K r a F t L f H : M.Domain} {U : Fin 6 → M.Domain}
    (pool : Td_copy_pool_d Z g A X K r a F t L)
    (run : Td_run_d Z g X K r a f H) (u : Td_union_d Z g H U)
    (kf : M.IsSetFunction I K) (ha : M.mem a A) (ff : M.IsSetFunctionFromTo I f (g 0) A) :
    ∃ H' Q' G', Ic_history_d Z (g 0) (U 0) (U 1) (U 2) (U 3) (U 4) (g 0) H' (U 0) Q' G' ∧
      (∀ H₀ S₀ Q₀ G₀, Rd_quad_d t H₀ S₀ Q₀ G₀ →
        M.MemberSubset H₀ H' ∧ M.MemberSubset Q₀ Q' ∧ M.MemberSubset G₀ G') ∧
      ∀ n p, M.mem n (g 0) → M.IsRestrictionOf I p f n →
        ∃ c s b, ∃ v : Fin 66 → M.Domain, ∃ J S Q G,
          Rd_entry_d p c L ∧ KPair_d M c s b ∧ Rd_entry_d n s H ∧ Rt_tuple_d v s ∧
          Rd_quad_d b J S Q G ∧ M.mem n (v 6) ∧ Td_work_cut_d H' Q' G' (v 6) J Q G := by
  let hw := u.tree.omega
  obtain_dep ⟨q,V,D,K',C,resp,table⟩ := pool
  obtain_dep ⟨G,copied⟩ := gi_exists_l Z (b := true) hw resp.product resp.function resp.member ha ff.1
    (fun _ _ e => ff.output_mem_of_pairMember e)
  have aligned := resp.aligned_l Z kf ff.1 hw run.recursion copied
  let ρ : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  let φ : BinarySchema 1 := { code := closedₛ td_copy_project_m (.bound 2) (.bound 1) .newest }
  have sat i b : φ.denote ρ i b ↔ Td_copy_project_d G i b := readₛ td_copy_project_sat_l Z ..
  have total i (hi : M.mem i (g 0)) : ∃ b, φ.denote ρ i b := by
    obtain_dep ⟨w,_,iw⟩ := copied.1.2.1 i hi
    obtain_dep ⟨s,_,is⟩ := run.recursion.1.2.1 i hi
    obtain_dep ⟨⟨b,pair⟩,_⟩ := aligned i hi s w is iw
    exact ⟨b,(sat i b).mpr ⟨w,s,iw,pair⟩⟩
  obtain_dep ⟨W,P,fp,graph⟩ := ZFC.collect_choice_l I CM φ ρ (g 0) total
  have read {i b} (ib : Rd_entry_d i b P) : Td_copy_project_d G i b := (sat i b).mp (graph i b ib)
  have enter {i w s b} (iw : Rd_entry_d i w G) (wb : KPair_d M w s b) : Rd_entry_d i b P := by
    obtain_dep ⟨b',_,ib'⟩ := fp.2.2 i (copied.1.bound_l iw).1
    obtain_dep ⟨w',s',iw',wb'⟩ := read ib'
    have eq := (fn0_function_l (ZF.modelsKP Z) copied.1).1.2 i w' w iw' iw
    exact (kpair_injective_l M (eq ▸ wb') wb).2 ▸ ib'
  have frame {i w s b} (is : Rd_entry_d i s H) (iw : Rd_entry_d i w G) (wb : KPair_d M w s b) :
      Td_copy_record_d Z (g 0) s b := by
    obtain_dep ⟨_,s',b',w',_,_,frame⟩ := aligned i (copied.1.bound_l iw).1 s w is iw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M wb w'
    exact frame
  have valid i b (ib : Rd_entry_d i b P) : ∃ m J S Q G', M.mem m (g 0) ∧ M.mem i m ∧
      Rd_quad_d b J S Q G' ∧ Ic_history_d Z (g 0) (U 0) (U 1) (U 2) (U 3) (U 4) m J S Q G' := by
    obtain_dep ⟨w,s,iw,ws⟩ := read ib
    have hi := (copied.1.bound_l iw).1
    obtain_dep ⟨s',_,is⟩ := run.recursion.1.2.1 i hi
    obtain_dep ⟨⟨b',wb'⟩,_⟩ := aligned i hi s' w is iw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ws wb'
    obtain_dep ⟨v,J,S,Q,G',tuple,quad,history⟩ := frame is iw ws
    have st := run.read_l Z is tuple
    obtain_dep ⟨m,su,mw⟩ := hw.1.2 (v 5) st.finite
    exact_pack ⟨v 6,J,S,Q,G',su.eq Z.1 st.successor ▸ mw,run.span_l Z is ⟨v,tuple,rfl⟩,quad,
      run.copy_original_l Z u is tuple history⟩
  have chain i j b c (su : M.SuccessorOf j i) (ib : Rd_entry_d i b P) (jc : Rd_entry_d j c P) :
      Ic_extend_d b c := by
    obtain_dep ⟨w,s,iw,wb⟩ := read ib
    obtain_dep ⟨v,d,jv,vc⟩ := read jc
    obtain_dep ⟨s',_,is⟩ := run.recursion.1.2.1 i (copied.1.bound_l iw).1
    obtain_dep ⟨_,active⟩ := aligned i (copied.1.bound_l iw).1 s' w is iw
    obtain_dep ⟨x,p,_,wx,pv⟩ := copied.2.2 i j w v su iw jv
    obtain_dep ⟨_,a₀,a₁,b₁,c₁,p',wa,vb,ap,_,ext⟩ := show Td_copy_pair_d Z g X v ∧ Td_copy_reply_d K w x v
      from resp.step w x v p wx pv active
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M wb wa
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vc vb
    exact ext
  obtain_dep ⟨H',Q',G',full,kept⟩ := ic_sequence_union_l Z hw u.tree.diagram
    (fn0_of_function_l (ZF.modelsKP Z) fp) valid chain
  refine_pack ⟨H',Q',G',full,?_,?_⟩
  · intro H₀ S₀ Q₀ G₀ quad
    obtain_dep ⟨o,empty,_⟩ := hw.1.1
    exact kept o t H₀ S₀ Q₀ G₀ (enter (copied.2.1 o empty) resp.root) quad
  · intro n p lw cut
    obtain_dep ⟨w,_,nw⟩ := copied.1.2.1 n lw
    have pw := table.prefix_l Z hw (fn0_function_l (ZF.modelsKP Z) resp.function).1 ff copied nw cut
    obtain_dep ⟨s,_,ns⟩ := run.recursion.1.2.1 n lw
    obtain_dep ⟨⟨b,wb⟩,_⟩ := aligned n lw s w ns nw
    obtain_dep ⟨v,J,S,Q,G',tuple,quad,record⟩ := frame ns nw wb
    obtain_dep ⟨a₀,a₁,a₂⟩ := kept n b J S Q G' (enter nw wb) quad
    exact_pack ⟨w,s,b,v,J,S,Q,G',pw,wb,ns,tuple,quad,run.span_l Z ns ⟨v,tuple,rfl⟩,
      td_work_cut_l Z (run.copy_original_l Z u ns tuple record) full a₀ a₁ a₂⟩

/-- 表的首个联合状态确实来自所指定的同一个背景根嵌入。 -/
structure Td_work_pool_d (μ : Td_mark_context_m M) (o X A π z W α t L : M.Domain) : Prop where
  pool : Td_copy_pool_d Z μ.g μ.A μ.X μ.K μ.r μ.a μ.F t L
  root : ∃ H S Q G, Rd_quad_d t H S Q G ∧ Ic_at_d H o X A π z W α

/-- 在固定背景根上实际生成一张表，供所有标记枝共同使用。 -/
theorem Td_mark_pool_d.work_pool_l (CM : M.Models ZFC) {ω o c X C V A π z W α : M.Domain}
    {μ : Td_mark_context_m M} (p : Td_mark_pool_d Z ω o c X C V μ)
    (row : Ic_row_d Z ω c X A π z W α) :
    ∃ t L, Td_work_pool_d Z μ o X A π z W α t L := by
  obtain_dep ⟨v,code,empty,zero,eX,ec,eo⟩ := p.copy_base
  have state := p.choice.initial.read_l Z code
  have row' : Ic_row_d Z (μ.g 0) (v 2) (v 0) A π z W α := by simpa only [p.time,ec,eX] using row
  obtain_dep ⟨H,S,Q,G,F,first⟩ := row'.frame_l Z state.tree state.successor empty state.node state.model
    (state.model.2.2.2 _ _ state.height).1 zero
  have frame : Ic_frame_d Z (μ.g 0) (td_copy_frame_d (fun i => v (i.castAdd 47))) H S Q G := by
    rw [td_copy_frame_values_l]
    exact F
  obtain_dep ⟨t,pack⟩ := rd_quad_exists_l (ZF.modelsKP Z) H S Q G
  obtain_dep ⟨L,all⟩ := p.choice.copy_pool_l Z CM p.letter p.table.space ⟨v,H,S,Q,G,code,pack,frame⟩
  change Ic_at_d H (v 5) (v 0) A π z W α at first
  exact_pack ⟨t,L,all,H,S,Q,G,pack,by simpa only [eo,eX] using first⟩

/-- 标记所携带的输入初段同时确定原历史和背景复制的三个精确有界图。 -/
structure Td_mark_work_d (L h H Q' G' T Q G E : M.Domain) : Prop where
  records : ∀ n u, Rd_entry_d n u h →
    ∃ p i c s t, ∃ v : Fin 66 → M.Domain, ∃ J S Q₀ G₀,
      KPair_d M u p i ∧ Rd_entry_d p c L ∧ KPair_d M c s t ∧ Rt_tuple_d v s ∧
      Rd_quad_d t J S Q₀ G₀ ∧ M.mem i (v 6) ∧ M.IsOrdinal (v 6) ∧
      Td_history_cut_d T Q G E v ∧ Td_work_cut_d H Q' G' (v 6) J Q₀ G₀
  edges : ∀ n m u v a b i j, M.mem n m → Rd_entry_d n u h → Rd_entry_d m v h →
    KPair_d M u a i → KPair_d M v b j → M.mem i j ∧ Rd_entry_d i j T

/-- 真实整枝的标记给原输入的精确限制。 -/
theorem Td_mark_pool_d.input_cut_l
    {ω o c X C V h f B T Q G E n u : M.Domain} {μ : Td_mark_context_m M}
    (p : Td_mark_pool_d Z ω o c X C V μ) (fh : M.IsSetFunctionFromTo I h ω μ.Y)
    (trace : Td_mark_trace_d Z ω μ.L h f B T Q G E) (nu : Rd_entry_d n u h) :
    ∃ q i, KPair_d M u q i ∧ M.mem i (μ.g 0) ∧ M.IsRestrictionOf I q f i := by
  obtain_dep ⟨q,qF,i,iw,ui⟩ := (p.tree.alphabet u).mp (fh.output_mem_of_pairMember nu)
  obtain_dep ⟨s,_,qs⟩ := p.table.function.2.2 q qF
  exact ⟨q,i,ui,iw,(trace.records n u q i s nu ui qs).2.1⟩

/-- 从指定原运行的有限初段在共用复制表上取并。该运行上的任一标记都能读回相同的复制行。 -/
theorem Td_mark_pool_d.work_run_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L f P : M.Domain} {μ : Td_mark_context_m M} {U : Fin 6 → M.Domain}
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L)
    (ff : M.IsSetFunctionFromTo I f (μ.g 0) μ.A)
    (run : Td_run_d Z μ.g μ.X μ.K μ.r μ.a f P) (u : Td_union_d Z μ.g P U) :
    ∃ H Q' G',
      Ic_history_d Z ω (U 0) (U 1) (U 2) (U 3) (U 4) ω H (U 0) Q' G' ∧
      Ic_at_d H o X A π z W α ∧
      ∀ {h}, Td_mark_word_d Z μ.L h → (∀ n u, Rd_entry_d n u h →
        ∃ q i, KPair_d M u q i ∧ M.mem i (μ.g 0) ∧ M.IsRestrictionOf I q f i) →
        Td_mark_work_d L h H Q' G' (U 0) (U 1) (U 2) (U 3) := by
  have kf := (fn0_function_l (ZF.modelsKP Z) p.choice.function).1
  obtain_dep ⟨H,Q',G',hist,start,records⟩ := work.pool.history_l Z CM run u kf p.letter ff
  obtain_dep ⟨H₀,S₀,Q₀,G₀,pack,r,pair,cell⟩ := work.root
  obtain_dep ⟨a,ar,aH⟩ := pair
  have first : Ic_at_d H o X A π z W α := ⟨r,⟨a,ar,(start H₀ S₀ Q₀ G₀ pack).1 a aH⟩,cell⟩
  refine_pack ⟨H,Q',G',p.time ▸ hist,first,?_⟩
  intro h valid cuts
  constructor
  · intro n v nv
    obtain_dep ⟨q,i,vi,iw,cut⟩ := cuts n v nv
    obtain_dep ⟨_,s,v₀,cut₀,qs,code,_,old⟩ := p.table.stage_l Z kf ff run u iw
    have qeq := cut₀.eq Z.1 cut
    subst q
    obtain_dep ⟨b,s',t',v₁,J,S,Q,G',qb,st,is,tuple,quad,inside,workcut⟩ := records i _ iw cut₀
    have is' := p.table.prefix_l Z u.tree.omega kf ff run.recursion is cut₀
    obtain rfl := p.table.function.1.2 _ s s' qs is'
    obtain rfl := rt_tuple_inj_l code tuple
    exact_pack ⟨_,i,b,s,t',v₀,J,S,Q,G',vi,qb,st,code,quad,inside,(run.read_l Z is code).tree.diagram.order.ordinal,old,workcut⟩
  · intro n m x v a b i j nm nu mv ui vj
    obtain_dep ⟨a',i',b',j',s,T,ui',vj',_,ij,bs,coord,edge⟩ := valid.2 n m x v nm nu mv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vj vj'
    obtain_dep ⟨q,k,vk,kw,bf⟩ := cuts m v mv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vj vk
    obtain_dep ⟨b',s',w,bf',bs',tuple,jv,old⟩ := p.table.stage_l Z kf ff run u kw
    have be := bf'.eq Z.1 bf
    subst b'
    have se := p.table.function.1.2 b s s' bs bs'
    subst s'
    obtain_dep ⟨w',tuple',e⟩ := coord
    obtain rfl := rt_tuple_inj_l tuple tuple'
    exact ⟨ij,(old.order i j jv).mpr (e ▸ edge)⟩

/-- 任一实际标记枝在固定复制表上恢复原运行、原枝和该枝的工作复制。 -/
theorem Td_mark_pool_d.marked_run_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L h : M.Domain} {μ : Td_mark_context_m M}
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L)
    (empty : ∀ x, ¬ M.mem x o) (fh : M.IsSetFunctionFromTo I h ω μ.Y) (path : Branch_d μ.B μ.T h) :
    ∃ f B, ∃ U : Fin 6 → M.Domain, ∃ H Q' G',
      It_tree_d Z ω c ω (U 0) (U 1) (U 2) (U 3) ∧
      (∀ i ρ, Rd_entry_d i ρ (U 4) ↔ ∃ q κ F, Rd_entry_d i q (U 3) ∧ It_payload_d q κ ρ F) ∧
      Td_mark_trace_d Z ω μ.L h f B (U 0) (U 1) (U 2) (U 3) ∧
      Ic_history_d Z ω (U 0) (U 1) (U 2) (U 3) (U 4) ω H (U 0) Q' G' ∧
      Ic_at_d H o X A π z W α ∧ Td_mark_work_d L h H Q' G' (U 0) (U 1) (U 2) (U 3) := by
  obtain_dep ⟨f,P,B,U,ff,run,union,trace⟩ := p.tree.run_l Z p.table p.choice p.initial
    (p.zero.symm ▸ empty) p.letter (p.time.symm ▸ fh) path
  obtain_dep ⟨H,Q',G',hist,root,marked⟩ := p.work_run_l Z CM work ff run union
  have tr : Td_mark_trace_d Z ω μ.L h f B (U 0) (U 1) (U 2) (U 3) := p.time ▸ trace
  have valid := ((p.time ▸ p.tree).branch_iff_l Z (p.time ▸ union.tree.omega) fh).mp path
  exact_pack ⟨f,B,U,H,Q',G',by simpa only [p.time,p.root] using union.tree,union.levels,tr,hist,root,
    marked valid (fun n u => p.input_cut_l Z fh tr)⟩

/-- 非空合法有限标记词只需延长末字母的原对局初段。
    共用复制因此适用于所有这样的有限词，标记本身可以停在有限长度。 -/
theorem Td_mark_pool_d.word_run_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L h l n : M.Domain} {μ : Td_mark_context_m M}
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L)
    (empty : ∀ x, ¬ M.mem x o) (hw : M.IsOmega ω)
    (fh : M.IsSetFunctionFromTo I h l μ.Y) (nl : M.SuccessorOf l n)
    (valid : Td_mark_word_d Z μ.L h) :
    ∃ U : Fin 6 → M.Domain, ∃ H Q' G',
      It_tree_d Z ω c ω (U 0) (U 1) (U 2) (U 3) ∧
      Ic_history_d Z ω (U 0) (U 1) (U 2) (U 3) (U 4) ω H (U 0) Q' G' ∧
      Ic_at_d H o X A π z W α ∧
      Tg_raw_critical_d I X (μ.g 4) (μ.g 5) (μ.g 6) (μ.g 7) o (U 1) (U 2) (U 3) ∧
      Td_mark_work_d L h H Q' G' (U 0) (U 1) (U 2) (U 3) := by
  obtain_dep ⟨u,uY,nu⟩ := fh.2.2 n nl.predecessor_mem
  obtain_dep ⟨q,qF,i,iw,ui⟩ := (p.tree.alphabet u).mp uY
  obtain_dep ⟨q',i',s,d,ui',ni,id,_,_,_⟩ := valid.1 n u nu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
  have fn (k : M.Domain) (kF : M.mem k μ.F) {j : M.Domain} (dom : M.IsDomainOf I j k) :
      M.IsSetFunctionFromTo I k j μ.A := by
    obtain_dep ⟨b,bw,ff⟩ := (p.table.space k).mp kF
    exact (ff.2.1.eq Z.1 dom) ▸ ff
  obtain_dep ⟨f,ff,qf,_⟩ := ds_extend_l I Z (p.time.symm ▸ hw) iw (fn q qF id) p.letter
  obtain_dep ⟨P,run⟩ := p.choice.run_l Z p.initial (p.zero.symm ▸ empty) p.letter ff.1
    (fun _ _ hit => ff.output_mem_of_pairMember hit)
  obtain_dep ⟨U,union⟩ := run.union_l Z
  obtain_dep ⟨H,Q',G',hist,root,marked⟩ := p.work_run_l Z CM work ff run union
  have raw := run.critical_l Z union
  rw [p.zero,p.root_carrier] at raw
  refine_pack ⟨U,H,Q',G',by simpa only [p.time,p.root] using union.tree,hist,root,raw,marked valid ?_⟩
  intro m v mv
  obtain_dep ⟨r,rF,j,jw,vj⟩ := (p.tree.alphabet v).mp (fh.output_mem_of_pairMember mv)
  have ml := fh.input_mem_of_pairMember mv
  rcases (nl m).mp ml with mn | eq
  · obtain_dep ⟨r',j',q',i',s,T,vj',ui',rq,_,_,_,_⟩ := valid.2 m n v u mn mv nu
    have e := kpair_injective_l M vj' vj
    have e' := kpair_injective_l M ui' ui
    have rq' : M.MemberSubset r q := e'.1 ▸ e.1 ▸ rq
    obtain_dep ⟨r',j',s,d,vj',_,dom,_,_,_⟩ := valid.1 m v mv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vj vj'
    have rf : M.MemberSubset r f := fun x hx =>
      (ds_restrict_iff_l I (fn q qF id) ff.1).mp qf x (rq' x hx)
    exact ⟨r,j,vj,jw,(ds_restrict_iff_l I (fn r rF dom) ff.1).mpr rf⟩
  · have e := Z.1.eq_of_same_members m n eq
    have vu := fh.1.2 n v u (e ▸ mv) nu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M (vu ▸ vj) ui
    exact ⟨_,_,vj,jw,qf⟩

/-- 共享一个标记字母时，工作行、背景模型与过渡图在共同有限状态的长度内逐字相同。
    活动支撑和扩展器由原操作和已确定的工作行读取，空操作也精确保持。 -/
theorem Td_mark_work_d.agree_l {L h₀ h₁ H₀ W₀ J₀ T₀ Q₀ G₀ E₀ H₁ W₁ J₁ T₁ Q₁ G₁ E₁ n m u : M.Domain}
    (lf : M.IsSetFunction I L) (a : Td_mark_work_d L h₀ H₀ W₀ J₀ T₀ Q₀ G₀ E₀)
    (b : Td_mark_work_d L h₁ H₁ W₁ J₁ T₁ Q₁ G₁ E₁) (nu : Rd_entry_d n u h₀) (mu : Rd_entry_d m u h₁) :
    ∃ p i, ∃ v : Fin 66 → M.Domain, KPair_d M u p i ∧ M.mem i (v 6) ∧
      Td_work_cut_d H₀ W₀ J₀ (v 6) H₁ W₁ J₁ ∧
      ∀ j k q, M.mem k (v 6) → M.SuccessorOf k j → (Ic_operation_d H₀ E₀ j q ↔ Ic_operation_d H₁ E₁ j q) := by
  obtain_dep ⟨p,i,c,s,t,v,H,S,W,J,ui,pc,cs,tuple,quad,iv,ov,old,work⟩ := a.records n u nu
  obtain_dep ⟨p',i',c',s',t',v',H',S',W',J',ui',pc',cs',tuple',quad',_,_,old',work'⟩ := b.records m u mu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
  obtain rfl := lf.2 p c c' pc pc'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cs cs'
  obtain rfl := rt_tuple_inj_l tuple tuple'
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := quad.unique_l quad'
  have same : Td_work_cut_d H₀ W₀ J₀ (v 6) H₁ W₁ J₁ :=
    ⟨fun j r h => (work.rows j r h).trans (work'.rows j r h).symm,
      fun j d h => (work.models j d h).trans (work'.models j d h).symm,
      fun j k f h => (work.maps j k f h).trans (work'.maps j k f h).symm⟩
  refine_pack ⟨p,i,v,ui,iv,same,?_⟩
  intro j k q kv succ
  have jv := ov.transitive k kv j succ.predecessor_mem
  have move p : Rd_entry_d j p E₀ ↔ Rd_entry_d j p E₁ :=
    (old.moves j k p kv succ).trans (old'.moves j k p kv succ).symm
  have row X A π z W α : Ic_at_d H₀ j X A π z W α ↔ Ic_at_d H₁ j X A π z W α := by
    refine exists_congr fun r => and_congr (same.rows j r jv) Iff.rfl
  refine or_congr (and_congr (move q) Iff.rfl) ?_
  constructor
  · rintro ⟨X,A,π,z,W,α,p,κ,ρ,F,κ',ρ',F',h,hp,pay,im,li,fi,out⟩
    exact_pack ⟨X,A,π,z,W,α,p,κ,ρ,F,κ',ρ',F',(row X A π z W α).mp h,(move p).mp hp,pay,im,li,fi,out⟩
  · rintro ⟨X,A,π,z,W,α,p,κ,ρ,F,κ',ρ',F',h,hp,pay,im,li,fi,out⟩
    exact_pack ⟨X,A,π,z,W,α,p,κ,ρ,F,κ',ρ',F',(row X A π z W α).mpr h,(move p).mpr hp,pay,im,li,fi,out⟩

/-- 用实际地面秩模型固定一次背景根。在选取任何无限标记枝之前生成共用复制表。 -/
theorem Td_mark_pool_d.rank_work_l (CM : M.Models ZFC) {ω o c X C V A π α R a S : M.Domain}
    {μ : Td_mark_context_m M} (p : Td_mark_pool_d Z ω o c X C V μ) (hw : M.IsOmega ω)
    (mx : Smdl_d I c X R) (ma : Smem_d I a A S) (map : Smap_d I ω c a X A π)
    (rank : V_d I α A) (lim : M.IsLimitOrdinal α) :
    ∃ P τ η W z t L, Ic_rank_budget_d Z ω P τ η W ∧ Td_work_pool_d Z μ o X A π z W α t L := by
  obtain_dep ⟨v,tuple,_,_,_,ec,_⟩ := p.copy_base
  have st := p.choice.initial.read_l Z tuple
  have first : It_source_d Z ω c := by
    simpa only [p.time,ec] using st.tree.sources (v 5) (v 2) st.node
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z ω
  obtain ⟨τ,pc⟩ := ZFC.cardinal_rep_l I CM P
  obtain_dep ⟨D,_,read⟩ := ZF.finite_params_l I Z hw (fun j : Fin 3 => [A,α,τ].get j)
  obtain_dep ⟨η,W,budget,dW⟩ := ic_rank_budget_l Z CM hw power pc ((read τ).mpr ⟨2,rfl⟩)
  have inW j : M.mem ([A,α,τ].get j) W := v_transitive_l I budget.rank D dW _ ((read _).mpr ⟨j,rfl⟩)
  have αη := ZF.v_ordinal_height_l Z budget.rank lim.1 (inW 1)
  obtain_dep ⟨B,F,bW,fW,levels,_⟩ := vr_source_l Z budget.rank budget.regular.isLimitOrdinal αη rank
  have rel : Vr_d W α A := ⟨B,F,bW,fW,fun i _ => levels i⟩
  obtain_dep ⟨z,row⟩ := ic_initial_row_l CM first mx ma map budget.omega budget.regular budget.rank (inW 0) rel lim
  obtain_dep ⟨t,L,work⟩ := p.work_pool_l Z CM row
  exact_pack ⟨P,τ,η,W,z,t,L,budget,work⟩

end YesMetaZFC.SetTheory.LargeCardinal
