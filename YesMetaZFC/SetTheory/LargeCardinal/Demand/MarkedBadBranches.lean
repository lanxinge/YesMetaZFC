import YesMetaZFC.SetTheory.LargeCardinal.Demand.CopyPool

/-! # 共用复制表上的实际坏标记枝集 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Td_copy_letter_d / td_copy_letter_m (L h n i d S Q G) in M using Z.1 :=
  ⟪∃ u p a s t J S₀, rd_entry0_sat_l(n,u,h) ∧ kpair0_sat_l(u,p,i) ∧
    rd_entry0_sat_l(p,a,L) ∧ kpair0_sat_l(a,s,t) ∧ rd_quad_sat_l(t,J,S₀,Q,G) ∧
    rt_coord_sat_l[(65 : Nat), (6 : Fin 66)] (s,d) ∧ rt_coord_sat_l[(65 : Nat), (7 : Fin 66)] (s,S)⟫

private set_predicate Td_copy_union_d / td_copy_union_m (L h T Q G B) in M using Z.1 :=
  ⟪(∀ r, r ∈ T ↔ ∃ j k n i d S Q₀ G₀, kpair0_sat_l(r,j,k) ∧
      td_copy_letter_sat_l(L,h,n,i,d,S,Q₀,G₀) ∧ k ∈ d ∧ rd_entry0_sat_l(j,k,S)) ∧
    (∀ r, r ∈ Q ↔ ∃ j a n i d S Q₀ G₀, kpair0_sat_l(r,j,a) ∧
      td_copy_letter_sat_l(L,h,n,i,d,S,Q₀,G₀) ∧ j ∈ d ∧ rd_entry0_sat_l(j,a,Q₀)) ∧
    (∀ r, r ∈ G ↔ ∃ e f j k n i d S Q₀ G₀, kpair0_sat_l(r,e,f) ∧ kpair0_sat_l(e,j,k) ∧
      td_copy_letter_sat_l(L,h,n,i,d,S,Q₀,G₀) ∧ k ∈ d ∧ it_map_sat_l(G₀,j,k,f)) ∧
    ∀ k, k ∈ B ↔ ∃ n i d S Q₀ G₀, td_copy_letter_sat_l(L,h,n,i,d,S,Q₀,G₀) ∧ rd_entry0_sat_l(k,i,S)⟫

private set_predicate Td_bad_mark_d / td_bad_mark_m (ω L B₀ T₀ h) in M using Z, Z.1 :=
  ⟪branch_sat_l(B₀,T₀,h) ∧ ∃ T Q G B, td_copy_union_sat_l(L,h,T,Q,G,B) ∧
    ¬ it_wf_branch_sat_l(ω,ω,T,Q,G,B)⟫

private theorem Td_copy_letter_d.unique_l {L h n i d S Q G i' d' S' Q' G' : M.Domain}
    (hf : M.IsSetFunction I h) (lf : M.IsSetFunction I L)
    (a : Td_copy_letter_d L h n i d S Q G) (b : Td_copy_letter_d L h n i' d' S' Q' G') :
    i = i' ∧ d = d' ∧ S = S' ∧ Q = Q' ∧ G = G' := by
  obtain_dep ⟨u,p,c,s,t,J,T,nu,ui,pc,cs,code,⟨v,vs,rfl⟩,⟨v₀,vs₀,rfl⟩⟩ := a
  obtain_dep ⟨u',p',c',s',t',J',T',nu',ui',pc',cs',code',⟨v',vs',rfl⟩,⟨v₁,vs₁,rfl⟩⟩ := b
  obtain rfl := hf.2 n u u' nu nu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
  obtain rfl := lf.2 p c c' pc pc'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cs cs'
  obtain rfl := rt_tuple_inj_l vs vs'
  obtain rfl := rt_tuple_inj_l vs₀ vs₁
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := code.unique_l code'
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- 四个并完全由标记及共用复制表确定。其定义只检验实际有限行。 -/
private theorem td_copy_union_read_l {ω L L' h f B T Q G E H Q' G' : M.Domain}
    {μ : Td_mark_context_m M} (hw : M.IsOmega ω)
    (tree : Td_mark_tree_d Z ω μ.F L μ.Y μ.B μ.T) (fh : M.IsSetFunctionFromTo I h ω μ.Y)
    (path : Branch_d μ.B μ.T h) (lf : M.IsSetFunction I L')
    (trace : Td_mark_trace_d Z ω L h f B T Q G E)
    (work : Td_mark_work_d L' h H Q' G' T Q G E) (diagram : It_diagram_d I ω ω T Q' G') :
    Td_copy_union_d L' h T Q' G' B := by
  have valid := (tree.branch_iff_l Z hw fh).mp path
  have read {n u : M.Domain} (nu : Rd_entry_d n u h) :
      ∃ p i d S A J, KPair_d M u p i ∧ Td_copy_letter_d L' h n i d S A J ∧
        M.mem n d ∧ M.mem i d ∧ (∀ j k, M.mem k d → (Rd_entry_d j k T ↔ Rd_entry_d j k S)) ∧
        (∀ j a, M.mem j d → (Rd_entry_d j a Q' ↔ Rd_entry_d j a A)) ∧
        ∀ j k f, M.mem k d → (It_map_d G' j k f ↔ It_map_d J j k f) := by
    obtain_dep ⟨p,i,c,s,t,v,H₀,S,A,J,ui,pc,cs,tup,quad,id,ord,old,cut⟩ := work.records n u nu
    obtain_dep ⟨p',i',_,_,ui',ni,_,_,_,_⟩ := valid.1 n u nu
    have eq := (kpair_injective_l M ui' ui).2
    refine_pack ⟨p,i,v 6,v 7,A,J,ui,⟨u,p,c,s,t,H₀,S,nu,ui,pc,cs,quad,⟨v,tup,rfl⟩,⟨v,tup,rfl⟩⟩,
      ord.transitive i id n (eq ▸ ni),id,old.order,cut.models,cut.maps⟩
  have total (n : M.Domain) (nw : M.mem n ω) :
      ∃ i d S A J, Td_copy_letter_d L' h n i d S A J ∧ M.mem n d := by
    obtain_dep ⟨u,_,nu⟩ := fh.2.2 n nw
    obtain_dep ⟨_,i,d,S,A,J,_,row,nd,_⟩ := read nu
    exact_pack ⟨i,d,S,A,J,row,nd⟩
  have exactness {n i d S A J : M.Domain} (row : Td_copy_letter_d L' h n i d S A J) :
      M.mem i d ∧ (∀ j k, M.mem k d → (Rd_entry_d j k T ↔ Rd_entry_d j k S)) ∧
      (∀ j a, M.mem j d → (Rd_entry_d j a Q' ↔ Rd_entry_d j a A)) ∧
      ∀ j k f, M.mem k d → (It_map_d G' j k f ↔ It_map_d J j k f) := by
    obtain_dep ⟨u,p,c,s,t,R,S₀,nu,ui,pc,cs,quad,co,co'⟩ := row
    obtain_dep ⟨_,i',d',S',A',J',_,row',_,id,old,cut⟩ := read nu
    obtain_dep ⟨rfl,rfl,rfl,rfl,rfl⟩ := Td_copy_letter_d.unique_l Z fh.1 lf
      ⟨u,p,c,s,t,R,S₀,nu,ui,pc,cs,quad,co,co'⟩ row'
    exact ⟨id,old,cut⟩
  refine ⟨fun r => ⟨?_,?_⟩,fun r => ⟨?_,?_⟩,fun r => ⟨?_,?_⟩,fun k => ⟨?_,?_⟩⟩
  · intro hr
    obtain_dep ⟨j,k,pair⟩ := diagram.order.relation r hr
    obtain_dep ⟨i,d,S,A,J,row,kd⟩ := total k (diagram.order.bound j k ⟨r,pair,hr⟩).2
    exact_pack ⟨j,k,k,i,d,S,A,J,pair,row,kd,((exactness row).2.1 j k kd).mp ⟨r,pair,hr⟩⟩
  · rintro ⟨j,k,n,i,d,S,A,J,pair,row,kd,jk⟩
    obtain_dep ⟨s,ps,st⟩ := ((exactness row).2.1 j k kd).mpr jk
    exact kpair_unique_l M Z.1 ps pair ▸ st
  · intro hr
    obtain_dep ⟨j,a,pair⟩ := diagram.model_function.1 r hr
    obtain_dep ⟨i,d,S,A,J,row,jd⟩ := total j ((diagram.model_domain j).mpr ⟨a,r,pair,hr⟩)
    exact_pack ⟨j,a,j,i,d,S,A,J,pair,row,jd,((exactness row).2.2.1 j a jd).mp ⟨r,pair,hr⟩⟩
  · rintro ⟨j,a,n,i,d,S,A,J,pair,row,jd,ja⟩
    obtain_dep ⟨s,ps,st⟩ := ((exactness row).2.2.1 j a jd).mpr ja
    exact kpair_unique_l M Z.1 ps pair ▸ st
  · intro hr
    obtain_dep ⟨e,f,pair⟩ := diagram.map_function.1 r hr
    obtain_dep ⟨j,k,jk⟩ := diagram.order.relation e ((diagram.map_domain e).mpr ⟨f,r,pair,hr⟩)
    have edge : It_map_d G' j k f := ⟨e,jk,r,pair,hr⟩
    obtain_dep ⟨i,d,S,A,J,row,kd⟩ := total k (diagram.order.bound j k (diagram.map_bound_l Z edge)).2
    exact_pack ⟨e,f,j,k,k,i,d,S,A,J,pair,jk,row,kd,((exactness row).2.2.2 j k f kd).mp edge⟩
  · rintro ⟨e,f,j,k,n,i,d,S,A,J,pair,jk,row,kd,jf⟩
    obtain_dep ⟨e',jk',s,ps,st⟩ := ((exactness row).2.2.2 j k f kd).mpr jf
    obtain rfl := kpair_unique_l M Z.1 jk' jk
    exact kpair_unique_l M Z.1 ps pair ▸ st
  · intro hk
    obtain_dep ⟨n,u,p,i,nu,ui,ki⟩ := (trace.closure k).mp hk
    obtain_dep ⟨q,i',d,S,A,J,ui',row,_,id,old,_⟩ := read nu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
    exact_pack ⟨n,i,d,S,A,J,row,(old k i id).mp ki⟩
  · rintro ⟨n,i,d,S,A,J,row,ki⟩
    obtain_dep ⟨id,old,_⟩ := exactness row
    obtain_dep ⟨u,p,_,_,_,_,_,nu,ui,_⟩ := row
    exact (trace.closure k).mpr ⟨n,u,p,i,nu,ui,(old k i id).mpr ki⟩

private theorem Td_copy_union_d.unique_l (e : Extensional M) {L h T Q G B T' Q' G' B' : M.Domain}
    (a : Td_copy_union_d L h T Q G B) (b : Td_copy_union_d L h T' Q' G' B') :
    T = T' ∧ Q = Q' ∧ G = G' ∧ B = B' :=
  ⟨e.eq_of_same_members _ _ (fun r => (a.1 r).trans (b.1 r).symm),
    e.eq_of_same_members _ _ (fun r => (a.2.1 r).trans (b.2.1 r).symm),
    e.eq_of_same_members _ _ (fun r => (a.2.2.1 r).trans (b.2.2.1 r).symm),
    e.eq_of_same_members _ _ (fun r => (a.2.2.2 r).trans (b.2.2.2 r).symm)⟩

/-- 坏标记枝集按同一共用表读取；对相容运行，成员关系判定复制极限不良基。 -/
structure Td_bad_marks_d (ω L' D : M.Domain) (μ : Td_mark_context_m M) : Prop where
  path : ∀ h, M.mem h D → M.IsSetFunctionFromTo I h ω μ.Y ∧ Branch_d μ.B μ.T h
  bad : ∀ {h f B T Q G E H Q' G'}, M.IsSetFunctionFromTo I h ω μ.Y → Branch_d μ.B μ.T h →
    Td_mark_trace_d Z ω μ.L h f B T Q G E → Td_mark_work_d L' h H Q' G' T Q G E →
    It_diagram_d I ω ω T Q' G' → (M.mem h D ↔ ¬ It_wf_branch_d Z ω ω T Q' G' B)

/-- 直接从全部函数列分离真实坏标记枝。定义只读取标记所指向的有限复制。 -/
theorem td_bad_mark_set_l {ω L' : M.Domain} {μ : Td_mark_context_m M}
    (hw : M.IsOmega ω) (tree : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T)
    (lf : M.IsSetFunction I L') : ∃ D, Td_bad_marks_d Z ω L' D μ := by
  obtain_dep ⟨A,space⟩ := ZF.exists_functionSpace Z I ω μ.Y
  let ρ : Env M 4 := ⟨fun i => [μ.T,μ.B,L',ω].get i,fun _ => ω⟩
  let φ : UnarySchema 4 := { code := closedₛ td_bad_mark_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat h : φ.denote ρ h ↔ Td_bad_mark_d Z ω L' μ.B μ.T h := readₛ td_bad_mark_sat_l Z ..
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ A
  have mem h := (sep h).trans (and_congr (space h) (sat h))
  refine ⟨D,⟨fun h hh => ⟨((mem h).mp hh).1,((mem h).mp hh).2.1⟩,?_⟩⟩
  intro h f B T Q G E H Q' G' fh path trace work diagram
  have data := td_copy_union_read_l Z hw tree fh path lf trace work diagram
  constructor
  · intro hd
    obtain_dep ⟨_,_,T₀,Q₀,G₀,B₀,d,bad⟩ := (mem h).mp hd
    obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := d.unique_l Z.1 data
    exact bad
  · exact fun no => (mem h).mpr ⟨fh,path,T,Q',G',B,data,no⟩

private set_predicate Td_mark_descent_d / td_mark_descent_m (L h a) in M using Z.1 :=
  ⟪∃ T Q G B, td_copy_union_sat_l(L,h,T,Q,G,B) ∧ it_ordinal_desc_sat_l(B,Q,G,a)⟫

/-- 一张地面函数表为每个坏标记枝选择逐结点下降图，并给出整表序数上界。 -/
structure Td_bad_descents_d (ω L' D A F θ : M.Domain) (μ : Td_mark_context_m M) : Prop where
  function : M.IsSetFunctionFromTo I F D A
  ordinal : M.IsOrdinal θ
  read : ∀ {h f B T Q G E H Q' G' a}, Rd_entry_d h a F → M.IsSetFunctionFromTo I h ω μ.Y →
    Branch_d μ.B μ.T h → Td_mark_trace_d Z ω μ.L h f B T Q G E → Td_mark_work_d L' h H Q' G' T Q G E →
    It_diagram_d I ω ω T Q' G' →
    It_ordinal_desc_d B Q' G' a ∧ ∀ i x, Rd_entry_d i x a → M.mem x θ

/-- 对所有运行只作一次集合选择。每个见证仍沿共用复制的真实边下降。 -/
theorem Td_bad_marks_d.descents_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D η : M.Domain} {μ : Td_mark_context_m M}
    (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (hw : M.IsOmega ω)
    (work : Td_work_pool_d Z μ o X A π z W α t L') (empty : ∀ x, ¬ M.mem x o)
    (reg : M.IsRegularCardinal I η) (wη : M.mem ω η) (rank : V_d I η W) :
    ∃ A' F θ, Td_bad_descents_d Z ω L' D A' F θ μ := by
  have lf := work.pool.elim fun _ ⟨_,_,_,_,_,table⟩ => table.function.1
  let ρ : Env M 1 := ⟨fun _ => L',fun _ => L'⟩
  let ψ : BinarySchema 1 := { code := closedₛ td_mark_descent_m (.bound 2) (.bound 1) .newest }
  have sat h a : ψ.denote ρ h a ↔ Td_mark_descent_d L' h a := readₛ td_mark_descent_sat_l Z ..
  have total h (hh : M.mem h D) : ∃ a, ψ.denote ρ h a := by
    obtain_dep ⟨fh,path⟩ := bad.path h hh
    obtain_dep ⟨f,B,U,H,Q',G',tree,levels,tr,hist,root,cut⟩ := p.marked_run_l Z CM work empty fh path
    have no := (bad.bad fh path tr cut hist.diagram).mp hh
    obtain_dep ⟨_,_,_,descent,_,_⟩ := hist.rank_descents_l Z CM tree root levels empty reg wη rank
    obtain_dep ⟨S,A₀,F,θ,which,fn,_,rows⟩ := descent
    obtain_dep ⟨a,_,ba⟩ := fn.2.2 B ((which B).mpr ⟨tr.branch,no⟩)
    exact ⟨a,(sat h a).mpr ⟨U 0,Q',G',B,td_copy_union_read_l Z hw (p.time ▸ p.tree) fh path lf tr cut hist.diagram,(rows B a ba).1⟩⟩
  obtain_dep ⟨A',F,fn,select⟩ := ZFC.collect_choice_l I CM ψ ρ D total
  obtain_dep ⟨θ,V',rV,aV⟩ := ZF.v_cover_l I Z A'
  refine ⟨A',F,θ,⟨fn,v_ordinal_l I rV,?_⟩⟩
  intro h f B T Q G E H Q' G' a ha fh path trace cut diagram
  obtain_dep ⟨T₀,Q₀,G₀,B₀,data,desc⟩ := (sat h a).mp (select h a ha)
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := data.unique_l Z.1
    (td_copy_union_read_l Z hw (p.time ▸ p.tree) fh path lf trace cut diagram)
  have tr := v_transitive_l I rV
  have aV' := tr A' aV a (fn.output_mem_of_pairMember ha)
  exact ⟨desc,fun i x ix => ZF.v_ordinal_height_l Z rV (desc.2.1 i x ix).1 (rd_entry_transitive_l tr aV' ix).2⟩

/-- 给坏标记枝图取实际自然数子集编号。所有有限纤维使用同一份编号。 -/
theorem Td_bad_marks_d.real_codes_l {ω L' D P : M.Domain} {μ : Td_mark_context_m M}
    (bad : Td_bad_marks_d Z ω L' D μ) (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual I μ.Y ω)
    (power : M.IsPowerSetOf P ω) : M.CardinalLessOrEqual I D P := by
  obtain_dep ⟨K,pk⟩ := ZF.exists_cartesianProduct Z I ω μ.Y
  obtain_dep ⟨U,pu⟩ := ZF.exists_powerSet Z K
  obtain_dep ⟨e,ei⟩ := ZF.exists_identityBijection Z I ω
  have kk := ZF.infinite_product_l I Z hw ⟨ZF.omega_cardinal_l I Z hw,e,ei.1⟩ ⟨e,ei.1⟩ count pk
  obtain ⟨a,ai⟩ := ZF.exists_inclusionInjection Z I (fun h hh => (pu h).mpr (by
    have hf := (bad.path h hh).1
    intro r hr
    obtain_dep ⟨i,x,ix⟩ := hf.1.1 r hr
    exact (pk r).mpr ⟨i,hf.input_mem_of_pairMember ⟨r,ix,hr⟩,x,hf.output_mem_of_pairMember ⟨r,ix,hr⟩,ix⟩))
  obtain_dep ⟨k,ki⟩ := kk
  obtain_dep ⟨b,bi⟩ := ZF.power_injection_l I Z pu power ki
  exact ZF.exists_compositionInjection Z I ai bi

private set_predicate Td_mark_root_test_d / td_mark_root_test_m (L F o p a) in M using Z.1 :=
  ⟪∃ h i d T Q G B, kpair0_sat_l(p,h,i) ∧ rd_entry0_sat_l(h,d,F) ∧ td_copy_union_sat_l(L,h,T,Q,G,B) ∧
    ∀ x, rd_entry0_sat_l(i,x,d) →
      ∃ g t, it_map_sat_l(G,o,i,g) ∧ rd_entry0_sat_l(a,t,g) ∧ x ∈ t⟫

/-- 所有下降值由同一个根序数的像界住。 -/
structure Td_root_bound_d (ω o L' F γ X A π z W α : M.Domain) (μ : Td_mark_context_m M) : Prop where
  ordinal : M.IsOrdinal γ
  read : ∀ {h f B T Q G E Λ H Q' G' a i x}, Rd_entry_d h a F → Rd_entry_d i x a →
    M.IsSetFunctionFromTo I h ω μ.Y → Branch_d μ.B μ.T h →
    Td_mark_trace_d Z ω μ.L h f B T Q G E → Td_mark_work_d L' h H Q' G' T Q G E →
    Ic_history_d Z ω T Q G E Λ ω H T Q' G' → Ic_at_d H o X A π z W α →
    ∃ g t, It_map_d G' o i g ∧ Rd_entry_d γ t g ∧ M.IsOrdinal t ∧ M.mem x t

/-- 在坏枝与内部阶段的积上选取根序数。共同根秩的正则性只消费其连续统大小。 -/
theorem Td_bad_descents_d.root_bound_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ η τ : M.Domain} {μ : Td_mark_context_m M}
    (d : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (hw : M.IsOmega ω)
    (work : Td_work_pool_d Z μ o X A π z W α t L') (empty : ∀ x, ¬ M.mem x o)
    (reg : M.IsRegularCardinal I η) (wη : M.mem ω η) (rank : V_d I η W)
    (τη : M.mem τ η) (size : M.CardinalLessOrEqual I D τ) :
    ∃ γ, M.mem γ η ∧ Td_root_bound_d Z ω o L' F γ X A π z W α μ := by
  classical
  have lf := work.pool.elim fun _ ⟨_,_,_,_,_,table⟩ => table.function.1
  obtain_dep ⟨K,pk⟩ := ZF.exists_cartesianProduct Z I D ω
  let ρ : Env M 3 := ⟨fun i => [o,F,L'].get i,fun _ => o⟩
  let φ : BinarySchema 3 := { code := closedₛ td_mark_root_test_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat u a : φ.denote ρ u a ↔ Td_mark_root_test_d L' F o u a := readₛ td_mark_root_test_sat_l Z Z ..
  obtain_dep ⟨H,hH,test⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := K) (Y := η) (by
    intro u hu
    obtain_dep ⟨h,hh,i,iw,pair⟩ := (pk u).mp hu
    obtain_dep ⟨fh,path⟩ := bad.path h hh
    obtain_dep ⟨f,B,U,H,Q',G',tree,levels,tr,hist,root,cut⟩ := p.marked_run_l Z CM work empty fh path
    have data := td_copy_union_read_l Z hw (p.time ▸ p.tree) fh path lf tr cut hist.diagram
    obtain_dep ⟨b,_,hb⟩ := d.function.2.2 h hh
    by_cases hx : ∃ x, Rd_entry_d i x b
    · obtain_dep ⟨x,ix⟩ := hx
      have desc := (d.read hb fh path tr cut hist.diagram).1
      obtain_dep ⟨ox,j,Y,S,ij,code,xY⟩ := desc.2.1 i x ix
      obtain_dep ⟨_,_,_,_,cofinal,_⟩ := hist.rank_descents_l Z CM tree root levels empty reg wη rank
      obtain_dep ⟨_,_,oz,row⟩ := hist.row_l Z root
      obtain_dep ⟨_,_,R,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := row
      obtain_dep ⟨g,hg⟩ := hist.diagram.map_l Z (hist.diagram.order.root_l Z empty i iw)
      obtain_dep ⟨a,aW,oa,t,at₀,xt⟩ := cofinal o i g hg z j W R Y S oz ij mW.1.1 code x xY ox
      have aη := ZF.v_ordinal_height_l Z rank oa aW
      obtain_dep ⟨S',fn⟩ := desc.1
      have bf := (fn0_function_l (ZF.modelsKP Z) fn).1
      exact ⟨a,aη,(sat u a).mpr ⟨h,i,b,U 0,Q',G',B,pair,hb,data,
        fun y iy => ⟨g,t,hg,at₀,(bf.2 i x y ix iy) ▸ xt⟩⟩⟩
    · obtain_dep ⟨a,_,aw⟩ := hw.1.1
      exact ⟨a,reg.isCardinal.1.transitive ω wη a aw,(sat u a).mpr
        ⟨h,i,b,U 0,Q',G',B,pair,hb,data,fun x ix => (hx ⟨x,ix⟩).elim⟩⟩)
  obtain_dep ⟨ν,νη,inf,τν,wν⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wη τη wη
  obtain_dep ⟨a,ai⟩ := size
  obtain_dep ⟨b,bi⟩ := τν
  have kν := ZF.infinite_product_l I Z hw inf (ZF.exists_compositionInjection Z I ai bi) wν pk
  obtain_dep ⟨R,rR⟩ := ZF.exists_range_of_setFunction Z I hH.1 hH.2.1
  have sub : M.MemberSubset R η := fun a ha => by
    obtain_dep ⟨i,ia⟩ := (rR a).mp ha
    exact hH.output_mem_of_pairMember ia
  have hHR : M.IsSetFunctionFromTo I H K R := ⟨hH.1,hH.2.1,fun i hi => by
    obtain_dep ⟨a,_,ia⟩ := hH.2.2 i hi
    exact ⟨a,(rR a).mpr ⟨i,ia⟩,ia⟩⟩
  obtain ⟨j,ji⟩ := ZFC.surjection_bound_l I CM hHR (fun a ha => by
    obtain_dep ⟨i,ia⟩ := (rR a).mp ha
    exact ⟨i,hH.input_mem_of_pairMember ia,ia⟩)
  obtain_dep ⟨l,li⟩ := kν
  obtain_dep ⟨β,βη,upper⟩ :=
    (ZF.small_subset_bounded_l I Z reg sub νη (ZF.exists_compositionInjection Z I ji li)).exists_bound
  obtain_dep ⟨γ,γη,βγ⟩ := reg.isLimitOrdinal.2.2 β βη
  have oγ := reg.isCardinal.1.mem γη
  have γW := ZF.v_ordinal_mem_l I Z rank γη
  refine ⟨γ,γη,⟨oγ,?_⟩⟩
  intro h f B T Q G E Λ J Q' G' a i x ha ix fh path trace cut hh root
  have diagram := hh.diagram
  have desc := (d.read ha fh path trace cut diagram).1
  obtain_dep ⟨_,c,Y,S,ic,code,_⟩ := desc.2.1 i x ix
  have iw := (diagram.model_domain i).mpr ⟨c,ic⟩
  obtain_dep ⟨u,pu⟩ := (I).total h i
  have uK := (pk u).mpr ⟨h,d.function.input_mem_of_pairMember ha,i,iw,pu⟩
  obtain_dep ⟨r,rη,ur⟩ := hH.2.2 u uK
  obtain_dep ⟨h',i',a',T₀,Q₀,G₀,B₀,pu',ha',data,read⟩ := (sat u r).mp (test u r ur)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu pu'
  obtain rfl := d.function.1.2 h a a' ha ha'
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := data.unique_l Z.1
    (td_copy_union_read_l Z hw (p.time ▸ p.tree) fh path lf trace cut diagram)
  obtain_dep ⟨g,s,hg,rs,xs⟩ := read x ix
  have rγ := (upper r ((rR r).mpr ⟨u,ur⟩)).elim (fun eq => eq.symm ▸ βγ) (oγ.transitive β βγ r)
  -- 沿同一个实际根边把局部序数界抬到 γ。
  obtain_dep ⟨_,_,oz,row⟩ := hh.row_l Z root
  obtain_dep ⟨_,_,R,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := row
  obtain_dep ⟨_,_,_,_,v,V₀,_,_,_,iv,next⟩ := hh.at_l Z iw
  obtain_dep ⟨_,_,S₀,_,_,_,_,_,mV,_,source,_,_,_,_⟩ := next
  have map := diagram.elementary o i g z W R v V₀ S₀ hg oz iv mW.1 mV.1
  obtain_dep ⟨t,_,γt⟩ := map.1.1.2.2 γ γW
  have ot := map.ordinal_l Z hw (v_transitive_l I rank) source.source.transitive mW mV γt oγ
  have st := (Smap_d.member_l I Z hw mW mV map rs γt).mp rγ
  exact_pack ⟨g,t,hg,γt,ot,ot.transitive s st x xs⟩

end YesMetaZFC.SetTheory.LargeCardinal
