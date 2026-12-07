import YesMetaZFC.SetTheory.LargeCardinal.Demand.HistoryPool
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.PrefixCheckSyntax

/-! # 所有原有限历史共用的实际有限检验表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem td_tuple_space_l {ω A : M.Domain} (hw : M.IsOmega ω)
    (count : M.CardinalLessOrEqual I A ω) (n : Nat) : ∃ D, M.CardinalLessOrEqual I D ω ∧
      ∀ p, M.mem p D ↔ ∃ v : Fin (n+1) → M.Domain, Rt_tuple_d v p ∧ ∀ i, M.mem (v i) A := by
  induction n with
  | zero =>
    exact ⟨A,count,fun p => ⟨fun hp => ⟨fun _ => p,rfl,fun _ => hp⟩,fun ⟨v,h,hv⟩ =>
      (show p = v 0 from h).symm ▸ hv 0⟩⟩
  | succ n ih =>
    obtain_dep ⟨B,cb,read⟩ := ih
    obtain_dep ⟨D,pair⟩ := ZF.exists_cartesianProduct Z I A B
    refine ⟨D,ZF.countable_product_l I Z hw count cb pair,fun p => (pair p).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,ha,b,hb,ab⟩
      obtain_dep ⟨v,hv,va⟩ := (read b).mp hb
      let w : Fin (n + 2) → M.Domain := Fin.cases a v
      refine ⟨w,⟨b,?_,?_⟩,?_⟩
      · change KPair_d M p a b
        exact ab
      · simpa only [w,Fin.cases_succ] using hv
      · exact Fin.cases ha va
    · rintro ⟨v,⟨b,ab,tail⟩,hv⟩
      exact ⟨v 0,hv 0,b,(read b).mpr ⟨_,tail,fun i => hv i.succ⟩,ab⟩

/-- 查询码的五个数字依次为有限历史、标记阶段、代表、实数位数及有限实词。 -/
set_predicate Td_node_query_d / td_node_query_m (ω o A S ζ ν τ p) in M using Z,Z.1,I :=
  ⟪∃ v : 5, rt_tuple_sat_l(v,p) ∧ ∃ s a x Q G u m,
    rd_entry0_sat_l(s,v[0] ,ζ) ∧ rd_entry0_sat_l(a,v[2] ,ν) ∧ rd_entry0_sat_l(x,v[4] ,τ) ∧
    rt_coord_sat_l[(65 : Nat),(8 : Fin 66)] (s,Q) ∧ rt_coord_sat_l[(65 : Nat),(9 : Fin 66)] (s,G) ∧
    kpair0_sat_l(u,v[1] ,a) ∧ KP.succ0_sat_l(m,v[3]) ∧ fn0_sat_l(m,ω,x) ∧
    it_prefix_check_sat_l(ω,o,Q,G,ω,A,S,x,v[3] ,u)⟫

/-- 过渡只查询较晚有限历史。阶段编号及两个对象编号由同一个池读取。 -/
set_predicate Td_link_query_d / td_link_query_m (ζ ν p) in M using Z,Z.1 :=
  ⟪∃ v : 5, rt_tuple_sat_l(v,p) ∧ ∃ s a b Q G u w,
    rd_entry0_sat_l(s,v[0] ,ζ) ∧ rd_entry0_sat_l(a,v[3] ,ν) ∧ rd_entry0_sat_l(b,v[4] ,ν) ∧
    rt_coord_sat_l[(65 : Nat),(8 : Fin 66)] (s,Q) ∧ rt_coord_sat_l[(65 : Nat),(9 : Fin 66)] (s,G) ∧
    kpair0_sat_l(u,v[1] ,a) ∧ kpair0_sat_l(w,v[2] ,b) ∧ it_prefix_edge_sat_l(Q,G,u,w)⟫

private set_predicate Td_node_bit_d / td_node_bit_m (ω o A S ζ ν τ D h k) in M using Z,Z.1 :=
  ⟪∃ p ∈ D, rd_entry0_sat_l(p,k,h) ∧ td_node_query_sat_l(ω,o,A,S,ζ,ν,τ,p)⟫

private set_predicate Td_link_bit_d / td_link_bit_m (ζ ν D h k) in M using Z,Z.1 :=
  ⟪∃ p ∈ D, rd_entry0_sat_l(p,k,h) ∧ td_link_query_sat_l(ζ,ν,p)⟫

structure Td_finite_tables_d (ω o A C ν : M.Domain) : Prop where
  tables : ∃ ζ F τ D h E,
    M.IsSetInjectionFromTo I ζ C ω ∧ Fseq_space_d I ω ω F ∧ M.IsSetInjectionFromTo I τ F ω ∧
    (∀ p, M.mem p D ↔ ∃ v : Fin 5 → M.Domain, Rt_tuple_d v p ∧ ∀ i, M.mem (v i) ω) ∧
    M.IsSetInjectionFromTo I h D ω ∧ M.MemberSubset E ω ∧
    (∀ p k, Rd_entry_d p k h → (M.mem k E ↔ Td_link_query_d Z ζ ν p)) ∧
    ∀ S₀, ∃ N, M.MemberSubset N ω ∧
      ∀ p k, Rd_entry_d p k h → (M.mem k N ↔ Td_node_query_d Z ω o A S₀ ζ ν τ p)

/-- 只用共用历史池的可数性，在地面分离两份查询实表。 -/
theorem td_finite_tables_l {ω o A C ν : M.Domain} (hw : M.IsOmega ω)
    (c : M.CardinalLessOrEqual I C ω) : Td_finite_tables_d Z ω o A C ν := by
  obtain ⟨ζ,cζ⟩ := c
  obtain_dep ⟨id,ident⟩ := ZF.exists_identityBijection Z I ω
  obtain_dep ⟨F,space,τ,fτ⟩ := ZF.fseq_countable_space_l I Z hw ⟨id,ident.1⟩
  obtain_dep ⟨D,⟨h,inj⟩,words⟩ := td_tuple_space_l Z hw ⟨id,ident.1⟩ 4
  let η : Env M 4 := ⟨fun i => [ζ,ν,D,h].get i,fun _ => ω⟩
  let ψ : UnarySchema 4 := { code := closedₛ td_link_bit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  have read k : ψ.denote η k ↔ Td_link_bit_d Z ζ ν D h k := readₛ td_link_bit_sat_l Z ..
  obtain_dep ⟨E,es⟩ := ZF.separation_exists_d Z ψ η ω
  refine_pack ⟨ζ,F,τ,D,h,E,cζ,space,fτ,words,inj,fun k hk => ((es k).mp hk).1,?_,?_⟩
  · intro p k pk
    refine (es k).trans ⟨?_,fun q => ⟨inj.1.output_mem_of_pairMember pk,(read k).mpr
      ⟨p,inj.1.input_mem_of_pairMember pk,pk,q⟩⟩⟩
    intro h
    obtain_dep ⟨p',_,p'k,q⟩ := (read k).mp h.2
    exact inj.2 p' p k p'k pk ▸ q
  · intro S₀
    let ρ : Env M 9 := ⟨fun i => [ω,o,A,S₀,ζ,ν,τ,D,h].get i,fun _ => ω⟩
    let φ : UnarySchema 9 := { code := closedₛ (td_node_bit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest) }
    have sat k : φ.denote ρ k ↔ Td_node_bit_d Z ω o A S₀ ζ ν τ D h k := readₛ td_node_bit_sat_l Z ..
    obtain_dep ⟨N,ns⟩ := ZF.separation_exists_d Z φ ρ ω
    refine ⟨N,fun k hk => ((ns k).mp hk).1,fun p k pk => (ns k).trans ⟨?_,fun q =>
      ⟨inj.1.output_mem_of_pairMember pk,(sat k).mpr ⟨p,inj.1.input_mem_of_pairMember pk,pk,q⟩⟩⟩⟩
    intro h
    obtain_dep ⟨p',_,p'k,q⟩ := (sat k).mp h.2
    exact inj.2 p' p k p'k pk ▸ q

/-- 较长运行的节点检验只依赖含该阶段的有界历史及长度 n+1 的实词。 -/
theorem td_node_query_iff_l {ω o A S C V F ζ ν τ p u σ i k n h m x x₀ s y T Q G E B : M.Domain}
    {v : Fin 66 → M.Domain}
    (states : M.IsSetInjectionFromTo I ζ C ω) (objects : M.IsSetInjectionFromTo I ν V ω)
    (words : M.IsSetInjectionFromTo I τ F ω)
    (pack : Rt_tuple_d (fun l : Fin 5 => [σ,i,k,n,h].get l) p) (tv : Rt_tuple_d v s)
    (history : Rd_entry_d s σ ζ) (value : Rd_entry_d y k ν) (digits : Rd_entry_d x₀ h τ)
    (tag : KPair_d M u i y) (hi : M.mem i (v 6)) (iw : M.mem i ω) (ib : M.mem i B)
    (cut : Td_history_cut_d T Q G E v) (succ : M.SuccessorOf m n)
    (word : Fn0_d m ω x₀) (restrict : M.IsRestrictionOf I x₀ x m) :
    Td_node_query_d Z ω o A S ζ ν τ p ↔ It_prefix_test_d Z ω o Q G B A S x n u := by
  have step (Q₀ G₀ B₀ x₁ Q₁ G₁ B₁ x₂ : M.Domain)
      (hq : ∀ a, Rd_entry_d i a Q₀ → Rd_entry_d i a Q₁)
      (hg : ∀ f, It_map_d G₀ o i f → It_map_d G₁ o i f) (hb : M.mem i B₁)
      (hd : ∀ l a, M.mem l m → Rd_entry_d l a x₂ → Rd_entry_d l a x₁)
      (h₀ : It_prefix_test_d Z ω o Q₀ G₀ B₀ A S x₁ n u) : It_prefix_test_d Z ω o Q₁ G₁ B₁ A S x₂ n u := by
    obtain_dep ⟨i',y',m',a,X,R,w,z,k',A',S',f,pair,_,ni,su,ia,mdl,znum,mk,jf,jA,jS,ys,fn,real⟩ := h₀
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
    have eq := su.eq Z.1 succ
    subst m'
    exact_pack ⟨i,y,m,a,X,R,w,z,k',A',S',f,tag,hb,ni,succ,hq a ia,mdl,znum,mk,hg f jf,jA,jS,ys,fn,
      fun l a l' a' lm la ll aa => real l a l' a' lm (hd l a lm la) ll aa⟩
  constructor
  · rintro ⟨r,rp,s',y',x',Q',G',u',m',is,iy,ix,cq,cg,up,sm,fw,test⟩
    have eq : r = (fun l : Fin 5 => [σ,i,k,n,h].get l) := rt_tuple_inj_l rp pack
    subst r
    have eq := states.2 s' s σ is history
    subst s'
    have eq := objects.2 y' y k iy value
    subst y'
    have eq := words.2 x' x₀ h ix digits
    subst x'
    have eq := kpair_unique_l M Z.1 up tag
    subst u'
    have qe := cq.read_l v tv
    have ge := cg.read_l v tv
    subst Q' G'
    exact step (v 8) (v 9) ω x₀ Q G B x (fun a => (cut.models i a hi).mpr)
      (fun f => (cut.maps o i f hi).mpr) ib (fun l a lm la => (restrict.2 l a).mpr ⟨lm,la⟩)
      ((it_prefix_check_iff_l Z ..).mp test)
  · intro test
    have test₀ := step Q G B x (v 8) (v 9) ω x₀ (fun a => (cut.models i a hi).mp)
      (fun f => (cut.maps o i f hi).mp) iw (fun l a _ la => ((restrict.2 l a).mp la).2) test
    exact_pack ⟨_,pack,s,y,x₀,v 8,v 9,u,m,history,value,digits,⟨v,tv,rfl⟩,⟨v,tv,rfl⟩,tag,succ,word,
      (it_prefix_check_iff_l Z ..).mpr test₀⟩

/-- 较长运行的边检验只读取包含目标阶段的有界历史。 -/
theorem td_link_query_iff_l {ω C V ζ ν p u w σ i j k l s a b T Q G E : M.Domain}
    {v : Fin 66 → M.Domain}
    (states : M.IsSetInjectionFromTo I ζ C ω) (objects : M.IsSetInjectionFromTo I ν V ω)
    (pack : Rt_tuple_d (fun h : Fin 5 => [σ,i,j,k,l].get h) p) (tv : Rt_tuple_d v s)
    (history : Rd_entry_d s σ ζ) (av : Rd_entry_d a k ν) (bv : Rd_entry_d b l ν)
    (uo : KPair_d M u i a) (wo : KPair_d M w j b) (hj : M.mem j (v 6))
    (cut : Td_history_cut_d T Q G E v) : Td_link_query_d Z ζ ν p ↔ It_prefix_link_d Z Q G u w := by
  have step (Q₀ G₀ Q₁ G₁ : M.Domain) (hq : ∀ c, Rd_entry_d j c Q₀ → Rd_entry_d j c Q₁)
      (hg : ∀ f, It_map_d G₀ i j f → It_map_d G₁ i j f) (link : It_prefix_link_d Z Q₀ G₀ u w) :
      It_prefix_link_d Z Q₁ G₁ u w := by
    obtain_dep ⟨i',j',a',b',f,t,c,X,R,p,q,ij,edge,at',jc,mdl,truth⟩ := link
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uo p
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M wo q
    exact_pack ⟨i,j,a,b,f,t,c,X,R,uo,wo,ij,hg f edge,at',hq c jc,mdl,truth⟩
  constructor
  · rintro ⟨r,rp,s',a',b',Q',G',u',w',is,ia,ib,cq,cg,up,wp,link⟩
    have eq : r = (fun h : Fin 5 => [σ,i,j,k,l].get h) := rt_tuple_inj_l rp pack
    subst r
    have eq := states.2 s' s σ is history
    subst s'
    have eq := objects.2 a' a k ia av
    subst a'
    have eq := objects.2 b' b l ib bv
    subst b'
    have eqU := kpair_unique_l M Z.1 up uo
    have eqW := kpair_unique_l M Z.1 wp wo
    have eQ := cq.read_l v tv
    have eG := cg.read_l v tv
    subst u' w' Q' G'
    exact step (v 8) (v 9) Q G (fun c => (cut.models j c hj).mpr) (fun f => (cut.maps i j f hj).mpr)
      ((it_prefix_edge_iff_l Z ..).mp link)
  · intro link
    have link₀ := step Q G (v 8) (v 9) (fun c => (cut.models j c hj).mp) (fun f => (cut.maps i j f hj).mp) link
    exact_pack ⟨_,pack,s,a,b,v 8,v 9,u,w,history,av,bv,⟨v,tv,rfl⟩,⟨v,tv,rfl⟩,uo,wo,
      (it_prefix_edge_iff_l Z ..).mpr link₀⟩

end YesMetaZFC.SetTheory.LargeCardinal
