import YesMetaZFC.SetTheory.LargeCardinal.Demand.SynchronizedColumns

/-! # 同步树的查询位与原运行的有限检验 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem td_sync_bit_iff_l {J K D ω a b c d e q i : M.Domain}
    (inj : M.IsSetInjectionFromTo I J D ω) (tuple : Rt_tuple_d (fun v : Fin 5 => [a,b,c,d,e].get v) q)
    (qi : Rd_entry_d q i J) : Td_sync_bit_d J K a b c d e ↔ M.mem i K := by
  refine ⟨?_,fun h => ⟨q,i,tuple,qi,h⟩⟩
  rintro ⟨q',i',tuple',qi',h⟩
  obtain rfl := rt_tuple_unique_l Z.1 tuple tuple'
  exact inj.1.1.2 q i' i qi' qi ▸ h

private theorem td_sync_mark_bound_l {ω F L A B T h n u p i : M.Domain}
    (t : Td_mark_tree_d Z ω F L A B T) (fh : M.IsSetFunctionFromTo I h ω A)
    (nu : Rd_entry_d n u h) (up : KPair_d M u p i) : M.mem p F ∧ M.mem i ω := by
  obtain ⟨q,qF,j,jw,uq⟩ := (t.alphabet u).mp (fh.output_mem_of_pairMember nu)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M uq up
  exact ⟨qF,jw⟩

/-- 节点位恰好读取该标记阶段的原节点，包括编号的实际原像及全部有限实数位。 -/
theorem Td_sync_tables_d.node_iff_l {ω o A S C V ν c X T Q G E B f w x h k n a u l p i : M.Domain}
    {μ : Td_mark_context_m M} {b : Td_sync_tables_m M}
    (tables : Td_sync_tables_d Z ω o A S C ν b) (hw : M.IsOmega ω)
    (pool : Td_mark_pool_d Z ω o c X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (trace : Td_mark_trace_d Z ω μ.L h f B T Q G E)
    (col : Td_sync_columns_d Z ω μ.Y w x h k) (row : Td_sync_at_d w n a u l) (up : KPair_d M u p i) :
    Td_sync_node_d ω μ.L b.ζ b.τ b.J b.N w n u l ↔
      ∃ y v, Rd_entry_d y l ν ∧ KPair_d M v i y ∧ It_prefix_test_d Z ω o Q G B A S x n v := by
  obtain ⟨na,nu,nl⟩ := (col.rows n a u l).mp row
  have nw := col.real.input_mem_of_pairMember na
  obtain ⟨pF,iw⟩ := td_sync_mark_bound_l Z (pool.time ▸ pool.tree) col.mark nu up
  obtain ⟨s,sC,ps⟩ := pool.table.function.2.2 p pF
  obtain ⟨ib,_,v,sv,iv,cut⟩ := trace.records n u p i s nu up ps
  obtain ⟨σ,σω,sσ⟩ := tables.states.1.2.2 s sC
  obtain ⟨m,su,mw⟩ := hw.1.2 n nw
  obtain ⟨x₀,fx₀,restrict,_⟩ := ds_prefix_l I Z hw col.real mw
  obtain ⟨d,dw,xd⟩ := tables.digits.1.2.2 x₀ ((tables.words x₀).mpr ⟨m,mw,fx₀⟩)
  obtain ⟨q,qv⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (fun j : Fin 5 => [σ,i,l,n,d].get j)
  have qw := (tables.tuples q).mpr ⟨_,qv,Fin.cases σω (Fin.cases iw
    (Fin.cases (col.number.output_mem_of_pairMember nl) (Fin.cases nw (Fin.cases dw (fun j => Fin.elim0 j)))))⟩
  obtain ⟨j,_,qj⟩ := tables.indices.1.2.2 q qw
  have test {y v'} (yl : Rd_entry_d y l ν) (yv : KPair_d M v' i y) :
      Td_node_query_d Z ω o A S b.ζ ν b.τ q ↔ It_prefix_test_d Z ω o Q G B A S x n v' :=
    td_node_query_iff_l Z tables.states objects tables.digits qv sv sσ yl xd yv iv iw ib cut su
      (fn0_of_function_l (ZF.modelsKP Z) fx₀) restrict
  have bit := (td_sync_bit_iff_l Z tables.indices qv qj).trans (tables.node q j qj)
  constructor
  · rintro ⟨p',i',s',σ',x',d',up',ps',sσ',real,xd',b'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M up up'
    obtain rfl := pool.table.function.1.2 p s s' ps ps'
    obtain rfl := tables.states.1.1.2 s σ σ' sσ sσ'
    obtain rfl := restrict.eq Z.1 ((col.real_iff_l Z su mw hw).mp real)
    obtain rfl := tables.digits.1.1.2 x₀ d d' xd xd'
    have good := bit.mp b'
    obtain ⟨w',qw',_,y,_,_,_,v',_,_,yl,_,_,_,pair,_,_,_⟩ :=
      show Td_node_query_d Z ω o A S b.ζ ν b.τ q from good
    have eq : w' = fun j => [σ,i,l,n,d].get j := rt_tuple_inj_l qw' qv
    subst w'
    exact ⟨y,v',yl,pair,(test yl pair).mp good⟩
  · rintro ⟨y,v',yl,yv,good⟩
    exact ⟨p,i,s,σ,x₀,d,up,ps,sσ,(col.real_iff_l Z su mw hw).mpr restrict,xd,bit.mpr ((test yl yv).mpr good)⟩

/-- 过渡位只用较晚历史读取原嵌入。早晚两个代表均使用同一对象单射。 -/
theorem Td_sync_tables_d.edge_iff_l {ω o A S C V ν c X T Q G E B f h n m u v p q i j k l y z a b : M.Domain}
    {μ : Td_mark_context_m M} {e : Td_sync_tables_m M}
    (tables : Td_sync_tables_d Z ω o A S C ν e)
    (pool : Td_mark_pool_d Z ω o c X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (trace : Td_mark_trace_d Z ω μ.L h f B T Q G E)
    (fh : M.IsSetFunctionFromTo I h ω μ.Y) (nu : Rd_entry_d n u h) (mv : Rd_entry_d m v h)
    (up : KPair_d M u p i) (vq : KPair_d M v q j) (yk : Rd_entry_d y k ν) (zl : Rd_entry_d z l ν)
    (ay : KPair_d M a i y) (bz : KPair_d M b j z) :
    Td_sync_edge_d μ.L e.ζ e.J e.E u v k l ↔ It_prefix_link_d Z Q G a b := by
  have ht := pool.time ▸ pool.tree
  obtain ⟨_,iw⟩ := td_sync_mark_bound_l Z ht fh nu up
  obtain ⟨qF,jw⟩ := td_sync_mark_bound_l Z ht fh mv vq
  obtain ⟨s,sC,qs⟩ := pool.table.function.2.2 q qF
  obtain ⟨_,_,r,sr,jr,cut⟩ := trace.records m v q j s mv vq qs
  obtain ⟨σ,σω,sσ⟩ := tables.states.1.2.2 s sC
  obtain ⟨t,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (fun j' : Fin 5 => [σ,i,j,k,l].get j')
  have tD := (tables.tuples t).mpr ⟨_,tuple,Fin.cases σω (Fin.cases iw (Fin.cases jw
    (Fin.cases (objects.1.output_mem_of_pairMember yk)
      (Fin.cases (objects.1.output_mem_of_pairMember zl) (fun z => Fin.elim0 z)))))⟩
  obtain ⟨d,_,td⟩ := tables.indices.1.2.2 t tD
  have bit := (td_sync_bit_iff_l Z tables.indices tuple td).trans ((tables.edge t d td).trans
    (td_link_query_iff_l Z tables.states objects tuple sr sσ yk zl ay bz jr cut))
  constructor
  · rintro ⟨p',i',q',j',s',σ',up',vq',qs',sσ',b'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M up up'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vq vq'
    obtain rfl := pool.table.function.1.2 q s s' qs qs'
    obtain rfl := tables.states.1.1.2 s σ σ' sσ sσ'
    exact bit.mp b'
  · intro h
    exact ⟨p,i,q,j,s,σ,up,vq,qs,sσ,bit.mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
