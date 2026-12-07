import YesMetaZFC.SetTheory.LargeCardinal.Demand.SynchronizedColumns
import YesMetaZFC.SetTheory.LargeCardinal.Demand.Corollary712

section _merged_0_SynchronizedChecks
/-! # 同步树的查询位与原运行的有限检验 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨q,qF,j,jw,uq⟩ := (t.alphabet u).mp (fh.output_mem_of_pairMember nu)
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
  obtain_dep ⟨na,nu,nl⟩ := (col.rows n a u l).mp row
  have nw := col.real.input_mem_of_pairMember na
  obtain_dep ⟨pF,iw⟩ := td_sync_mark_bound_l Z (pool.time ▸ pool.tree) col.mark nu up
  obtain_dep ⟨s,sC,ps⟩ := pool.table.function.2.2 p pF
  obtain_dep ⟨ib,_,v,sv,iv,cut⟩ := trace.records n u p i s nu up ps
  obtain_dep ⟨σ,σω,sσ⟩ := tables.states.1.2.2 s sC
  obtain_dep ⟨m,su,mw⟩ := hw.1.2 n nw
  obtain_dep ⟨x₀,fx₀,restrict,_⟩ := ds_prefix_l I Z hw col.real mw
  obtain_dep ⟨d,dw,xd⟩ := tables.digits.1.2.2 x₀ ((tables.words x₀).mpr ⟨m,mw,fx₀⟩)
  obtain_dep ⟨q,qv⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (fun j : Fin 5 => [σ,i,l,n,d].get j)
  have qw := (tables.tuples q).mpr ⟨_,qv,Fin.cases σω (Fin.cases iw
    (Fin.cases (col.number.output_mem_of_pairMember nl) (Fin.cases nw (Fin.cases dw (fun j => Fin.elim0 j)))))⟩
  obtain_dep ⟨j,_,qj⟩ := tables.indices.1.2.2 q qw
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
    obtain_dep ⟨w',qw',_,y,_,_,_,v',_,_,yl,_,_,_,pair,_,_,_⟩ :=
      show Td_node_query_d Z ω o A S b.ζ ν b.τ q from good
    have eq : w' = fun j => [σ,i,l,n,d].get j := rt_tuple_inj_l qw' qv
    subst w'
    exact ⟨y,v',yl,pair,(test yl pair).mp good⟩
  · rintro ⟨y,v',yl,yv,good⟩
    exact_pack ⟨p,i,s,σ,x₀,d,up,ps,sσ,(col.real_iff_l Z su mw hw).mpr restrict,xd,bit.mpr ((test yl yv).mpr good)⟩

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
  obtain_dep ⟨_,iw⟩ := td_sync_mark_bound_l Z ht fh nu up
  obtain_dep ⟨qF,jw⟩ := td_sync_mark_bound_l Z ht fh mv vq
  obtain_dep ⟨s,sC,qs⟩ := pool.table.function.2.2 q qF
  obtain_dep ⟨_,_,r,sr,jr,cut⟩ := trace.records m v q j s mv vq qs
  obtain_dep ⟨σ,σω,sσ⟩ := tables.states.1.2.2 s sC
  obtain_dep ⟨t,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (fun j' : Fin 5 => [σ,i,j,k,l].get j')
  have tD := (tables.tuples t).mpr ⟨_,tuple,Fin.cases σω (Fin.cases iw (Fin.cases jw
    (Fin.cases (objects.1.output_mem_of_pairMember yk)
      (Fin.cases (objects.1.output_mem_of_pairMember zl) (fun z => Fin.elim0 z)))))⟩
  obtain_dep ⟨d,_,td⟩ := tables.indices.1.2.2 t tD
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
    exact_pack ⟨p,i,q,j,s,σ,up,vq,qs,sσ,bit.mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_SynchronizedChecks

section _merged_1_SynchronizedProjection
/-! # 同步整枝与原运行中代表图的双向转换 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Td_sync_number_d / td_sync_number_m (h k n v) in M using Z.1 :=
  ⟪∃ u l p i, rd_entry0_sat_l(n,u,h) ∧ rd_entry0_sat_l(n,l,k) ∧ kpair0_sat_l(u,p,i) ∧ kpair0_sat_l(v,i,l)⟫

private structure Td_sync_numbering_d (ω h k D J : M.Domain) : Prop where
  pair : M.IsCartesianProduct I D ω ω
  function : M.IsSetFunctionFromTo I J ω D
  read : ∀ n v, Rd_entry_d n v J ↔ Td_sync_number_d h k n v

private theorem td_sync_numbering_l {ω F H h k : M.Domain} (letters : M.IsCartesianProduct I H F ω)
    (fh : M.IsSetFunctionFromTo I h ω H) (fk : M.IsSetFunctionFromTo I k ω ω) :
    ∃ D J, Td_sync_numbering_d Z ω h k D J := by
  obtain_dep ⟨D,pair⟩ := ZF.exists_cartesianProduct Z I ω ω
  let ρ : Env M 2 := ⟨Fin.cases h (fun _ => k),fun _ => h⟩
  let φ : BinarySchema 2 := { code := closedₛ td_sync_number_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat n v : φ.denote ρ n v ↔ Td_sync_number_d h k n v := readₛ td_sync_number_sat_l Z ..
  obtain_dep ⟨J,fJ,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := D)
    (fun n nw => by
      obtain_dep ⟨u,uH,nu⟩ := fh.2.2 n nw
      obtain_dep ⟨l,_,nl⟩ := fk.2.2 n nw
      obtain_dep ⟨p,_,i,_,up⟩ := (letters u).mp uH
      obtain_dep ⟨v,vi⟩ := (I).total i l
      exact ⟨v,(sat n v).mpr ⟨u,l,p,i,nu,nl,up,vi⟩⟩)
    (fun n _ v v' hv hv' => by
      obtain_dep ⟨u,l,p,i,nu,nl,up,vi⟩ := (sat n v).mp hv
      obtain_dep ⟨u',l',p',i',nu',nl',up',vi'⟩ := (sat n v').mp hv'
      obtain rfl := fh.1.2 n u u' nu nu'
      obtain rfl := fk.1.2 n l l' nl nl'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M up up'
      exact kpair_unique_l M Z.1 vi vi')
    (fun n v _ hv => by
      obtain_dep ⟨u,l,p,i,nu,nl,up,vi⟩ := (sat n v).mp hv
      obtain_dep ⟨p',_,i',iw,up'⟩ := (letters u).mp (fh.output_mem_of_pairMember nu)
      exact (pair v).mpr ⟨i,(kpair_injective_l M up' up).2 ▸ iw,l,fk.output_mem_of_pairMember nl,vi⟩)
  refine ⟨D,J,pair,fJ,fun n v => (read n v).trans ((and_congr_right fun _ => sat n v).trans ?_)⟩
  exact ⟨And.right,fun h => ⟨h.elim fun _ h => let ⟨_,_,_,nu,_⟩ := h; fh.input_mem_of_pairMember nu,h⟩⟩

/-- 在指定原运行和指定枝上，整棵同步树恰好检查同一份代表图。 -/
private theorem td_sync_branch_iff_l {ω o A S C V ν c X T Q G E B f H Y F U w x h k D J : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d Z ω μ p H Y F U) (tables : Td_sync_tables_d Z ω o A S C ν p)
    (hw : M.IsOmega ω) (pool : Td_mark_pool_d Z ω o c X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (trace : Td_mark_trace_d Z ω μ.L h f B T Q G E) (fw : M.IsSetFunctionFromTo I w ω Y)
    (col : Td_sync_columns_d Z ω μ.Y w x h k) (mh : Branch_d μ.B μ.T h)
    (number : Td_sync_numbering_d Z ω h k D J) :
    Branch_d F U w ↔ It_prefix_codes_d Z ω o Q G B A S x ν D J := by
  have mark := ((pool.time ▸ pool.tree).branch_iff_l Z hw col.mark).mp mh
  have read {n a u l} (row : Td_sync_at_d w n a u l) :
      ∃ q i v, KPair_d M u q i ∧ KPair_d M v i l ∧ Rd_entry_d n v J := by
    obtain_dep ⟨_,nu,nl⟩ := (col.rows n a u l).mp row
    obtain_dep ⟨q,_,i,_,ui⟩ := (pool.tree.alphabet u).mp (col.mark.output_mem_of_pairMember nu)
    obtain_dep ⟨v,vi⟩ := (I).total i l
    exact_pack ⟨q,i,v,ui,vi,(number.read n v).mpr ⟨u,l,q,i,nu,nl,ui,vi⟩⟩
  have decode {n v} (nv : Rd_entry_d n v J) :
      ∃ a u l q i, Td_sync_at_d w n a u l ∧ KPair_d M u q i ∧ KPair_d M v i l := by
    obtain_dep ⟨u,l,q,i,nu,nl,ui,vi⟩ := (number.read n v).mp nv
    obtain_dep ⟨a,_,na⟩ := col.real.2.2 n (col.mark.input_mem_of_pairMember nu)
    exact_pack ⟨a,u,l,q,i,(col.rows n a u l).mpr ⟨na,nu,nl⟩,ui,vi⟩
  have node {n a u l q i v} (row : Td_sync_at_d w n a u l) (ui : KPair_d M u q i) (vi : KPair_d M v i l) :
      Td_sync_node_d ω μ.L p.ζ p.τ p.J p.N w n u l ↔
        ∃ r, It_prefix_decode_d ν v r ∧ It_prefix_test_d Z ω o Q G B A S x n r := by
    refine (tables.node_iff_l Z hw pool objects trace col row ui).trans ⟨?_,?_⟩
    · rintro ⟨y,r,yl,iy,ok⟩
      exact ⟨r,⟨i,l,y,vi,iy,yl⟩,ok⟩
    · rintro ⟨r,⟨i',l',y,vi',iy,yl⟩,ok⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vi vi'
      exact ⟨y,r,yl,iy,ok⟩
  have edge {n m a b u v k' l q q' i j s t r r'}
      (row : Td_sync_at_d w n a u k') (row' : Td_sync_at_d w m b v l)
      (ui : KPair_d M u q i) (vj : KPair_d M v q' j)
      (si : KPair_d M s i k') (tj : KPair_d M t j l)
      (sr : It_prefix_decode_d ν s r) (tr : It_prefix_decode_d ν t r') :
      Td_sync_edge_d μ.L p.ζ p.J p.E u v k' l ↔ It_prefix_link_d Z Q G r r' := by
    obtain_dep ⟨i',k'',y,si',ry,yk⟩ := sr
    obtain_dep ⟨j',l',z,tj',rz,zl⟩ := tr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M si si'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tj tj'
    exact tables.edge_iff_l Z pool objects trace col.mark ((col.rows n a u k').mp row).2.1
      ((col.rows m b v l).mp row').2.1 ui vj yk zl ry rz
  refine (t.branch_iff_l Z hw fw).trans ⟨?_,?_⟩
  · intro all
    refine ⟨number.pair,number.function,?_,?_⟩
    · intro n v nv
      obtain_dep ⟨a,u,l,_,_,row,ui,vi⟩ := decode nv
      exact (node row ui vi).mp (all.1 n a u l row).2
    · intro n m s t r r' nm ns mt sr tr
      obtain_dep ⟨a,u,k',_,_,row,ui,si⟩ := decode ns
      obtain_dep ⟨b,v,l,_,_,row',vj,tj⟩ := decode mt
      exact (edge row row' ui vj si tj sr tr).mp (all.2 n m a b u v k' l nm row row').2
  · intro code
    refine ⟨?_,?_⟩
    · intro n a u l row
      obtain_dep ⟨_,_,v,ui,vi,nv⟩ := read row
      exact ⟨mark.1 n u ((col.rows n a u l).mp row).2.1,(node row ui vi).mpr (code.row n v nv)⟩
    · intro n m a b u v k' l nm row row'
      obtain_dep ⟨_,_,s,ui,si,ns⟩ := read row
      obtain_dep ⟨_,_,t,vj,tj,mt⟩ := read row'
      obtain_dep ⟨r,sr,_⟩ := code.row n s ns
      obtain_dep ⟨r',tr,_⟩ := code.row m t mt
      exact ⟨mark.2 n m u v nm ((col.rows n a u k').mp row).2.1 ((col.rows m b v l).mp row').2.1,
        (edge row row' ui vj si tj sr tr).mpr (code.link n m s t r r' nm ns mt sr tr)⟩

/-- 同步枝保留实际图、三列以及原运行上的精确历史。 -/
noncomputable def Td_sync_path_d (ω Y F U T Q G E B x h f : M.Domain) (μ : Td_mark_context_m M) : Prop :=
  ∃ w k, M.IsSetFunctionFromTo I w ω Y ∧ Branch_d F U w ∧
    Td_sync_columns_d Z ω μ.Y w x h k ∧ Td_mark_trace_d Z ω μ.L h f B T Q G E

/-- 通过的同步枝可直接提取原代表图，反向不需要原对局或额外的对象覆盖。 -/
theorem Td_sync_tree_d.tests_l (CM : M.Models ZFC) {ω o A S C V ν c X T Q G E B H Y F U x h f : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d Z ω μ p H Y F U) (tables : Td_sync_tables_d Z ω o A S C ν p)
    (hw : M.IsOmega ω) (pool : Td_mark_pool_d Z ω o c X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (path : Td_sync_path_d Z ω Y F U T Q G E B x h f μ) :
    ∃ D J, It_prefix_tests_d Z ω o Q G B A S x D J := by
  obtain_dep ⟨w,k,fw,branch,col,trace⟩ := path
  have mh := col.mark_branch_l Z (pool.time ▸ pool.tree) hw ((t.branch_iff_l Z hw fw).mp branch)
  obtain_dep ⟨D,J,numbers⟩ := td_sync_numbering_l Z (pool.time ▸ pool.tree.alphabet) col.mark col.number
  exact ((td_sync_branch_iff_l Z t tables hw pool objects trace fw col mh numbers).mp branch).tests_l Z CM objects

/-- 用指定原运行和代表图构造同步枝，供同一运行的共用复制读取。 -/
theorem Td_sync_tree_d.path_of_run_l {ω o A S C V ν c X B H Y F U x f R D J : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M} {V₀ : Fin 6 → M.Domain}
    (t : Td_sync_tree_d Z ω μ p H Y F U) (tables : Td_sync_tables_d Z ω o A S C ν p)
    (hw : M.IsOmega ω) (pool : Td_mark_pool_d Z ω o c X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (ff : M.IsSetFunctionFromTo I f (μ.g 0) μ.A)
    (run : Td_run_d Z μ.g μ.X μ.K μ.r μ.a f R) (union : Td_union_d Z μ.g R V₀)
    (b : It_branch_d ω (V₀ 0) B) (fx : M.IsSetFunctionFromTo I x ω ω)
    (code : It_prefix_codes_d Z ω o (V₀ 1) (V₀ 2) B A S x ν D J) :
    ∃ h, Td_sync_path_d Z ω Y F U (V₀ 0) (V₀ 1) (V₀ 2) (V₀ 3) B x h f μ := by
  obtain_dep ⟨h,fh,path,trace,align⟩ := pool.run_trace_l Z ff run union b code
  obtain_dep ⟨_,e,_,fe,read⟩ := cl_pair_maps_l Z code.pair
  obtain_dep ⟨k,fk,comp⟩ := ZF.fseq_compose_l I Z fe code.function
  obtain_dep ⟨w,fw,col⟩ := t.join_l Z fx fh fk
  have number : Td_sync_numbering_d Z ω h k D J := by
    refine ⟨code.pair,code.function,fun n v => ⟨?_,?_⟩⟩
    · intro nv
      obtain_dep ⟨i,_,l,_,vi⟩ := (code.pair v).mp (code.function.output_mem_of_pairMember nv)
      obtain_dep ⟨u,uH,nu⟩ := fh.2.2 n (code.function.input_mem_of_pairMember nv)
      obtain_dep ⟨q,_,j,_,uj⟩ := (pool.tree.alphabet u).mp uH
      have nl := (comp.2 n l).mpr ⟨v,nv,(read v i l (code.function.output_mem_of_pairMember nv) vi).2⟩
      exact_pack ⟨u,l,q,j,nu,nl,uj,(align n u v q j i l nu nv uj vi).symm ▸ vi⟩
    · rintro ⟨u,l,q,i,nu,nl,ui,vi⟩
      obtain_dep ⟨s,ns,sl⟩ := (comp.2 n l).mp nl
      obtain_dep ⟨j,_,l',_,sj⟩ := (code.pair s).mp (code.function.output_mem_of_pairMember ns)
      obtain rfl := fe.1.2 s l l' sl (read s j l' (code.function.output_mem_of_pairMember ns) sj).2
      have eq := align n u s q i j l nu ns ui sj
      exact kpair_unique_l M Z.1 (eq ▸ vi) sj ▸ ns
  exact_pack ⟨h,w,k,fw,(td_sync_branch_iff_l Z t tables hw pool objects trace fw col path number).mpr code,col,trace⟩

/-- 任一同步枝可独立恢复一棵真实可复制的迭代树及该枝上的原投影检验。 -/
theorem Td_sync_tree_d.restore_l (CM : M.Models ZFC) {ω o A S C V ν c X H Y F U w : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d (ZFC.models_zf_l CM) ω μ p H Y F U)
    (tables : Td_sync_tables_d (ZFC.models_zf_l CM) ω o A S C ν p)
    (hw : M.IsOmega ω) (pool : Td_mark_pool_d (ZFC.models_zf_l CM) ω o c X C V μ)
    (objects : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ν V ω)
    (empty : ∀ x, ¬ M.mem x o)
    (fw : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w ω Y) (path : Branch_d F U w) :
    let Z := ZFC.models_zf_l CM
    ∃ x h k f B, ∃ U₀ : Fin 6 → M.Domain, Td_sync_columns_d Z ω μ.Y w x h k ∧
      It_tree_d Z ω c ω (U₀ 0) (U₀ 1) (U₀ 2) (U₀ 3) ∧ It_copyable_d Z ω c (U₀ 0) (U₀ 1) (U₀ 2) (U₀ 3) ∧
      Td_mark_trace_d Z ω μ.L h f B (U₀ 0) (U₀ 1) (U₀ 2) (U₀ 3) ∧
      ∃ D J, It_prefix_codes_d Z ω o (U₀ 1) (U₀ 2) B A S x ν D J := by
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨x,h,k,col⟩ := t.split_l Z fw
  have mh := col.mark_branch_l Z (pool.time ▸ pool.tree) hw ((t.branch_iff_l Z hw fw).mp path)
  obtain_dep ⟨f,_,B,U₀,_,_,union,copy,trace⟩ := pool.copyable_run_l CM empty col.mark mh
  obtain_dep ⟨D,J,numbers⟩ := td_sync_numbering_l Z (pool.time ▸ pool.tree.alphabet) col.mark col.number
  exact_pack ⟨x,h,k,f,B,U₀,col,by simpa only [pool.time,pool.root] using union.tree,copy,trace,
    D,J,(td_sync_branch_iff_l Z t tables hw pool objects trace fw col mh numbers).mp path⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_SynchronizedProjection
