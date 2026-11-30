import YesMetaZFC.SetTheory.LargeCardinal.Demand.SynchronizedChecks
import YesMetaZFC.SetTheory.LargeCardinal.Demand.Corollary712

/-! # 同步整枝与原运行中代表图的双向转换 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Td_sync_number_d / td_sync_number_m (h k n v) in M using Z.1 :=
  ⟪∃ u l p i, rd_entry0_sat_l(n,u,h) ∧ rd_entry0_sat_l(n,l,k) ∧ kpair0_sat_l(u,p,i) ∧ kpair0_sat_l(v,i,l)⟫

private structure Td_sync_numbering_d (ω h k D J : M.Domain) : Prop where
  pair : M.IsCartesianProduct I D ω ω
  function : M.IsSetFunctionFromTo I J ω D
  read : ∀ n v, Rd_entry_d n v J ↔ Td_sync_number_d h k n v

private theorem td_sync_numbering_l {ω F H h k : M.Domain} (letters : M.IsCartesianProduct I H F ω)
    (fh : M.IsSetFunctionFromTo I h ω H) (fk : M.IsSetFunctionFromTo I k ω ω) :
    ∃ D J, Td_sync_numbering_d Z ω h k D J := by
  obtain ⟨D,pair⟩ := ZF.exists_cartesianProduct Z I ω ω
  let ρ : Env M 2 := ⟨Fin.cases h (fun _ => k),fun _ => h⟩
  let φ : BinarySchema 2 := { code := closedₛ td_sync_number_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat n v : φ.denote ρ n v ↔ Td_sync_number_d h k n v := readₛ td_sync_number_sat_l Z ..
  obtain ⟨J,fJ,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := D)
    (fun n nw => by
      obtain ⟨u,uH,nu⟩ := fh.2.2 n nw
      obtain ⟨l,_,nl⟩ := fk.2.2 n nw
      obtain ⟨p,_,i,_,up⟩ := (letters u).mp uH
      obtain ⟨v,vi⟩ := (I).total i l
      exact ⟨v,(sat n v).mpr ⟨u,l,p,i,nu,nl,up,vi⟩⟩)
    (fun n _ v v' hv hv' => by
      obtain ⟨u,l,p,i,nu,nl,up,vi⟩ := (sat n v).mp hv
      obtain ⟨u',l',p',i',nu',nl',up',vi'⟩ := (sat n v').mp hv'
      obtain rfl := fh.1.2 n u u' nu nu'
      obtain rfl := fk.1.2 n l l' nl nl'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M up up'
      exact kpair_unique_l M Z.1 vi vi')
    (fun n v _ hv => by
      obtain ⟨u,l,p,i,nu,nl,up,vi⟩ := (sat n v).mp hv
      obtain ⟨p',_,i',iw,up'⟩ := (letters u).mp (fh.output_mem_of_pairMember nu)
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
    obtain ⟨_,nu,nl⟩ := (col.rows n a u l).mp row
    obtain ⟨q,_,i,_,ui⟩ := (pool.tree.alphabet u).mp (col.mark.output_mem_of_pairMember nu)
    obtain ⟨v,vi⟩ := (I).total i l
    exact ⟨q,i,v,ui,vi,(number.read n v).mpr ⟨u,l,q,i,nu,nl,ui,vi⟩⟩
  have decode {n v} (nv : Rd_entry_d n v J) :
      ∃ a u l q i, Td_sync_at_d w n a u l ∧ KPair_d M u q i ∧ KPair_d M v i l := by
    obtain ⟨u,l,q,i,nu,nl,ui,vi⟩ := (number.read n v).mp nv
    obtain ⟨a,_,na⟩ := col.real.2.2 n (col.mark.input_mem_of_pairMember nu)
    exact ⟨a,u,l,q,i,(col.rows n a u l).mpr ⟨na,nu,nl⟩,ui,vi⟩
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
    obtain ⟨i',k'',y,si',ry,yk⟩ := sr
    obtain ⟨j',l',z,tj',rz,zl⟩ := tr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M si si'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tj tj'
    exact tables.edge_iff_l Z pool objects trace col.mark ((col.rows n a u k').mp row).2.1
      ((col.rows m b v l).mp row').2.1 ui vj yk zl ry rz
  refine (t.branch_iff_l Z hw fw).trans ⟨?_,?_⟩
  · intro all
    refine ⟨number.pair,number.function,?_,?_⟩
    · intro n v nv
      obtain ⟨a,u,l,_,_,row,ui,vi⟩ := decode nv
      exact (node row ui vi).mp (all.1 n a u l row).2
    · intro n m s t r r' nm ns mt sr tr
      obtain ⟨a,u,k',_,_,row,ui,si⟩ := decode ns
      obtain ⟨b,v,l,_,_,row',vj,tj⟩ := decode mt
      exact (edge row row' ui vj si tj sr tr).mp (all.2 n m a b u v k' l nm row row').2
  · intro code
    refine ⟨?_,?_⟩
    · intro n a u l row
      obtain ⟨_,_,v,ui,vi,nv⟩ := read row
      exact ⟨mark.1 n u ((col.rows n a u l).mp row).2.1,(node row ui vi).mpr (code.row n v nv)⟩
    · intro n m a b u v k' l nm row row'
      obtain ⟨_,_,s,ui,si,ns⟩ := read row
      obtain ⟨_,_,t,vj,tj,mt⟩ := read row'
      obtain ⟨r,sr,_⟩ := code.row n s ns
      obtain ⟨r',tr,_⟩ := code.row m t mt
      exact ⟨mark.2 n m u v nm ((col.rows n a u k').mp row).2.1 ((col.rows m b v l).mp row').2.1,
        (edge row row' ui vj si tj sr tr).mpr (code.link n m s t r r' nm ns mt sr tr)⟩

/-- 同步枝保留实际图、三列以及原运行上的精确历史。 -/
def Td_sync_path_d (ω Y F U T Q G E B x h f : M.Domain) (μ : Td_mark_context_m M) : Prop :=
  ∃ w k, M.IsSetFunctionFromTo I w ω Y ∧ Branch_d F U w ∧
    Td_sync_columns_d Z ω μ.Y w x h k ∧ Td_mark_trace_d Z ω μ.L h f B T Q G E

/-- 通过的同步枝可直接提取原代表图，反向不需要原对局或额外的对象覆盖。 -/
theorem Td_sync_tree_d.tests_l (CM : M.Models ZFC) {ω o A S C V ν c X T Q G E B H Y F U x h f : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d Z ω μ p H Y F U) (tables : Td_sync_tables_d Z ω o A S C ν p)
    (hw : M.IsOmega ω) (pool : Td_mark_pool_d Z ω o c X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (path : Td_sync_path_d Z ω Y F U T Q G E B x h f μ) :
    ∃ D J, It_prefix_tests_d Z ω o Q G B A S x D J := by
  obtain ⟨w,k,fw,branch,col,trace⟩ := path
  have mh := col.mark_branch_l Z (pool.time ▸ pool.tree) hw ((t.branch_iff_l Z hw fw).mp branch)
  obtain ⟨D,J,numbers⟩ := td_sync_numbering_l Z (pool.time ▸ pool.tree.alphabet) col.mark col.number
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
  obtain ⟨h,fh,path,trace,align⟩ := pool.run_trace_l Z ff run union b code
  obtain ⟨_,e,_,fe,read⟩ := cl_pair_maps_l Z code.pair
  obtain ⟨k,fk,comp⟩ := ZF.fseq_compose_l I Z fe code.function
  obtain ⟨w,fw,col⟩ := t.join_l Z fx fh fk
  have number : Td_sync_numbering_d Z ω h k D J := by
    refine ⟨code.pair,code.function,fun n v => ⟨?_,?_⟩⟩
    · intro nv
      obtain ⟨i,_,l,_,vi⟩ := (code.pair v).mp (code.function.output_mem_of_pairMember nv)
      obtain ⟨u,uH,nu⟩ := fh.2.2 n (code.function.input_mem_of_pairMember nv)
      obtain ⟨q,_,j,_,uj⟩ := (pool.tree.alphabet u).mp uH
      have nl := (comp.2 n l).mpr ⟨v,nv,(read v i l (code.function.output_mem_of_pairMember nv) vi).2⟩
      exact ⟨u,l,q,j,nu,nl,uj,(align n u v q j i l nu nv uj vi).symm ▸ vi⟩
    · rintro ⟨u,l,q,i,nu,nl,ui,vi⟩
      obtain ⟨s,ns,sl⟩ := (comp.2 n l).mp nl
      obtain ⟨j,_,l',_,sj⟩ := (code.pair s).mp (code.function.output_mem_of_pairMember ns)
      obtain rfl := fe.1.2 s l l' sl (read s j l' (code.function.output_mem_of_pairMember ns) sj).2
      have eq := align n u s q i j l nu ns ui sj
      exact kpair_unique_l M Z.1 (eq ▸ vi) sj ▸ ns
  exact ⟨h,w,k,fw,(td_sync_branch_iff_l Z t tables hw pool objects trace fw col path number).mpr code,col,trace⟩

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
  obtain ⟨x,h,k,col⟩ := t.split_l Z fw
  have mh := col.mark_branch_l Z (pool.time ▸ pool.tree) hw ((t.branch_iff_l Z hw fw).mp path)
  obtain ⟨f,_,B,U₀,_,_,union,copy,trace⟩ := pool.copyable_run_l CM empty col.mark mh
  obtain ⟨D,J,numbers⟩ := td_sync_numbering_l Z (pool.time ▸ pool.tree.alphabet) col.mark col.number
  exact ⟨x,h,k,f,B,U₀,col,by simpa only [pool.time,pool.root] using union.tree,copy,trace,
    D,J,(td_sync_branch_iff_l Z t tables hw pool objects trace fw col mh numbers).mp path⟩

end YesMetaZFC.SetTheory.LargeCardinal
