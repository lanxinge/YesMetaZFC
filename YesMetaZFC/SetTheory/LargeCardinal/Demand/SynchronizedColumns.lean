import YesMetaZFC.SetTheory.LargeCardinal.Demand.SynchronizedQuery

/-! # 同步词的三个实际列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Td_sync_columns_d (ω A w x h k : M.Domain) : Prop where
  real : M.IsSetFunctionFromTo I x ω ω
  mark : M.IsSetFunctionFromTo I h ω A
  number : M.IsSetFunctionFromTo I k ω ω
  rows : ∀ n a u l, Td_sync_at_d w n a u l ↔ Rd_entry_d n a x ∧ Rd_entry_d n u h ∧ Rd_entry_d n l k

private theorem td_sync_columns_l {ω A H Y w x q h k d e c b : M.Domain}
    (aux : M.IsCartesianProduct I H A ω) (letters : M.IsCartesianProduct I Y ω H)
    (fw : M.IsSetFunctionFromTo I w ω Y)
    (fx : M.IsSetFunctionFromTo I x ω ω) (fq : M.IsSetFunctionFromTo I q ω H)
    (fh : M.IsSetFunctionFromTo I h ω A) (fk : M.IsSetFunctionFromTo I k ω ω)
    (rw : ∀ p a v, M.mem p Y → KPair_d M p a v → Rd_entry_d p a d ∧ Rd_entry_d p v e)
    (rq : ∀ p u l, M.mem p H → KPair_d M p u l → Rd_entry_d p u c ∧ Rd_entry_d p l b)
    (dx : Fseq_recode_d I d w x) (eq : Fseq_recode_d I e w q)
    (ch : Fseq_recode_d I c q h) (bk : Fseq_recode_d I b q k) :
    Td_sync_columns_d Z ω A w x h k := by
  have read {n p v a u l} (np : Rd_entry_d n p w) (pv : KPair_d M p a v) (vl : KPair_d M v u l) :
      Rd_entry_d n a x ∧ Rd_entry_d n u h ∧ Rd_entry_d n l k := by
    have row := rw p a v (fw.output_mem_of_pairMember np) pv
    have nv := (eq.2 n v).mpr ⟨p,np,row.2⟩
    have col := rq v u l (fq.output_mem_of_pairMember nv) vl
    exact ⟨(dx.2 n a).mpr ⟨p,np,row.1⟩,(ch.2 n u).mpr ⟨v,nv,col.1⟩,(bk.2 n l).mpr ⟨v,nv,col.2⟩⟩
  refine ⟨fx,fh,fk,fun n a u l => ⟨?_,?_⟩⟩
  · rintro ⟨p,v,np,pv,vl⟩
    exact read np pv vl
  · rintro ⟨na,nu,nl⟩
    obtain_dep ⟨p,py,np⟩ := fw.2.2 n (fx.input_mem_of_pairMember na)
    obtain_dep ⟨a',_,v,vH,pv⟩ := (letters p).mp py
    obtain_dep ⟨u',_,l',_,vl⟩ := (aux v).mp vH
    obtain_dep ⟨na',nu',nl'⟩ := read np pv vl
    obtain rfl := fx.1.2 n a a' na na'
    obtain rfl := fh.1.2 n u u' nu nu'
    obtain rfl := fk.1.2 n l l' nl nl'
    exact ⟨p,v,np,pv,vl⟩

/-- 从实际同步图取三列，所有读取都由原配对图唯一决定。 -/
theorem Td_sync_tree_d.split_l {ω H Y F T w : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d Z ω μ p H Y F T) (fw : M.IsSetFunctionFromTo I w ω Y) :
    ∃ x h k, Td_sync_columns_d Z ω μ.Y w x h k := by
  obtain_dep ⟨d,e,fd,fe,rw⟩ := cl_pair_maps_l Z t.alphabet
  obtain_dep ⟨c,b,fc,fb,rq⟩ := cl_pair_maps_l Z t.aux
  obtain_dep ⟨x,fx,dx⟩ := ZF.fseq_compose_l I Z fd fw
  obtain_dep ⟨q,fq,eq⟩ := ZF.fseq_compose_l I Z fe fw
  obtain_dep ⟨h,fh,ch⟩ := ZF.fseq_compose_l I Z fc fq
  obtain_dep ⟨k,fk,bk⟩ := ZF.fseq_compose_l I Z fb fq
  exact ⟨x,h,k,td_sync_columns_l Z t.aux t.alphabet fw fx fq fh fk rw rq dx eq ch bk⟩

/-- 逆向把同长的三列配成一张实际图。 -/
theorem Td_sync_tree_d.join_l {ω H Y F T x h k : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d Z ω μ p H Y F T) (fx : M.IsSetFunctionFromTo I x ω ω)
    (fh : M.IsSetFunctionFromTo I h ω μ.Y) (fk : M.IsSetFunctionFromTo I k ω ω) :
    ∃ w, M.IsSetFunctionFromTo I w ω Y ∧ Td_sync_columns_d Z ω μ.Y w x h k := by
  obtain_dep ⟨c,b,fc,fb,rq⟩ := cl_pair_maps_l Z t.aux
  obtain_dep ⟨d,e,fd,fe,rw⟩ := cl_pair_maps_l Z t.alphabet
  have fn {D E F} (h : M.IsSetFunctionFromTo I F D E) := fn0_of_function_l (ZF.modelsKP Z) h
  obtain_dep ⟨q,fq,ch,bk⟩ := cl_pair_word_l Z t.aux fc fb rq (fn fh) (fn fk)
  obtain_dep ⟨w,fw,dx,eq⟩ := cl_pair_word_l Z t.alphabet fd fe rw (fn fx) (fn fq)
  exact ⟨w,fw,td_sync_columns_l Z t.aux t.alphabet fw fx fq fh fk rw rq dx eq ch bk⟩

/-- 任何同步整枝的第二列都是原标记历史树的整枝。 -/
theorem Td_sync_columns_d.mark_branch_l {ω A F L B T w x h k ζ τ J N E : M.Domain}
    (c : Td_sync_columns_d Z ω A w x h k) (t : Td_mark_tree_d Z ω F L A B T)
    (hw : M.IsOmega ω) (path : Td_sync_word_d Z ω L ζ τ J N E w) : Branch_d B T h := by
  have row {n u} (nu : Rd_entry_d n u h) : ∃ a l, Td_sync_at_d w n a u l := by
    have nw := c.mark.input_mem_of_pairMember nu
    obtain_dep ⟨a,_,na⟩ := c.real.2.2 n nw
    obtain_dep ⟨l,_,nl⟩ := c.number.2.2 n nw
    exact ⟨a,l,(c.rows n a u l).mpr ⟨na,nu,nl⟩⟩
  refine (t.branch_iff_l Z hw c.mark).mpr ⟨?_,?_⟩
  · intro n u nu
    obtain_dep ⟨a,l,h⟩ := row nu
    exact (path.1 n a u l h).1
  · intro n m u v nm nu mv
    obtain_dep ⟨a,k,h⟩ := row nu
    obtain_dep ⟨b,l,g⟩ := row mv
    exact (path.2 n m a b u v k l nm h g).1

/-- 同步查询使用的实词，恰是第一列在 n+1 上的限制。 -/
theorem Td_sync_columns_d.real_iff_l {ω A w x h k n y m : M.Domain}
    (c : Td_sync_columns_d Z ω A w x h k) (su : M.SuccessorOf m n) (mw : M.mem m ω)
    (hw : M.IsOmega ω) :
    Td_sync_real_d ω w n y ↔ M.IsRestrictionOf I y x m := by
  constructor
  · rintro ⟨m',su',fy,read⟩
    obtain rfl := su.eq Z.1 su'
    have fy' := fn0_function_l (ZF.modelsKP Z) fy
    apply (ds_restrict_iff_l I fy' c.real.1).mpr
    intro z hz
    obtain_dep ⟨j,a,pair⟩ := fy'.1.1 z hz
    obtain_dep ⟨u,l,e⟩ := read j a ⟨z,pair,hz⟩
    obtain_dep ⟨v,pair',vx⟩ := ((c.rows j a u l).mp e).1
    exact kpair_unique_l M Z.1 pair' pair ▸ vx
  · intro cut
    refine ⟨m,su,fn0_of_function_l (ZF.modelsKP Z)
      (cut.isSetFunctionFromTo c.real (hw.transitive (ZF.modelsKP Z) m mw)),?_⟩
    intro j a ja
    have jx := ((cut.2 j a).mp ja).2
    have jw := c.real.input_mem_of_pairMember jx
    obtain_dep ⟨u,_,ju⟩ := c.mark.2.2 j jw
    obtain_dep ⟨l,_,jl⟩ := c.number.2.2 j jw
    exact ⟨u,l,(c.rows j a u l).mpr ⟨jx,ju,jl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
