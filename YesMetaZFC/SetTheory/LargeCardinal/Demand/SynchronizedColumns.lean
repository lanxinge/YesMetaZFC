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

private theoremₛ td_sync_columns_l {ω A H Y w x q h k d e c b}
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
    have row := rw p a v (by chaseₛ) pv
    have nv := (eq.2 n v).mpr ⟨p,np,row.2⟩
    have col := rq v u l (by chaseₛ) vl
    exact ⟨(dx.2 n a).mpr ⟨p,np,row.1⟩,(ch.2 n u).mpr ⟨v,nv,col.1⟩,(bk.2 n l).mpr ⟨v,nv,col.2⟩⟩
  refine ⟨fx,fh,fk,fun n a u l => ⟨?_,?_⟩⟩
  · rintro ⟨p,v,np,pv,vl⟩
    balance [read]
  · rintro ⟨na,nu,nl⟩
    chaseₛ [fw] at n as ⟨p,py,np⟩
    obtain_dep ⟨a',_,v,vH,pv⟩ := (letters p).mp py
    obtain_dep ⟨u',_,l',_,vl⟩ := (aux v).mp vH
    obtain_dep ⟨na',nu',nl'⟩ := read np pv vl
    obtain rfl := fx.1.2 n a a' na na'
    obtain rfl := fh.1.2 n u u' nu nu'
    obtain rfl := fk.1.2 n l l' nl nl'
    balance via []

/-- 从实际同步图取三列，所有读取都由原配对图唯一决定。 -/
theoremₛ Td_sync_tree_d.split_l {ω H Y F T w}
    {μ} {p}
    (t : Td_sync_tree_d Z ω μ p H Y F T) (fw) :
    ∃ x h k, Td_sync_columns_d Z ω μ.Y w x h k := by
  obtain_dep ⟨d,e,fd,fe,rw⟩ := cl_pair_maps_l Z t.alphabet
  obtain_dep ⟨c,b,fc,fb,rq⟩ := cl_pair_maps_l Z t.aux
  obtain_dep ⟨x,fx,dx⟩ := ZF.fseq_compose_l I Z fd fw
  obtain_dep ⟨q,fq,eq⟩ := ZF.fseq_compose_l I Z fe fw
  obtain_dep ⟨h,fh,ch⟩ := ZF.fseq_compose_l I Z fc fq
  obtain_dep ⟨k,fk,bk⟩ := ZF.fseq_compose_l I Z fb fq
  exact ⟨x,h,k,(fillₛ td_sync_columns_l via [t.aux, t.alphabet])⟩

/-- 逆向把同长的三列配成一张实际图。 -/
theoremₛ Td_sync_tree_d.join_l {ω H Y F T x h k}
    {μ} {p}
    (t fx)
    (fh : M.IsSetFunctionFromTo I h ω μ.Y) (fk) :
    ∃ w, M.IsSetFunctionFromTo I w ω Y ∧ Td_sync_columns_d Z ω μ.Y w x h k := by
  obtain_dep ⟨c,b,fc,fb,rq⟩ := cl_pair_maps_l Z t.aux
  obtain_dep ⟨d,e,fd,fe,rw⟩ := cl_pair_maps_l Z t.alphabet
  have fn {D E F} (h : M.IsSetFunctionFromTo I F D E) := fn0_of_function_l (ZF.modelsKP Z) h
  obtain_dep ⟨q,fq,ch,bk⟩ := cl_pair_word_l Z t.aux fc fb rq (fn fh) (fn fk)
  obtain_dep ⟨w,fw,dx,eq⟩ := cl_pair_word_l Z t.alphabet fd fe rw (fn fx) (fn fq)
  exact ⟨w,fw,(fillₛ td_sync_columns_l via [t.aux, t.alphabet])⟩

/-- 任何同步整枝的第二列都是原标记历史树的整枝。 -/
theoremₛ Td_sync_columns_d.mark_branch_l {ω A F L B T w x h k ζ τ J N E}
    (c : Td_sync_columns_d Z ω A w x h k) (t : Td_mark_tree_d Z ω F L A B T)
    (hw : M.IsOmega ω) (path : Td_sync_word_d Z ω L ζ τ J N E w) : Branch_d B T h := by
  have row {n u} (nu : Rd_entry_d n u h) : ∃ a l, Td_sync_at_d w n a u l := by
    chaseₛ [c.mark] as nw : M.mem n ω
    chaseₛ [c.real] at n as ⟨a,_,na⟩
    chaseₛ [c.number] at n as ⟨l,_,nl⟩
    exact ⟨a,l,(c.rows n a u l).mpr ⟨na,nu,nl⟩⟩
  refine (t.branch_iff_l Z hw c.mark).mpr ⟨?_,?_⟩
  · intro n u nu
    obtain_dep ⟨a,l,h⟩ := row nu
    balance [path.1]
  · intro n m u v nm nu mv
    obtain_dep ⟨a,k,h⟩ := row nu
    obtain_dep ⟨b,l,g⟩ := row mv
    balance [path.2]

/-- 同步查询使用的实词，恰是第一列在 n+1 上的限制。 -/
theoremₛ Td_sync_columns_d.real_iff_l {ω A w x h k n y m}
    (c) (su : M.SuccessorOf m n) (mw : M.mem m ω)
    (hw) :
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
    chaseₛ [c.real] as jw : M.mem j ω
    chaseₛ [c.mark] at j as ⟨u,_,ju⟩
    chaseₛ [c.number] at j as ⟨l,_,jl⟩
    exact ⟨u,l,(c.rows j a u l).mpr ⟨jx,ju,jl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
