import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportOrdinalChart
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportInitialLimit

/-! # 实际正规首步在有限支撑极限中的位置 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

def Nm_tail_chart_d (ω κ ℓ U c X X₁ i : M.Domain) : Prop :=
  ∃ L B p F V g Y K o n j A,
    Nm_limit_frame_d Z ω κ ℓ U X L B p F V g Y K ∧
    Di_elementary_d I ω L B p F V ∧ M.IsSetFunctionFromTo I A ℓ Y ∧ Nm_ord_iter_d Z ω κ U X c ℓ B p F V g A ∧
    (∀ i j x y, M.mem i j → Rd_entry_d i x A → Rd_entry_d j y A → M.mem x y) ∧
    (∀ α d A R, M.IsLimitOrdinal α → M.mem α ℓ → Di_stage_d I B p V α d A R → Nm_ord_past_d α p F V A R) ∧
    (∀ v, ¬ M.mem v o) ∧ M.SuccessorOf n o ∧ M.mem o ℓ ∧ M.mem n ℓ ∧ M.IsSetInjectionFromTo I j X₁ Y ∧
    (∀ a b x y, Rd_entry_d a x j → Rd_entry_d b y j → (M.mem a b ↔ M.mem x y)) ∧
    (∀ x, (∃ a, Rd_entry_d a x j) ↔ ∃ a, Rd_entry_d a n p ∧ Rd_entry_d a x g) ∧
    ∀ x, (∃ v a, Rd_entry_d v a i ∧ Rd_entry_d a x j) ↔ ∃ b, Rd_entry_d b o p ∧ Rd_entry_d b x g

/-- 把真实首步坍塌的载体放入同一极限锥。图的像正是该锥的一号前缀，
此前缀的成员关系由同一商投影读取。 -/
theorem nm_support_first_limit_l (hZFC : M.Models ZFC)
    {ω κ U ℓ θ X X₁ R c r G p C T F i l : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ) (measure : Nm_measure_d κ U) (κX : M.mem κ X)
    (source : Smem_d I r X R)
    (reg : M.IsRegularCardinal I θ) (rank : V_d I θ X) (uX : M.mem U X)
    (functions : M.IsFunctionSpace I G κ X) (actual : Rp_model_d I κ X U R c G p C T)
    (collapse : Wc_graph_d C T F) (bij : M.IsSetBijectionFromTo I F C X₁)
    (fn : M.IsSetFunctionFromTo I i X X₁)
    (constant : ∀ v b, Rd_entry_d v b l ↔ M.mem v X ∧ ∃ f, M.mem f G ∧ Rs_const_d κ v f ∧ Rd_entry_d f b p)
    (step : ∀ v a, Rd_entry_d v a i ↔ M.mem v X ∧ ∃ b, Rd_entry_d v b l ∧ Rd_entry_d b a F)
    (limit : Nm_trans_limit_d Z ω κ ℓ U X) : Nm_tail_chart_d Z ω κ ℓ U r X X₁ i := by
  let kp := ZF.modelsKP Z
  obtain ⟨n,one,hn⟩ := hw.exists_ordinalOne_mem
  have ⟨o,empty,succ⟩ := one
  have ho := lim.1.empty_mem_of_nonempty kp lim.2.1 empty
  obtain ⟨m,hm,om⟩ := lim.2.2 o ho
  have nℓ := ordinal_down_l kp (KP.successor_isOrdinal kp (Structure.IsOrdinal.of_no_members empty) succ) lim.1
    (fun i hi => ((succ i).mp hi).elim (fun h => (empty i h).elim) (fun h => (Z.1.eq_of_same_members i o h).symm ▸ om)) hm
  obtain ⟨L,B,v,H,V,g,Y,K,frame⟩ := limit
  have elem := nm_limit_ordinal_elementary_l Z hZFC hw hκ wκ lim measure source frame
  obtain ⟨A₁,fa,iter,inc⟩ := nm_frame_iter_l Z hZFC hw hκ wκ lim.1 reg rank κX uX measure source frame
  have ⟨S,G₀,A,R₀,D,E,q,C₀,T₀,f,e,space,funs,terms,edge,diag,eqv,quot,_,bf,_,rel,_,raw,_,_,_,stage,_,cone,_⟩ := frame
  obtain ⟨k,ik,atom,range,zero⟩ := nm_support_one_l Z hw hκ wκ lim.1 measure empty succ hn
    (lim.1.transitive n nℓ) κX space funs terms edge diag eqv source.2 quot functions actual
  obtain ⟨h,fh,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain ⟨r,fr,cr⟩ := ZF.exists_compositionFunction Z I fh.1.1 ik.1
  obtain ⟨j,fj,cj⟩ := ZF.exists_compositionFunction Z I fr bf.1.1
  have table a x : Rd_entry_d a x j ↔ ∃ b c, Rd_entry_d b a F ∧ Rd_entry_d b c k ∧ Rd_entry_d c x f := by
    refine ⟨?_,?_⟩
    · intro ax
      obtain ⟨_,c,ac,cx⟩ := (cj a x).mp ax
      obtain ⟨_,b,ab,bc⟩ := (cr a c).mp ac
      exact ⟨b,c,(inv a b).mp ab,bc,cx⟩
    · rintro ⟨b,c,ba,bc,cx⟩
      have ha := bij.1.1.output_mem_of_pairMember ba
      exact (cj a x).mpr ⟨ha,c,(cr a c).mpr ⟨ha,b,(inv a b).mpr ba,bc⟩,cx⟩
  refine ⟨L,B,v,H,V,g,Y,K,o,n,j,A₁,frame,elem,fa,iter,inc,
    (fun _ _ _ _ hα αℓ stage => nm_frame_limit_node_l Z hw hα lim.1 αℓ frame stage),
    empty,succ,ho,nℓ,⟨fj,?_⟩,?_,?_,?_⟩
  · intro a b x ax bx
    obtain ⟨c,d,ca,cd,dx⟩ := (table a x).mp ax
    obtain ⟨u,v,ub,uv,vx⟩ := (table b x).mp bx
    have dv := bf.1.2 d v x dx vx
    have cu := ik.2 c u d cd (dv.symm ▸ uv)
    exact bij.1.1.1.2 c a b ca (cu.symm ▸ ub)
  · intro a b x y ax by₀
    obtain ⟨c,d,ca,cd,dx⟩ := (table a x).mp ax
    obtain ⟨u,v,ub,uv,vy⟩ := (table b y).mp by₀
    exact (collapse.member_l (fn0_of_function_l kp bij.1.1) bij.1.2 ca ub).symm.trans
      ((atom c u d v cd uv).trans (rel d v x y dx vy))
  · intro x
    have pref c : (∃ a, Rd_entry_d a c k) ↔ Nm_prefix_d Z ω G₀ q n c := by
      refine (range c).trans ⟨?_,?_⟩
      · rintro ⟨t,tc,f,s,ts,h⟩
        obtain ⟨u,v,i,tv,hu,hi,vs,vi⟩ := (terms t).mp (quot.projection.function.bound_l tc).1
        have e := (kpair_injective_l M tv ts).2
        exact ⟨t,⟨u,v,i,tv,hu,hi,vs.retarget_l (fun j a ja => h j a (e ▸ ja)),vi⟩,tc⟩
      · rintro ⟨t,ht,tc⟩
        obtain ⟨f,s,_,ts,_,_,fs,_⟩ := ht
        exact ⟨t,tc,f,s,ts,fun _ _ h => (fs.bound_l h).2⟩
    constructor
    · rintro ⟨a,ax⟩
      obtain ⟨b,c,_,bc,cx⟩ := (table a x).mp ax
      obtain ⟨u,un,uc⟩ := (stage n c).mpr ⟨nℓ,(pref c).mp ⟨b,bc⟩⟩
      exact ⟨u,un,(cone u x).mpr ⟨(raw.projection.bound_l uc).1,c,uc,cx⟩⟩
    · rintro ⟨u,un,ux⟩
      obtain ⟨_,c,uc,cx⟩ := (cone u x).mp ux
      obtain ⟨b,bc⟩ := (pref c).mpr ((stage n c).mp ⟨u,un,uc⟩).2
      obtain ⟨a,_,ba⟩ := bij.1.1.2.2 b (ik.1.input_mem_of_pairMember bc)
      exact ⟨a,(table a x).mpr ⟨b,c,ba,bc,cx⟩⟩
  · have seed {v a c b : M.Domain} (va : Rd_entry_d v a i) (ba : Rd_entry_d b a F) (bc : Rd_entry_d b c k) :
        ∃ t d s, Rd_entry_d t c q ∧ Nm_term_d Z ω o G₀ t ∧ KPair_d M t d s ∧ Rs_const_d S v d := by
      obtain ⟨hv,b',vb,ba'⟩ := (step v a).mp va
      obtain ⟨_,f,_,fv,fb⟩ := (constant v b').mp vb
      have eq := bij.1.2 b' b a ba' ba
      exact zero f b c v (eq ▸ fb) hv fv bc
    intro x
    constructor
    · rintro ⟨v,a,va,ax⟩
      obtain ⟨b,c,ba,bc,cx⟩ := (table a x).mp ax
      obtain ⟨t,_,_,tc,ht,_,_⟩ := seed va ba bc
      obtain ⟨u,uo,uc⟩ := (stage o c).mpr ⟨ho,t,ht,tc⟩
      exact ⟨u,uo,(cone u x).mpr ⟨(raw.projection.bound_l uc).1,c,uc,cx⟩⟩
    · rintro ⟨u,uo,ux⟩
      obtain ⟨_,c,uc,cx⟩ := (cone u x).mp ux
      obtain ⟨t,ht,tc⟩ := ((stage o c).mp ⟨u,uo,uc⟩).2
      have ⟨d,s,_,ts,_,_,fs,_⟩ := ht
      have none i b (ib : Rd_entry_d i b s) : False := empty b (fs.bound_l ib).2
      obtain ⟨P,fp,_⟩ := ZF.exists_constantFunction Z I (source := o) wκ
      obtain ⟨v,hv,ev⟩ := nm_eval_l Z space funs ht (fun _ h => h) fp (fun f r tr i b ib =>
        (none i b ((kpair_injective_l M ts tr).2.symm ▸ ib)).elim)
      obtain ⟨a,ha,va⟩ := fn.2.2 v hv
      obtain ⟨y,_,ay⟩ := fj.2.2 a ha
      obtain ⟨b,c',ba,bc,cy⟩ := (table a y).mp ay
      obtain ⟨t',d',s',tc',ht',ts',dv⟩ := seed va ba bc
      have same : Nm_cmp_d Z U D t t' := ⟨κ,measure.ultra.1.2.1,d,s,d',s',ts,ts',fun P _ _ _ x y ex ey => by
        have xv := nm_eval_unique_l Z space funs ht ex (ev.change_l ts (fun i b ib _ => (none i b ib).elim))
        obtain ⟨q,r,w,tr,wy,_⟩ := ey
        have eq := (kpair_injective_l M tr ts').1
        have wd := eq ▸ wy
        have ⟨q₀,_,_,tq,hq,_,_,_⟩ := ht'
        have dG := (kpair_injective_l M tq ts').1 ▸ hq
        have fq := (funs d').mp dG
        have yv := fq.1.2 w y v wd (dv w (fq.input_mem_of_pairMember wd))
        exact (diag x y).mpr ⟨xv.symm ▸ hv,xv.trans yv.symm⟩⟩
      have eq := (quot.projection.kernel_l Z.1 quot.equal tc tc').mpr ((eqv t t').mpr
        ⟨(quot.projection.function.bound_l tc).1,(quot.projection.function.bound_l tc').1,same⟩)
      have yx := bf.1.1.1.2 c y x (eq.symm ▸ cy) cx
      exact ⟨v,a,va,yx ▸ ay⟩

end YesMetaZFC.SetTheory.LargeCardinal
