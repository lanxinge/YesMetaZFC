import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportOrdinalChart

section _merged_0_NormalSupportInitialLimit
/-! # 同一序数迭代图在内部极限指标处的直接极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- 把同一序数有向图截到一个初段，所有函数和关系均取原图的限制。 -/
private theorem nm_ord_cut_l {ℓ L B p F V α : M.Domain}
    (sys : Di_system_d ℓ L B p F V) (oa : M.IsOrdinal α) (sub : M.MemberSubset α ℓ)
    (ord : ∀ i j, Rd_entry_d i j L ↔ M.mem i ℓ ∧ M.mem j ℓ ∧ (i = j ∨ M.mem i j)) :
    ∃ L₀ B₀ p₀ F₀ V₀, Di_system_d α L₀ B₀ p₀ F₀ V₀ ∧
      (∀ x, M.mem x B₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d x i p) ∧
      (∀ x i, Rd_entry_d x i p₀ ↔ M.mem x B₀ ∧ Rd_entry_d x i p) ∧
      (∀ x y, Rd_entry_d x y F₀ ↔ M.mem x B₀ ∧ M.mem y B₀ ∧ Rd_entry_d x y F) ∧
      ∀ x y, Rd_entry_d x y V₀ ↔ M.mem x B₀ ∧ M.mem y B₀ ∧ Rd_entry_d x y V := by
  let kp := ZF.modelsKP Z
  have restrict A T : ∃ S, ∀ x y, Rd_entry_d x y S ↔ M.mem x A ∧ M.mem y A ∧ Rd_entry_d x y T := by
    let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)}
    let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
    obtain_dep ⟨S,_,r⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ A
    exact ⟨S,fun x y => (r x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)⟩
  let ψ : UnarySchema 2 := {code := closedₛ .existsE (.conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2)))}
  let ρ : Env M 2 := ⟨Fin.cases p (fun _ => α),fun _ => α⟩
  have read x : ψ.denote ρ x ↔ ∃ i, M.mem i α ∧ Rd_entry_d x i p := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨B₀,hs⟩ := ZF.separation_exists_d Z ψ ρ B
  have tags x : M.mem x B₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d x i p :=
    (hs x).trans ⟨fun h => (read x).mp h.2,fun ⟨i,hi,xi⟩ => ⟨(sys.index.bound_l xi).1,(read x).mpr ⟨i,hi,xi⟩⟩⟩
  obtain ⟨p₀,hp⟩ := ZF.exists_restriction Z I p B₀
  let fp := fn0_function_l kp sys.index
  have fp₀ : Fn0_d B₀ α p₀ := (fn0_of_function_l kp (hp.isSetFunctionFromTo fp (fun x hx => ((hs x).mp hx).1))).retarget_l
    (fun x i xi => by
      obtain_dep ⟨j,hj,xj⟩ := (tags x).mp ((hp.2 x i).mp xi).1
      exact fp.1.2 x j i xj ((hp.2 x i).mp xi).2 ▸ hj)
  obtain ⟨L₀,l⟩ := restrict α L
  obtain ⟨F₀,f⟩ := restrict B₀ F
  obtain ⟨V₀,v⟩ := restrict B₀ V
  have refl i (hi : M.mem i α) := (l i i).mpr ⟨hi,hi,sys.order.refl i (sub i hi)⟩
  have lo : Di_order_d α L₀ := ⟨refl,fun i j k ij jk =>
    (l i k).mpr ⟨((l i j).mp ij).1,((l j k).mp jk).2.1,
      sys.order.trans i j k ((l i j).mp ij).2.2 ((l j k).mp jk).2.2⟩,fun i j ij => ⟨((l i j).mp ij).1,((l i j).mp ij).2.1⟩,
    fun i j hi hj => by
      rcases oa.wellOrder.linear.compare i hi j hj with eq | lt | gt
      · exact ⟨j,hj,(Z.1.eq_of_same_members i j eq).symm ▸ refl j hj,refl j hj⟩
      · exact ⟨j,hj,(l i j).mpr ⟨hi,hj,(ord i j).mpr ⟨sub i hi,sub j hj,Or.inr lt⟩⟩,refl j hj⟩
      · exact ⟨i,hi,refl i hi,(l j i).mpr ⟨hj,hi,(ord j i).mpr ⟨sub j hj,sub i hi,Or.inr gt⟩⟩⟩⟩
  refine_pack ⟨L₀,B₀,p₀,F₀,V₀,⟨lo,fp₀,fun x y xy => ⟨((f x y).mp xy).1,((f x y).mp xy).2.1⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,tags,hp.2,f,v⟩
  · intro x y i j xi yj xy
    exact (l i j).mpr ⟨(fp₀.bound_l xi).2,(fp₀.bound_l yj).2,
      sys.forward x y i j ((hp.2 x i).mp xi).2 ((hp.2 y j).mp yj).2 ((f x y).mp xy).2.2⟩
  · exact fun x hx => (f x x).mpr ⟨hx,hx,sys.identity x ((hs x).mp hx).1⟩
  · exact fun x y z xy yz => (f x z).mpr ⟨((f x y).mp xy).1,((f y z).mp yz).2.1,
      sys.comp x y z ((f x y).mp xy).2.2 ((f y z).mp yz).2.2⟩
  · intro x i j xi ij
    obtain_dep ⟨y,yj,xy⟩ := sys.total x i j ((hp.2 x i).mp xi).2 ((l i j).mp ij).2.2
    have hy := (tags y).mpr ⟨j,((l i j).mp ij).2.1,yj⟩
    exact ⟨y,(hp.2 y j).mpr ⟨hy,yj⟩,(f x y).mpr ⟨(fp₀.bound_l xi).1,hy,xy⟩⟩
  · exact fun x y z j yj zj xy xz => sys.unique x y z j ((hp.2 y j).mp yj).2 ((hp.2 z j).mp zj).2
      ((f x y).mp xy).2.2 ((f x z).mp xz).2.2
  · exact fun x y z i xi yi xz yz => sys.injective x y z i ((hp.2 x i).mp xi).2 ((hp.2 y i).mp yi).2
      ((f x z).mp xz).2.2 ((f y z).mp yz).2.2
  · intro x y xy
    obtain_dep ⟨hx,hy,r⟩ := (v x y).mp xy
    obtain_dep ⟨i,xi,yi⟩ := sys.locality x y r
    exact ⟨i,(hp.2 x i).mpr ⟨hx,xi⟩,(hp.2 y i).mpr ⟨hy,yi⟩⟩
  · intro x y i a b j xi yi aj bj xa yb
    exact (v x y).trans ((and_iff_right (fp₀.bound_l xi).1).trans ((and_iff_right (fp₀.bound_l yi).1).trans
      ((sys.relation x y i a b j ((hp.2 x i).mp xi).2 ((hp.2 y i).mp yi).2 ((hp.2 a j).mp aj).2
        ((hp.2 b j).mp bj).2 ((f x a).mp xa).2.2 ((f y b).mp yb).2.2).trans
        (((and_iff_right (fp₀.bound_l aj).1).trans (and_iff_right (fp₀.bound_l bj).1)).symm.trans (v a b).symm))))

noncomputable def Nm_ord_past_d (α p F V A R : M.Domain) : Prop :=
  ∃ L₀ B₀ p₀ F₀ V₀ e₀, Di_system_d α L₀ B₀ p₀ F₀ V₀ ∧ Di_limit_d B₀ p₀ F₀ V₀ e₀ A R ∧
    (∀ b, M.mem b B₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d b i p) ∧
    (∀ b i, Rd_entry_d b i p₀ ↔ M.mem b B₀ ∧ Rd_entry_d b i p) ∧
    (∀ b v, Rd_entry_d b v F₀ ↔ M.mem b B₀ ∧ M.mem v B₀ ∧ Rd_entry_d b v F) ∧
    (∀ b v, Rd_entry_d b v V₀ ↔ M.mem b B₀ ∧ M.mem v B₀ ∧ Rd_entry_d b v V) ∧
    ∀ b v, Rd_entry_d b v e₀ ↔ M.mem b B₀ ∧ M.mem v A ∧ Rd_entry_d b v F

/-- 原带标签图中的每个极限节点，沿原箭头就是所有严格前驱的直接极限。 -/
theorem nm_frame_limit_node_l {ω κ ℓ U X L B p F V g Y K α d A R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (ol : M.IsOrdinal ℓ) (hα : M.mem α ℓ)
    (frame : Nm_limit_frame_d Z ω κ ℓ U X L B p F V g Y K)
    (stage : Di_stage_d I B p V α d A R) : Nm_ord_past_d α p F V A R := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨_,G,_,_,_,_,q,C,T,_,e,_,_,_,_,_,_,_,_,_,_,_,sys,limit,_,_,ord,row,step,_,_⟩ := frame
  have sub := ol.transitive α hα
  obtain_dep ⟨L₀,B₀,p₀,F₀,V₀,cut,tags,ps,fs,vs⟩ := nm_ord_cut_l Z sys lim.1 sub ord
  let ψ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 2)) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => F),fun _ => F⟩
  have read b v : ψ.denote ρ b v ↔ M.mem v A ∧ Rd_entry_d b v F := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨e₀,fe,es⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (source := B₀) (target := A) (by
    intro b hb
    obtain_dep ⟨i,hi,bi⟩ := (tags b).mp hb
    obtain_dep ⟨v,vα,bv⟩ := sys.total b i α bi ((ord i α).mpr ⟨sub i hi,hα,Or.inr hi⟩)
    exact ⟨v,(read b v).mpr ⟨(stage.2.1 v).mpr ⟨(sys.index.bound_l vα).1,vα⟩,bv⟩⟩)
    (fun b _ u v hu hv => sys.unique b u v α ((stage.2.1 u).mp ((read b u).mp hu).1).2
      ((stage.2.1 v).mp ((read b v).mp hv).1).2 ((read b u).mp hu).2 ((read b v).mp hv).2)
    (fun b v _ h => ((read b v).mp h).1)
  have graph b v := (es b v).trans (and_congr_right fun _ => read b v)
  have idx v (hv : M.mem v A) := ((stage.2.1 v).mp hv).2
  have move {a b x y} (ab : Rd_entry_d a b F₀) (ax : Rd_entry_d a x e₀) (by₀ : Rd_entry_d b y e₀) : x = y := by
    obtain_dep ⟨_,hx,fax⟩ := (graph a x).mp ax
    obtain_dep ⟨_,hy,fby⟩ := (graph b y).mp by₀
    exact sys.unique a x y α (idx x hx) (idx y hy) fax (sys.comp a b y ((fs a b).mp ab).2.2 fby)
  refine_pack ⟨L₀,B₀,p₀,F₀,V₀,e₀,cut,⟨fn0_of_function_l kp fe,?_,?_,?_,stage.1.2.2.2,stage.1.2.2.1⟩,tags,ps,fs,vs,graph⟩
  · intro v
    refine ⟨fun hv => ?_,fun ⟨b,bv⟩ => ((graph b v).mp bv).2.1⟩
    have vα := idx v hv
    obtain_dep ⟨x,_,vx⟩ := limit.projection.2.1 v (sys.index.bound_l vα).1
    obtain_dep ⟨_,t,ht,tx⟩ := (row α x).mp ⟨v,vα,vx⟩
    obtain_dep ⟨i,hi,ht⟩ := nm_term_bound_l Z hw lim ht
    obtain_dep ⟨b,bi,bx⟩ := (row i x).mpr ⟨sub i hi,t,ht,tx⟩
    exact ⟨b,(graph b v).mpr ⟨(tags b).mpr ⟨i,hi,bi⟩,hv,
      (step b v i α x x bi vα bx vx).mpr ⟨(ord i α).mpr ⟨sub i hi,hα,Or.inr hi⟩,rfl⟩⟩⟩
  · intro a b x y ax by₀
    refine ⟨fun eq => ?_,fun ⟨u,au,bu⟩ => ?_⟩
    · obtain_dep ⟨i,u,v,ui,vi,au,bv⟩ := cut.common_l (fe.input_mem_of_pairMember ax) (fe.input_mem_of_pairMember by₀)
      obtain_dep ⟨z,hz,uz⟩ := fe.2.2 u (cut.bound a u au).2
      obtain_dep ⟨w,hw,vw⟩ := fe.2.2 v (cut.bound b v bv).2
      have zw := (move au ax uz).symm.trans (eq.trans (move bv by₀ vw))
      have uv := sys.injective u v z i ((ps u i).mp ui).2 ((ps v i).mp vi).2
        ((graph u z).mp uz).2.2 (zw.symm ▸ ((graph v w).mp vw).2.2)
      exact ⟨u,au,uv.symm ▸ bv⟩
    · obtain_dep ⟨z,_,uz⟩ := fe.2.2 u (cut.bound a u au).2
      exact (move au ax uz).trans (move bu by₀ uz).symm
  · intro a b x y ax by₀
    have same {i u v} (ui : Rd_entry_d u i p₀) (vi : Rd_entry_d v i p₀) (au : Rd_entry_d a u F₀)
        (bv : Rd_entry_d b v F₀) : Rd_entry_d x y R ↔ Rd_entry_d u v V₀ := by
      obtain_dep ⟨z,hz,uz⟩ := fe.2.2 u (cut.bound a u au).2
      obtain_dep ⟨w,hw,vw⟩ := fe.2.2 v (cut.bound b v bv).2
      have xz := move au ax uz
      have yw := move bv by₀ vw
      refine ⟨fun xy => ?_,fun uv => ?_⟩
      · have zw := ((stage.2.2 z w).mp (xz ▸ yw ▸ xy)).2.2
        exact (vs u v).mpr ⟨(cut.bound a u au).2,(cut.bound b v bv).2,
          (sys.relation u v i z w α ((ps u i).mp ui).2 ((ps v i).mp vi).2 (idx z hz) (idx w hw)
            ((graph u z).mp uz).2.2 ((graph v w).mp vw).2.2).mpr zw⟩
      · have zw := (sys.relation u v i z w α ((ps u i).mp ui).2 ((ps v i).mp vi).2 (idx z hz) (idx w hw)
          ((graph u z).mp uz).2.2 ((graph v w).mp vw).2.2).mp ((vs u v).mp uv).2.2
        exact xz.symm ▸ yw.symm ▸ (stage.2.2 z w).mpr ⟨hz,hw,zw⟩
    refine ⟨fun xy => ?_,fun ⟨i,u,v,ui,vi,au,bv,uv⟩ => (same ui vi au bv).mpr uv⟩
    obtain_dep ⟨i,u,v,ui,vi,au,bv⟩ := cut.common_l (fe.input_mem_of_pairMember ax) (fe.input_mem_of_pairMember by₀)
    exact_pack ⟨i,u,v,ui,vi,au,bv,(same ui vi au bv).mp xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_NormalSupportInitialLimit

section _merged_1_NormalSupportFirst
/-! # 实际正规首步在有限支撑极限中的位置 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def Nm_tail_chart_d (ω κ ℓ U c X X₁ i : M.Domain) : Prop :=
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
  obtain_dep ⟨n,one,hn⟩ := hw.exists_ordinalOne_mem
  have ⟨o,empty,succ⟩ := one
  have ho := lim.1.empty_mem_of_nonempty kp lim.2.1 empty
  obtain_dep ⟨m,hm,om⟩ := lim.2.2 o ho
  have nℓ := ordinal_down_l kp (KP.successor_isOrdinal kp (Structure.IsOrdinal.of_no_members empty) succ) lim.1
    (fun i hi => ((succ i).mp hi).elim (fun h => (empty i h).elim) (fun h => (Z.1.eq_of_same_members i o h).symm ▸ om)) hm
  obtain_dep ⟨L,B,v,H,V,g,Y,K,frame⟩ := limit
  have elem := nm_limit_ordinal_elementary_l Z hZFC hw hκ wκ lim measure source frame
  obtain_dep ⟨A₁,fa,iter,inc⟩ := nm_frame_iter_l Z hZFC hw hκ wκ lim.1 reg rank κX uX measure source frame
  have ⟨S,G₀,A,R₀,D,E,q,C₀,T₀,f,e,space,funs,terms,edge,diag,eqv,quot,_,bf,_,rel,_,raw,_,_,_,stage,_,cone,_⟩ := frame
  obtain_dep ⟨k,ik,atom,range,zero⟩ := nm_support_one_l Z hw hκ wκ lim.1 measure empty succ hn
    (lim.1.transitive n nℓ) κX space funs terms edge diag eqv source.2 quot functions actual
  obtain_dep ⟨h,fh,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain_dep ⟨r,fr,cr⟩ := ZF.exists_compositionFunction Z I fh.1.1 ik.1
  obtain_dep ⟨j,fj,cj⟩ := ZF.exists_compositionFunction Z I fr bf.1.1
  have table a x : Rd_entry_d a x j ↔ ∃ b c, Rd_entry_d b a F ∧ Rd_entry_d b c k ∧ Rd_entry_d c x f := by
    refine ⟨?_,?_⟩
    · intro ax
      obtain_dep ⟨_,c,ac,cx⟩ := (cj a x).mp ax
      obtain_dep ⟨_,b,ab,bc⟩ := (cr a c).mp ac
      exact ⟨b,c,(inv a b).mp ab,bc,cx⟩
    · rintro ⟨b,c,ba,bc,cx⟩
      have ha := bij.1.1.output_mem_of_pairMember ba
      exact (cj a x).mpr ⟨ha,c,(cr a c).mpr ⟨ha,b,(inv a b).mpr ba,bc⟩,cx⟩
  refine_pack ⟨L,B,v,H,V,g,Y,K,o,n,j,A₁,frame,elem,fa,iter,inc,
    (fun _ _ _ _ hα αℓ stage => nm_frame_limit_node_l Z hw hα lim.1 αℓ frame stage),
    empty,succ,ho,nℓ,⟨fj,?_⟩,?_,?_,?_⟩
  · intro a b x ax bx
    obtain_dep ⟨c,d,ca,cd,dx⟩ := (table a x).mp ax
    obtain_dep ⟨u,v,ub,uv,vx⟩ := (table b x).mp bx
    have dv := bf.1.2 d v x dx vx
    have cu := ik.2 c u d cd (dv.symm ▸ uv)
    exact bij.1.1.1.2 c a b ca (cu.symm ▸ ub)
  · intro a b x y ax by₀
    obtain_dep ⟨c,d,ca,cd,dx⟩ := (table a x).mp ax
    obtain_dep ⟨u,v,ub,uv,vy⟩ := (table b y).mp by₀
    exact (collapse.member_l (fn0_of_function_l kp bij.1.1) bij.1.2 ca ub).symm.trans
      ((atom c u d v cd uv).trans (rel d v x y dx vy))
  · intro x
    have pref c : (∃ a, Rd_entry_d a c k) ↔ Nm_prefix_d Z ω G₀ q n c := by
      refine (range c).trans ⟨?_,?_⟩
      · rintro ⟨t,tc,f,s,ts,h⟩
        obtain_dep ⟨u,v,i,tv,hu,hi,vs,vi⟩ := (terms t).mp (quot.projection.function.bound_l tc).1
        have e := (kpair_injective_l M tv ts).2
        exact ⟨t,⟨u,v,i,tv,hu,hi,vs.retarget_l (fun j a ja => h j a (e ▸ ja)),vi⟩,tc⟩
      · rintro ⟨t,ht,tc⟩
        obtain_dep ⟨f,s,_,ts,_,_,fs,_⟩ := ht
        exact_pack ⟨t,tc,f,s,ts,fun _ _ h => (fs.bound_l h).2⟩
    constructor
    · rintro ⟨a,ax⟩
      obtain_dep ⟨b,c,_,bc,cx⟩ := (table a x).mp ax
      obtain_dep ⟨u,un,uc⟩ := (stage n c).mpr ⟨nℓ,(pref c).mp ⟨b,bc⟩⟩
      exact ⟨u,un,(cone u x).mpr ⟨(raw.projection.bound_l uc).1,c,uc,cx⟩⟩
    · rintro ⟨u,un,ux⟩
      obtain_dep ⟨_,c,uc,cx⟩ := (cone u x).mp ux
      obtain_dep ⟨b,bc⟩ := (pref c).mpr ((stage n c).mp ⟨u,un,uc⟩).2
      obtain_dep ⟨a,_,ba⟩ := bij.1.1.2.2 b (ik.1.input_mem_of_pairMember bc)
      exact ⟨a,(table a x).mpr ⟨b,c,ba,bc,cx⟩⟩
  · have seed {v a c b : M.Domain} (va : Rd_entry_d v a i) (ba : Rd_entry_d b a F) (bc : Rd_entry_d b c k) :
        ∃ t d s, Rd_entry_d t c q ∧ Nm_term_d Z ω o G₀ t ∧ KPair_d M t d s ∧ Rs_const_d S v d := by
      obtain_dep ⟨hv,b',vb,ba'⟩ := (step v a).mp va
      obtain_dep ⟨_,f,_,fv,fb⟩ := (constant v b').mp vb
      have eq := bij.1.2 b' b a ba' ba
      exact zero f b c v (eq ▸ fb) hv fv bc
    intro x
    constructor
    · rintro ⟨v,a,va,ax⟩
      obtain_dep ⟨b,c,ba,bc,cx⟩ := (table a x).mp ax
      obtain_dep ⟨t,_,_,tc,ht,_,_⟩ := seed va ba bc
      obtain_dep ⟨u,uo,uc⟩ := (stage o c).mpr ⟨ho,t,ht,tc⟩
      exact ⟨u,uo,(cone u x).mpr ⟨(raw.projection.bound_l uc).1,c,uc,cx⟩⟩
    · rintro ⟨u,uo,ux⟩
      obtain_dep ⟨_,c,uc,cx⟩ := (cone u x).mp ux
      obtain_dep ⟨t,ht,tc⟩ := ((stage o c).mp ⟨u,uo,uc⟩).2
      have ⟨d,s,_,ts,_,_,fs,_⟩ := ht
      have none i b (ib : Rd_entry_d i b s) : False := empty b (fs.bound_l ib).2
      obtain_dep ⟨P,fp,_⟩ := ZF.exists_constantFunction Z I (source := o) wκ
      obtain_dep ⟨v,hv,ev⟩ := nm_eval_l Z space funs ht (fun _ h => h) fp (fun f r tr i b ib =>
        (none i b ((kpair_injective_l M ts tr).2.symm ▸ ib)).elim)
      obtain_dep ⟨a,ha,va⟩ := fn.2.2 v hv
      obtain_dep ⟨y,_,ay⟩ := fj.2.2 a ha
      obtain_dep ⟨b,c',ba,bc,cy⟩ := (table a y).mp ay
      obtain_dep ⟨t',d',s',tc',ht',ts',dv⟩ := seed va ba bc
      have same : Nm_cmp_d Z U D t t' := ⟨κ,measure.ultra.1.2.1,d,s,d',s',ts,ts',fun P _ _ _ x y ex ey => by
        have xv := nm_eval_unique_l Z space funs ht ex (ev.change_l ts (fun i b ib _ => (none i b ib).elim))
        obtain_dep ⟨q,r,w,tr,wy,_⟩ := ey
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
end _merged_1_NormalSupportFirst
