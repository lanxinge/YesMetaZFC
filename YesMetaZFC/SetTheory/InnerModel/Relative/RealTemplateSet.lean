import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedMap
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import YesMetaZFC.Model.SetTheory.Internal.TruthImage
import YesMetaZFC.Model.SetTheory.Images.RealSequenceImage

section _merged_0_RealTemplateQuery
/-! # 全部有限模板共用的实际查询谓词 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Rt_assign_d / rt_assign_m (ω B A X o n s f) in M using I, (Extensional M) :=
  ⟪∃ k m t u, KP.succ0_sat_l(k,n) ∧ KP.succ0_sat_l(m,k) ∧ m ∈ ω ∧
    Cons_d(o,B,s,t) ∧ Cons_d(o,A,t,u) ∧ Fn0_d(m,X,u) ∧ Senv_fill_d(ω,B,m,u,f)⟫

set_predicate Rt_payload_d / rt_payload_m (o b p) in M using (Extensional M) :=
  ⟪∃ v, kpair0_sat_l(v,o,b) ∧ Formula.satisfies_isSingleton_iff(p,v)⟫

set_predicate Rt_query_d / rt_query_m (ω B A X c o r) in M using I, (Extensional M) :=
  ⟪∃ j a n p b s f, Rc_read_d(ω,r,j) ∧ Mc_task_d(j,a,n,p) ∧ n ∈ ω ∧ Rt_payload_d(o,b,p) ∧
    b ∈ B ∧ Fn0_d(n,B,s) ∧ Rs_code_d(ω,s,b) ∧ Rt_assign_d(ω,B,A,X,o,n,s,f) ∧ Satisfies_d(ω,c,a,f)⟫

end

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

theorem rt_assign_exists_l {ω B A X o n s : M.Domain} (hw : M.IsOmega ω)
    (aX : M.mem A X) (bX : M.mem B X) (sub : M.MemberSubset B X)
    (empty : Num_d 0 o) (nw : M.mem n ω) (fs : M.IsSetFunctionFromTo I s n B) :
    ∃ f, Rt_assign_d I ω B A X o n s f := by
  let kp := ZF.modelsKP z
  obtain_dep ⟨k,t,kw,ss,ft,bt⟩ := cons_exists_l I z hw empty bX nw (fs.mono_target_l I sub)
  obtain_dep ⟨m,u,mw,sk,fu,au⟩ := cons_exists_l I z hw empty aX kw ft
  obtain_dep ⟨f,fill,_⟩ := senv_fill_exists_l I z (ω := ω) fu bX
  exact_pack ⟨f,k,m,t,u,ss,sk,mw,bt,au,fn0_of_function_l kp fu,fill⟩

private theorem rt_assign_unique_l {ω B A X o n s f g : M.Domain}
    (h : Rt_assign_d I ω B A X o n s f) (h' : Rt_assign_d I ω B A X o n s g) : f = g := by
  obtain_dep ⟨k,m,t,u,ss,sk,_,bt,au,_,fill⟩ := h
  obtain_dep ⟨k',m',t',u',ss',sk',_,bt',au',_,fill'⟩ := h'
  have eqk := ss.eq z.1 ss'
  subst k'
  have eqm := sk.eq z.1 sk'
  subst m'
  have eqt := cons_unique_l I z.1 bt bt'
  subst t'
  have equ := cons_unique_l I z.1 au au'
  subst u'
  exact senv_fill_unique_l I z.1 fill fill'

/-- 填充不改变任何已有实数槽，也不把绑定变量当作输入坐标。 -/
theorem Rt_assign_d.read_l {ω B A X o n s f : M.Domain} {d : Nat} {v : Fin d → M.Domain}
    (h : Rt_assign_d I ω B A X o n s f) (hw : M.IsOmega ω) (bX : M.mem B X)
    (empty : Num_d 0 o) (s₀ : Wt_seq_d I v s) :
    M.IsSetFunctionFromTo I f ω X ∧
      ∀ i : Fin (d+2), ∀ j, Num_d i.val j → Rd_entry_d j (rt_arguments_l A B v i) f := by
  let kp := ZF.modelsKP z
  obtain_dep ⟨k,m,t,u,_,_,mw,bt,au,fu,fill⟩ := h
  have push {t u a x j : M.Domain} {l : Nat} (c : Cons_d I o a t u)
      (hj : Num_d (l+1) j) (ih : ∀ i, Num_d l i → Rd_entry_d i x t) : Rd_entry_d j x u := by
    obtain_dep ⟨i,hi,js⟩ := hj
    exact (c.2 j x).mpr (.inr ⟨i,ih i hi,js⟩)
  have front {t u a j : M.Domain} (c : Cons_d I o a t u) (hj : Num_d 0 j) : Rd_entry_d j a u :=
    (c.2 j a).mpr (.inl ⟨num_unique_l z.1 hj empty,rfl⟩)
  have rows (i : Fin (d+2)) : ∀ j, Num_d i.val j → Rd_entry_d j (rt_arguments_l A B v i) u := by
    refine Fin.cases (fun j hj => ?_) (Fin.cases (fun j hj => ?_) (fun l j hj => ?_)) i
    · exact front au hj
    · exact push au hj (fun _ => front bt)
    · exact push au hj (fun j hj => push bt hj (fun i hi => (s₀.entries i (v l)).mpr ⟨l,hi,rfl⟩))
  refine ⟨fill.function_l I (fn0_function_l kp fu) bX,fun i j nj => ?_⟩
  have ju := rows i j nj
  have jm := (fu.bound_l ju).1
  exact (fill.2 j _).mpr ⟨hw.transitive kp m mw j jm,.inl ⟨jm,ju⟩⟩

/-- 固定实际根、规范载荷与赋值后，所有存在见证给同一个真假答案。 -/
theorem rt_query_exact_l {ω B A X c o r j a n p b s f : M.Domain}
    (ba : Baire_d I ω B) (read : Rc_read_d I ω r j)
    (task : Mc_task_d I j a n p) (nw : M.mem n ω) (payload : Rt_payload_d o b p) (bB : M.mem b B)
    (fs : Fn0_d n B s) (pack : Rs_code_d I ω s b) (fill : Rt_assign_d I ω B A X o n s f) :
    Rt_query_d I ω B A X c o r ↔ Satisfies_d I ω c a f := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨j',a',n',p',b',s',f',read',task',_,pB,_,ft,code,fill',truth⟩
    have ej := read.unique_l z read'
    subst j'
    obtain ⟨rfl,rfl,rfl⟩ := task.unique_l I task'
    obtain_dep ⟨v,pv,ps⟩ := payload
    obtain_dep ⟨v',pv',ps'⟩ := pB
    have eq := ((ps' v).mp ((ps v).mpr rfl))
    subst v'
    have eb := (kpair_injective_l M pv pv').2
    subst b'
    have es := rs_code_unique_l z ba (fn0_function_l kp fs) (fn0_function_l kp ft) pack code
    subst s'
    exact rt_assign_unique_l z fill fill' ▸ truth
  · exact fun h => ⟨j,a,n,p,b,s,f,read,task,nw,payload,bB,fs,pack,fill,h⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
end _merged_0_RealTemplateQuery

section _merged_1_RealTemplateSet
/-! # 一份相对构造实数集判定全部有限模板 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 每个模板固定一张同长前缀函数。它读取有限实参数列的规范载荷，
    所有模板的输出都交给同一个实际真值集合。 -/
noncomputable def Rt_codes_d (I : kpair_convention_l.Interpretation M) (ω B A D : M.Domain) : Prop :=
  ∃ V o d n E G, V_d I ω V ∧ M.mem o ω ∧ Num_d 0 o ∧ M.IsSingletonOf d o ∧ Rc_index_d I ω V n E G ∧
  ∀ k (φ : Rt_form_m k), ∃ c e g, M.mem c V ∧ M.IsSingletonOf e c ∧ M.IsSetFunctionFromTo I g B B ∧
    (∀ b y, Rd_entry_d b y g ↔ M.mem b B ∧ ∃ j, Rc_task_code_d I ω o c d e E G b y j) ∧
    (∀ x x' y y' h, Rd_entry_d x y g → Rd_entry_d x' y' g → M.mem h ω →
      (∀ i, M.mem i h → ∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v x') →
      ∀ i, M.mem i h → ∀ v, Rd_entry_d i v y ↔ Rd_entry_d i v y') ∧
    ∀ v : Fin k → M.Domain, (∀ i, M.mem (v i) B) → ∃ s b, Wt_seq_d I v s ∧ M.mem b B ∧ Rs_pack_d I ω s b ∧
      ∀ r, Rd_entry_d b r g → (M.mem r D ↔ Rt_truth_d A B φ v)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 相对模型内一次分离得到统一真值集。每个有限模板的代码在其输入之前固定，
    参数变动只改变规范载荷；真实量词域通过满成员包含读取。 -/
theorem rt_query_set_l {ω B K A : M.Domain} (ba : Baire_d I ω B) (tc : Tc_d B K)
    (hA : La_d K A) : ∃ D, La_d K D ∧ M.MemberSubset D B ∧ Rt_codes_d I ω B A D := by
  let z := ZFC.models_zf_l CM
  let hK := ZF.models_kpi_l z
  let N := la_model_l K hK
  let zN := la_model_zf_l K z tc.1
  let kpN := ZF.modelsKP zN
  let J := kp_pair_l kpN
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (a : N.Domain) (x : M.Domain) : M.mem x (e a) ↔ ∃ b, N.mem b a ∧ e b = x :=
    ⟨fun h => ⟨⟨x,la_transitive_l K hK tc.1 a.property h⟩,h,rfl⟩,fun ⟨b,hb,h⟩ => h ▸ hb⟩
  let ωN : N.Domain := ⟨ω,la_ordinal_l K hK tc.1 (ba.1.isOrdinal (ZF.modelsKP z))⟩
  let BN : N.Domain := ⟨B,lr_reals_in_seed_l z ⟨ba,tc⟩⟩
  let AN : N.Domain := ⟨A,hA⟩
  have hwN : N.IsOmega ωN := la_omega_l K z tc.1 ba.1
  have baN : Baire_d J ωN BN := ⟨hwN,fun f => (ba.2 f.val).trans (la_function_l K z tc.1 ωN ωN f).symm⟩
  obtain_dep ⟨α,X,layer,contains⟩ := la_finite_bound_l K hK (Fin.cases A (fun _ : Fin 1 => B))
    (Fin.cases hA (fun _ : Fin 1 => BN.property))
  let XN : N.Domain := ⟨X,la_layer_l K hK layer⟩
  have aX : N.mem AN XN := contains 0
  have bX : N.mem BN XN := contains 1
  have trN : N.TransitiveSet XN := fun a ha b hb => ja_transitive_l K hK tc.1 layer.2 a.val ha b.val hb
  obtain_dep ⟨c,R,model,mem⟩ := smdl_membership_l J zN ⟨BN,bX⟩
  have src : Smem_d J c XN R := ⟨model,mem⟩
  obtain_dep ⟨o,empty,ow⟩ := hwN.1.1
  let ρ : Env N 6 := ⟨fun i => [ωN,BN,AN,XN,c,o].get i,fun _ => o⟩
  let ψ : UnarySchema 6 := {code := closedₛ rt_query_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d zN ψ ρ BN
  have accept (r : N.Domain) : N.mem r D ↔ N.mem r BN ∧ Rt_query_d J ωN BN AN XN c o r :=
    (sep r).trans (and_congr_right fun _ => readₛ rt_query_sat_l J zN.1 ..)
  let kp := ZF.modelsKP z
  have em {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have emptyM := image_num_l e ei ef zN.1 z.1 (show Num_d 0 o from empty)
  have owM : M.mem (e o) ω := em.mpr ow
  obtain_dep ⟨V,rV⟩ := ZF.v_exists_l I z (ba.1.isOrdinal kp)
  obtain_dep ⟨_,G,L,index⟩ := rc_index_exists_l CM ba.1 rV owM
  obtain ⟨o₁,so⟩ := KP.exists_singleton kp (e o)
  have lim : M.IsLimitOrdinal ω := ⟨ba.1.isOrdinal kp,⟨e o,owM⟩,fun n nw => by
    obtain_dep ⟨s,ns,sw⟩ := ba.1.1.2 n nw
    exact ⟨s,sw,ns.predecessor_mem⟩⟩
  refine ⟨D.val,D.property,fun x hx => ?_,?_⟩
  · obtain ⟨x',hx',rfl⟩ := (ef D x).mp hx
    exact ((accept x').mp hx').1
  · refine_pack ⟨V,e o,o₁,_,G,L,rV,owM,emptyM,so,index,fun d φ => ?_⟩
    obtain_dep ⟨a,k,F,i,program,truth⟩ := rt_form_code_l zN hwN src trN aX bX φ
    obtain_dep ⟨n,nd⟩ := num_exists_l kpN d
    have nw := num_mem_l zN.1 hwN nd
    have programM : Sformula_d I ω (e a) (e k) (e F) (e i) :=
      ⟨image_kpair_l e ef program.1,
        (Internal.image_sfm_l e ei ef zN z hwN ba.1).mp program.2.1,em.mpr program.2.2⟩
    obtain_dep ⟨t,ta⟩ := J.total a n
    have taM := image_kpair_l e ef ta
    have aV := sformula_finite_rank_l z ba.1 rV programM
    have tV := ZF.v_kpair_mem_l z lim rV aV (ZF.v_ordinal_mem_l I z rV (em.mpr nw)) taM
    obtain ⟨t₁,st⟩ := KP.exists_singleton kp (e t)
    obtain_dep ⟨g,fn,read,lip⟩ := rc_task_map_l z ba rV owM emptyM tV so st index
    refine_pack ⟨e t,t₁,g,tV,st,fn,read,fun x x' y y' h xy xy' => lip x x' y y' xy xy' h,fun v vB => ?_⟩
    let vN (i : Fin d) : N.Domain := ⟨v i,la_transitive_l K hK tc.1 BN.property (vB i)⟩
    obtain_dep ⟨s,ss⟩ := wt_seq_exists_l J kpN vN
    have fs : N.IsSetFunctionFromTo J s n BN := ss.function_l J kpN nd (fun i => vB i)
    obtain_dep ⟨b,bB,pack,code⟩ := rs_pack_exists_l zN baN nw fs
    obtain_dep ⟨f,fill⟩ := rt_assign_exists_l zN hwN aX bX (fun _ h => trN BN bX _ h) empty nw fs
    obtain_dep ⟨ff,rows⟩ := fill.read_l zN hwN bX empty ss
    have result := (truth vN f (fun i => trN BN bX _ (vB i)) ff rows).trans
      (rt_truth_image_l zN.1 z.1 e ei ef φ AN BN vN)
    have packM := pack.image_l zN z e ei ef baN fs
    have bB₀ : M.mem (e b) B := bB
    have num {l : Nat} {x : N.Domain} (hx : Num_d l x) := image_num_l e ei ef zN.1 z.1 hx
    have en := image_entry_iff_l e ei ef (KP.exists_pair kpN) z.1
    have seqM : Wt_seq_d I v (e s) := by
      have fi := image_function_l (hEN := z.1) (hPN := KP.exists_pair kp) e ei ef fs
      refine ⟨fi.1.1,fun i a => ⟨?_,?_⟩⟩
      · intro ia
        obtain_dep ⟨j,x,edge,rfl,rfl⟩ := (image_entries_l e ef fs.1.1 i a).mp ia
        obtain ⟨l,jl,rfl⟩ := (ss.entries j x).mp edge
        exact ⟨l,num jl,rfl⟩
      · rintro ⟨l,il,rfl⟩
        obtain_dep ⟨j,jl⟩ := num_exists_l kpN l.val
        exact num_unique_l z.1 (num jl) il ▸ (en j (vN l) s).mp ((ss.entries j (vN l)).mpr ⟨l,jl,rfl⟩)
    refine_pack ⟨e s,e b,seqM,bB₀,packM,fun r br => ?_⟩
    obtain_dep ⟨h,pair⟩ := J.total o b
    obtain_dep ⟨p,ps⟩ := KP.exists_singleton kpN h
    obtain_dep ⟨j,jt⟩ := J.total t p
    have pay : Rt_payload_d o b p := ⟨h,pair,ps⟩
    have singleton : M.IsSingletonOf (e p) (e h) := by
      intro x
      constructor
      · intro hx
        obtain ⟨x',hx',rfl⟩ := (ef p x).mp hx
        exact congrArg e ((ps x').mp hx')
      · rintro rfl
        exact em.mpr ((ps h).mpr rfl)
    obtain_dep ⟨p',j',y,hp',hj',root⟩ := rc_task_code_l z ba.1 rV owM emptyM tV so st index
      (fn0_of_function_l kp ((ba.2 (e b)).mp bB₀))
    have ep := (rc_singleton_seq_l z emptyM (image_kpair_l e ef pair) singleton).unique_l I z.1 hp'
    subst p'
    have ej := kpair_unique_l M z.1 (image_kpair_l e ef jt) hj'
    subst j'
    have by₀ := (read (e b) y).mpr ⟨bB₀,e j,root⟩
    have ry := fn.1.2 _ _ _ br by₀
    subst r
    let yN : N.Domain := ⟨y,la_transitive_l K hK tc.1 BN.property (fn.output_mem_of_pairMember by₀)⟩
    have ey : e yN = y := rfl
    obtain_dep ⟨j₀,rd,je⟩ := rc_read_pull_l zN z e ei ef hwN (ey.symm ▸ root.read)
    have eq := ei je
    subst j₀
    have term := rt_query_exact_l zN baN rd ⟨t,ta,jt⟩ nw pay bB (c := c)
      (fn0_of_function_l kpN fs) code fill
    exact ((accept yN).trans (and_iff_right (show N.mem yN BN from fn.output_mem_of_pairMember by₀))).trans
      (term.trans result)

end YesMetaZFC.SetTheory.InnerModel.Relative
end _merged_1_RealTemplateSet
