import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedMap
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring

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
local notation "I" => kp_pair_l (ZF.modelsKP z)

theorem rt_assign_exists_l {ω B A X o n s : M.Domain} (hw : M.IsOmega ω)
    (aX : M.mem A X) (bX : M.mem B X) (sub : M.MemberSubset B X)
    (empty : Num_d 0 o) (nw : M.mem n ω) (fs : M.IsSetFunctionFromTo I s n B) :
    ∃ f, Rt_assign_d I ω B A X o n s f := by
  let kp := ZF.modelsKP z
  obtain ⟨k,t,kw,ss,ft,bt⟩ := cons_exists_l I z hw empty bX nw (fs.mono_target_l I sub)
  obtain ⟨m,u,mw,sk,fu,au⟩ := cons_exists_l I z hw empty aX kw ft
  obtain ⟨f,fill,_⟩ := senv_fill_exists_l I z (ω := ω) fu bX
  exact ⟨f,k,m,t,u,ss,sk,mw,bt,au,fn0_of_function_l kp fu,fill⟩

private theorem rt_assign_unique_l {ω B A X o n s f g : M.Domain}
    (h : Rt_assign_d I ω B A X o n s f) (h' : Rt_assign_d I ω B A X o n s g) : f = g := by
  obtain ⟨k,m,t,u,ss,sk,_,bt,au,_,fill⟩ := h
  obtain ⟨k',m',t',u',ss',sk',_,bt',au',_,fill'⟩ := h'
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
  obtain ⟨k,m,t,u,_,_,mw,bt,au,fu,fill⟩ := h
  have push {t u a x j : M.Domain} {l : Nat} (c : Cons_d I o a t u)
      (hj : Num_d (l+1) j) (ih : ∀ i, Num_d l i → Rd_entry_d i x t) : Rd_entry_d j x u := by
    obtain ⟨i,hi,js⟩ := hj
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
    obtain ⟨v,pv,ps⟩ := payload
    obtain ⟨v',pv',ps'⟩ := pB
    have eq := ((ps' v).mp ((ps v).mpr rfl))
    subst v'
    have eb := (kpair_injective_l M pv pv').2
    subst b'
    have es := rs_code_unique_l z ba (fn0_function_l kp fs) (fn0_function_l kp ft) pack code
    subst s'
    exact rt_assign_unique_l z fill fill' ▸ truth
  · exact fun h => ⟨j,a,n,p,b,s,f,read,task,nw,payload,bB,fs,pack,fill,h⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
