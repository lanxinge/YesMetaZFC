import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePoolQuotients

/-! # 互补树的有限真实检验 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- 候选的集中性只读取足以覆盖候选长度的实数前缀。 -/
theorem rq_candidate_cut_l {ω P Q T x s t U_t m k : M.Domain}
    (ft : Fn0_d m U_t t) (mk : M.MemberSubset m k) (ok : M.IsOrdinal k) (xf : M.IsSetFunction I x)
    (sf : M.IsSetFunctionFromTo I s k ω) (cut : M.IsRestrictionOf I s x k) :
    Rq_candidate_d ω P Q T x t ↔ Rq_candidate_d ω P Q T s t := by
  let kp := ZF.modelsKP Z
  have sx := (ds_restrict_iff_l I sf xf).mp cut
  constructor
  · intro h
    refine ⟨fun n U nU => ?_,h.2⟩
    obtain_dep ⟨E,V,X,r,nV,e,xx,fr,rx,sec⟩ := h.1 n U nU
    have nk := mk n (ft.bound_l nU).1
    have ns := ok.transitive.memberSubset nk
    exact_pack ⟨E,V,X,r,nV,e,xx,fr,ds_prefix_mono_l I (fn0_function_l kp fr) sf.1
      ((ds_restrict_iff_l I (fn0_function_l kp fr) xf).mpr rx) cut ns,sec⟩
  · intro h
    refine ⟨fun n U nU => ?_,h.2⟩
    obtain_dep ⟨E,V,X,r,nV,e,xx,fr,rs,sec⟩ := h.1 n U nU
    exact_pack ⟨E,V,X,r,nV,e,xx,fr,fun p hp => sx p (rs p hp),sec⟩

/-- 一个候选的编号和长度都已进入当前检验阶段。 -/
set_predicate Rq_ready_d / rq_ready_m (ω P Q T U_t e k x t n U i) in M :=
  ⟪i ∈ k ∧ rd_entry0_sat_l(t,i,e) ∧ ∃ m ∈ k, KP.succ0_sat_l(m,n) ∧
    Fn0_d(m,U_t,t) ∧ rd_entry0_sat_l(n,U,t) ∧ Rq_candidate_d(ω,P,Q,T,x,t)⟫

set_predicate Rq_label_bound_d / rq_label_bound_m (J U a) in M :=
  ⟪∃ c X G δ q, rd_entry0_sat_l(U,c,J) ∧ Rd_quad_d(c,X,G,δ,q) ∧ a ∈ δ⟫

/-- 每个节点检查已经出现的候选及相邻边。两个编号的先后无须与扩展关系一致。 -/
set_predicate Rq_checks_d / rq_checks_m (ω P Q T U_t e θ J k x f) in M :=
  ⟪(∀ t n U i, Rq_ready_d(ω,P,Q,T,U_t,e,k,x,t,n,U,i) →
    ∀ a, rd_entry0_sat_l(i,a,f) → Rq_label_bound_d(J,U,a)) ∧
    ∀ t t' n m U V i j, Rq_ready_d(ω,P,Q,T,U_t,e,k,x,t,n,U,i) →
      Rq_ready_d(ω,P,Q,T,U_t,e,k,x,t',m,V,j) → KP.succ0_sat_l(m,n) → t ⊆ t' →
      ∀ a b, rd_entry0_sat_l(i,a,f) → rd_entry0_sat_l(j,b,f) → Rq_label_step_d(θ,J,U,V,a,b)⟫

set_predicate Rq_complement_node_d / rq_complement_node_m (ω P Q T U_t e θ J Λ p) in M :=
  ⟪∃ k ∈ ω, ∃ s f, Fn0_d(k,ω,s) ∧ Fn0_d(k,Λ,f) ∧ Td_zip_d(s,f,p) ∧
    Rq_checks_d(ω,P,Q,T,U_t,e,θ,J,k,s,f)⟫

include Z in
theorem rq_ready_cut_l {ω P Q T U_t e k x s t n U i : M.Domain}
    (ok : M.IsOrdinal k) (xf : M.IsSetFunction I x)
    (sf : M.IsSetFunctionFromTo I s k ω) (cut : M.IsRestrictionOf I s x k) :
    Rq_ready_d ω P Q T U_t e k s t n U i ↔
    Rq_ready_d ω P Q T U_t e k x t n U i := by
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m =>
    and_congr_right fun mk => and_congr_right fun _ => and_congr_right fun ft =>
      and_congr_right fun _ => ?_
  exact (rq_candidate_cut_l Z ft (ok.transitive.memberSubset mk) ok xf sf cut).symm

include Z in
/-- 缩短实数和标签图之后，每条仍被加载的检验由原节点继承。 -/
theorem Rq_checks_d.restrict_l {ω P Q T U_t e θ J k l x f s g : M.Domain}
    (ol : M.IsOrdinal l) (lk : M.MemberSubset l k)
    (xf : M.IsSetFunction I x) (sf : M.IsSetFunctionFromTo I s l ω)
    (cut : M.IsRestrictionOf I s x l) (gc : M.IsRestrictionOf I g f l)
    (h : Rq_checks_d ω P Q T U_t e θ J k x f) :
    Rq_checks_d ω P Q T U_t e θ J l s g := by
  have lift {t n U i} (r : Rq_ready_d ω P Q T U_t e l s t n U i) :
      Rq_ready_d ω P Q T U_t e k x t n U i := by
    obtain_dep ⟨il,ti,m,ml,b,ft,nU,c⟩ := (rq_ready_cut_l Z ol xf sf cut).mp r
    exact_pack ⟨lk i il,ti,m,lk m ml,b,ft,nU,c⟩
  exact ⟨fun t n U i r a ia => h.1 t n U i (lift r) a ((gc.2 i a).mp ia).2,
    fun t t' n m U V i j r r' b tt a a' ia ja =>
      h.2 t t' n m U V i j (lift r) (lift r') b tt a a' ((gc.2 i a).mp ia).2 ((gc.2 j a').mp ja).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
