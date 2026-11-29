import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! # 同一实数坐标上的正负树 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 两个实际前缀长度相同，每个位置的两个字母具有同一个自然数坐标。 -/
set_predicate Ka_match_d / ka_match_m (ω P Q n s t) in M :=
  ⟪Fn0_d(n,P,s) ∧ Fn0_d(n,Q,t) ∧ ∀ i ∈ n,
    ∃ p ∈ P, ∃ q ∈ Q, ∃ a ∈ ω, ∃ u ∈ p, ∃ b ∈ u, ∃ v ∈ q, ∃ c ∈ v,
      rd_entry0_sat_l(i,p,s) ∧ rd_entry0_sat_l(i,q,t) ∧ kpair0_sat_l(p,a,b) ∧ kpair0_sat_l(q,a,c)⟫

theorem ka_match_delta_l {n} (ω P Q k s t : Term n) : (ka_match_m ω P Q k s t).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ ?_))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))))
  exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))

set_predicate Ka_node_d / ka_node_m (ω P Q T U r) in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, ∃ n ∈ ω, kpair0_sat_l(r,s,t) ∧ Ka_match_d(ω,P,Q,n,s,t)⟫

set_predicate Ka_prefix_d / ka_prefix_m (T U r r') in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, ∃ v ∈ T, ∃ w ∈ U,
    kpair0_sat_l(r,s,t) ∧ kpair0_sat_l(r',v,w) ∧ s ⊆ v ∧ t ⊆ w⟫

set_predicate Ka_step_d / ka_step_m (ω P Q T U r r') in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, ∃ v ∈ T, ∃ w ∈ U,
    kpair0_sat_l(r,s,t) ∧ kpair0_sat_l(r',v,w) ∧ Tb_step_d(ω,P,s,v) ∧ Tb_step_d(ω,Q,t,w)⟫

theorem ka_step_delta_l {n} (ω P Q T U r r' : Term n) : (ka_step_m ω P Q T U r r').IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (tb_step_delta_l ..) (tb_step_delta_l ..)))))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

theorem Ka_match_d.prefix_l {ω P Q n m s t v w : M.Domain}
    (long : Ka_match_d ω P Q m v w) (vs : M.IsRestrictionOf I s v n) (wt : M.IsRestrictionOf I t w n)
    (nm : M.MemberSubset n m) : Ka_match_d ω P Q n s t := by
  have fv := fn0_function_l kp long.1
  have fw := fn0_function_l kp long.2.1
  refine ⟨fn0_of_function_l kp (vs.isSetFunctionFromTo fv nm),fn0_of_function_l kp (wt.isSetFunctionFromTo fw nm),?_⟩
  intro i hi
  obtain ⟨a,ha,b,hb,d,hd,u,hu,g,hg,z,hz,k,hk,ia,ib,ag,bk⟩ := long.2.2 i (nm i hi)
  exact ⟨a,ha,b,hb,d,hd,u,hu,g,hg,z,hz,k,hk,(vs.2 i a).mpr ⟨hi,ia⟩,(wt.2 i b).mpr ⟨hi,ib⟩,ag,bk⟩

/-- 任意两条给出同一实数的实际枝，其同长前缀满足同步条件。 -/
theorem ka_branch_prefix_l {ω P Q s t n f g x : M.Domain}
    (fs : M.IsSetFunctionFromTo I s n P) (ft : M.IsSetFunctionFromTo I t n Q)
    (sf : M.MemberSubset s f) (tg : M.MemberSubset t g)
    (ff : M.IsSetFunctionFromTo I f ω P) (fg : M.IsSetFunctionFromTo I g ω Q)
    (xf : M.IsLeftFunctionProjection I x f ω ω) (xg : M.IsLeftFunctionProjection I x g ω ω) :
    Ka_match_d ω P Q n s t := by
  refine ⟨fn0_of_function_l kp fs,fn0_of_function_l kp ft,?_⟩
  intro i hi
  obtain ⟨p,hp,ip⟩ := fs.2.2 i hi
  obtain ⟨q,hq,iq⟩ := ft.2.2 i hi
  have add {h v a b} (sub : M.MemberSubset h v) : Rd_entry_d a b h → Rd_entry_d a b v :=
    fun ⟨r,c,hr⟩ => ⟨r,c,sub r hr⟩
  obtain ⟨a,ha,ia⟩ := xf.1.2.2 i (ff.input_mem_of_pairMember (add sf ip))
  obtain ⟨p',b,ip',pb⟩ := (xf.2 i a).mp ia
  obtain ⟨q',c,iq',qc⟩ := (xg.2 i a).mp ia
  have ep := ff.1.2 i p' p ip' (add sf ip)
  have eq := fg.1.2 i q' q iq' (add tg iq)
  have pb : KPair_d M p a b := ep ▸ pb
  have qc : KPair_d M q a c := eq ▸ qc
  obtain ⟨u,hu,hb⟩ := (kpair_union_l M pb b).mpr (.inr rfl)
  obtain ⟨v,hv,hc⟩ := (kpair_union_l M qc c).mpr (.inr rfl)
  exact ⟨p,hp,q,hq,a,ha,u,hu,b,hb,v,hv,c,hc,ip,iq,pb,qc⟩

end YesMetaZFC.SetTheory.Pmax
