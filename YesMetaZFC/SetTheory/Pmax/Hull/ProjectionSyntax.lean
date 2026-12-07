import YesMetaZFC.SetTheory.Pmax.Hull.TreeFamily

/-! # 用树内各长度前缀读取内部投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Mh_match_d / mh_match_m (n ω Q x q) in M :=
  ⟪∀ i ∈ n, ∀ a ∈ ω, rd_entry0_sat_l(i,a,x) →
    ∃ p ∈ Q, rd_entry0_sat_l(i,p,q) ∧ ∃ s ∈ p, ∃ b ∈ s, kpair0_sat_l(p,a,b)⟫

theorem mh_match_delta_l {n} (l ω Q x q : Term n) : (mh_match_m l ω Q x q).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))))

/-- 分支的前缀和坐标检查只量化已有集合。 -/
set_predicate Mh_branch_d / mh_branch_m (ω Q T x q) in M :=
  ⟪Fn0_d(ω,Q,q) ∧ Fn0_d(ω,ω,x) ∧ Mh_match_d(ω,ω,Q,x,q) ∧
    ∀ n ∈ ω, ∃ s ∈ T, Fn0_d(n,Q,s) ∧ s ⊆ q⟫

theorem mh_branch_delta_l {n} (ω Q T x q : Term n) : (mh_branch_m ω Q T x q).IsDelta0 := by
  exact .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (mh_match_delta_l ..)
    (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom _ _ _))))))

/-- 除实际分支的存在量词外，余下的投影公式是有界的。 -/
noncomputable def mh_projection_m {n} (ω Q T x : Term n) : Formula 1 n :=
  .existsE (mh_branch_m ω.weaken Q.weaken T.weaken x.weaken .newest)

theorem mh_projection_closed_l {n} (ω Q T x : Term n) (hw : ω.freeSupport = [])
    (hq : Q.freeSupport = []) (ht : T.freeSupport = []) (hx : x.freeSupport = []) :
    (mh_projection_m ω Q T x).FreeClosed := by
  simp -implicitDefEqProofs [mh_projection_m, Definitional.Formula.FreeClosed, hw, hq, ht, hx]

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 有界检查精确读取原投影的同一条分支。 -/
theorem mh_branch_iff_l {ω Q F T x q : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω Q F) :
    Mh_branch_d ω Q T x q ↔ M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q ∧
      M.IsLeftFunctionProjection I x q ω ω := by
  let kp := ZF.modelsKP Z
  constructor
  · rintro ⟨fq,fx,left,pre⟩
    let f := fn0_function_l kp fq
    have branch : Branch_d F T q := (tree_branch_l I Z hw space f).mpr fun n hn => by
      obtain_dep ⟨s,st,fs,sq⟩ := pre n hn
      exact ⟨s,st,(ds_restrict_iff_l I (fn0_function_l kp fs) f.1).mpr sq⟩
    have push {i a} (ia : Rd_entry_d i a x) : ∃ p b, Rd_entry_d i p q ∧ KPair_d M p a b := by
      obtain_dep ⟨p,_,ip,_,_,b,_,pair⟩ := left i (fx.bound_l ia).1 a (fx.bound_l ia).2 ia
      exact ⟨p,b,ip,pair⟩
    refine ⟨f,branch,fn0_function_l kp fx,fun i a => ⟨push,?_⟩⟩
    rintro ⟨p,b,ip,pair⟩
    obtain_dep ⟨a',_,ia'⟩ := fx.2.1 i (fq.bound_l ip).1
    obtain_dep ⟨p',b',ip',pair'⟩ := push ia'
    have eq := f.1.2 i p' p ip' ip
    exact (kpair_injective_l M (eq ▸ pair') pair).1 ▸ ia'
  · rintro ⟨fq,branch,left⟩
    refine ⟨fn0_of_function_l kp fq,fn0_of_function_l kp left.1,?_,?_⟩
    · intro i _ a _ ia
      obtain_dep ⟨p,b,ip,pair⟩ := (left.2 i a).mp ia
      obtain_dep ⟨s,sp,bs⟩ := (kpair_union_l M pair b).mpr (.inr rfl)
      exact_pack ⟨p,fq.output_mem_of_pairMember ip,ip,s,sp,b,bs,pair⟩
    · intro n hn
      obtain_dep ⟨s,st,rs⟩ := (tree_branch_l I Z hw space fq).mp branch n hn
      have fs := rs.isSetFunctionFromTo fq (hw.transitive kp n hn)
      exact ⟨s,st,fn0_of_function_l kp fs,(ds_restrict_iff_l I fs fq.1).mp rs⟩

theorem mh_projection_sat_l {n} (ρ : Env M n) (ω Q T x : Term n) {F : M.Domain}
    (hw : M.IsOmega (ω.eval ρ)) (space : Fseq_space_d I (ω.eval ρ) (Q.eval ρ) F) :
    Formula.satisfies ρ (mh_projection_m ω Q T x) ↔
      Tp_projection_d I (ω.eval ρ) (ω.eval ρ) (Q.eval ρ) F (T.eval ρ) (x.eval ρ) := by
  simp only [mh_projection_m, Formula.satisfies_exists_iff, mh_branch_sat_l Z.1,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact exists_congr fun _ => mh_branch_iff_l Z hw space

/-- 枝的每条边出现在某个树节点中。因此控制树的传递闭包已经足够。 -/
theorem Mh_branch_d.hmem_l {ω θ K Q T x q : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (rank : H_d I θ K) (tK : M.mem T K)
    (h : Mh_branch_d ω Q T x q) : M.mem q K := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨C,μ,tc,μθ,size⟩ := (rank T).mp tK
  apply (rank q).mpr (ZF.hmem_of_subset_l I Z lim tc.1 ?_ μθ size)
  intro p hp
  obtain_dep ⟨i,iw,a,_,pa⟩ := h.1.1 p hp
  obtain_dep ⟨n,succ,nw⟩ := hw.1.2 i iw
  obtain_dep ⟨s,st,fs,sub⟩ := h.2.2.2 n nw
  obtain_dep ⟨b,_,r,rb,rs⟩ := fs.2.1 i succ.predecessor_mem
  have eq := (fn0_function_l kp h.1).1.2 i b a ⟨r,rb,sub r rs⟩ ⟨p,pa,hp⟩
  have rp := kpair_unique_l M Z.1 (eq ▸ rb) pa
  exact tc.1 s (tc.1 T tc.2.1 s st) p (rp ▸ rs)

theorem mh_projection_hmem_l {ω θ K Q F T x : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (rank : H_d I θ K) (tK : M.mem T K) (space : Fseq_space_d I ω Q F) :
    (∃ q, M.mem q K ∧ Mh_branch_d ω Q T x q) ↔ Tp_projection_d I ω ω Q F T x := by
  refine ⟨fun ⟨q,_,h⟩ => ⟨q,(mh_branch_iff_l Z hw space).mp h⟩, ?_⟩
  rintro ⟨q,h⟩
  have br := (mh_branch_iff_l Z hw space).mpr h
  exact ⟨q,br.hmem_l Z hw lim rank tK,br⟩

end YesMetaZFC.SetTheory.Pmax
