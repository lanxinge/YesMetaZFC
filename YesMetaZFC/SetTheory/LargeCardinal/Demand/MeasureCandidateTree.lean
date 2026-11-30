import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalDescent
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation

/-! # 对同一个实数收集全部集中候选塔 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

def Rq_measure_pool_d (ω P U_t : M.Domain) : Prop :=
  ∀ U, M.mem U U_t → ∃ n X, M.mem n ω ∧ Rq_words_d n P X ∧
    FilterZF.Maximal_d (ℳ := M) X U ∧ FilterZF.Cc_d ω X U

/-- 检查原词已有的各维集中性及全部前缀投影。这个公式同时用于有限词和整枝。 -/
set_predicate Rq_candidate_d / rq_candidate_m (ω P Q D x N) in M :=
  ⟪(∀ n U, rd_entry0_sat_l(n,U,N) → ∃ E, Td_section_test_d(ω,P,Q,D,x,N,n,E)) ∧
    ∀ n m U V, rd_entry0_sat_l(n,U,N) → rd_entry0_sat_l(m,V,N) → n ⊆ m → Rq_project_at_d(P,n,m,U,V)⟫

include Z in
/-- 从原池读每个候选的超滤性质。集中截面有实际成员，故其维数与原池的维数一致。 -/
theorem Rq_candidate_d.tower_l {ω P Q D x U_t N : M.Domain}
    (cand : Rq_candidate_d ω P Q D x N) (pool : Rq_measure_pool_d ω P U_t)
    (fn : Fn0_d ω U_t N) : Rq_measure_tower_d ω P U_t N := by
  let kp := ZF.modelsKP Z
  refine ⟨fn,cand.2,fun n U nU => ?_⟩
  obtain ⟨l,Y,lw,yy,u,cc⟩ := pool U (fn.bound_l nU).2
  obtain ⟨E,V,X,s,nV,eV,xx,fs,sx,sec⟩ := cand.1 n U nU
  have eq := (fn0_function_l kp fn).1.2 n V U nV nU
  subst V
  obtain ⟨v,vE⟩ := u.2.1 E eV
  have f := fn0_function_l kp ((yy v).mp (u.1.1 E eV v vE))
  have g := fn0_function_l kp ((xx v).mp ((sec v).mp vE).1)
  have e := f.2.1.eq Z.1 g.2.1
  exact ⟨Y,e ▸ yy,u,cc⟩

include Z in
private theorem rq_candidate_restrict_l {ω P Q D x s t : M.Domain}
    (cand : Rq_candidate_d ω P Q D x t) (st : M.MemberSubset s t)
    (ft : M.IsSetFunction I t) : Rq_candidate_d ω P Q D x s := by
  have push {n v} (nv : Rd_entry_d n v s) : Rd_entry_d n v t :=
    nv.elim fun p h => ⟨p,h.1,st p h.2⟩
  refine ⟨fun n U nU => ?_,fun n m U V nU mV nm => cand.2 n m U V (push nU) (push mV) nm⟩
  obtain ⟨E,V,X,a,nV,eV,xx,fa,ax,sec⟩ := cand.1 n U (push nU)
  have eq := ft.2 n V U nV (push nU)
  subst V
  exact ⟨E,U,X,a,nU,eV,xx,fa,ax,sec⟩

/-- 固定一个实数后，全部有限合法候选形成实际树。其枝恰好是所有集中协调的塔。 -/
theorem rq_candidates_l {ω P Q D x U_t L : M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L) :
    ∃ K, Tree_d L K ∧ (∀ t, M.mem t K ↔ M.mem t L ∧ Rq_candidate_d ω P Q D x t) ∧
      ∀ N, Fn0_d ω U_t N → (Branch_d L K N ↔ Rq_candidate_d ω P Q D x N) := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 5 := ⟨fun i => [x,D,Q,P,ω].get i,fun _ => x⟩
  let φ : UnarySchema 5 := {code := closedₛ rq_candidate_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain ⟨K,sep⟩ := ZF.separation_exists_d Z φ ρ L
  have read t : M.mem t K ↔ M.mem t L ∧ Rq_candidate_d ω P Q D x t :=
    (sep t).trans (and_congr_right fun _ => readₛ rq_candidate_sat_l Z.1 (ρ.push t) ..)
  have tree : Tree_d L K := by
    refine ⟨fun t ht => ((read t).mp ht).1,fun t ht s sl st => ?_⟩
    obtain ⟨m,_,ft⟩ := (words t).mp ((read t).mp ht).1
    exact (read s).mpr ⟨sl,rq_candidate_restrict_l Z ((read t).mp ht).2 st ft.1⟩
  refine ⟨K,tree,read,fun N fn => ⟨?_,?_⟩⟩
  · intro path
    have nf := fn0_function_l kp fn
    have localize n (nw : M.mem n ω) : ∃ p, M.IsRestrictionOf I p N n ∧ Rq_candidate_d ω P Q D x p := by
      obtain ⟨p,pk,cut⟩ := (tree_branch_l I Z hw words nf).mp path n nw
      exact ⟨p,cut,((read p).mp pk).2⟩
    constructor
    · intro n U nU
      obtain ⟨m,suc,mw⟩ := hw.1.2 n (fn.bound_l nU).1
      obtain ⟨p,cut,cand⟩ := localize m mw
      have nU' := (cut.2 n U).mpr ⟨suc.predecessor_mem,nU⟩
      obtain ⟨E,V,X,a,nV,eV,xx,fa,ax,sec⟩ := cand.1 n U nU'
      exact ⟨E,V,X,a,((cut.2 n V).mp nV).2,eV,xx,fa,ax,sec⟩
    · intro n m U V nU mV nm
      have nw := (fn.bound_l nU).1
      have mw := (fn.bound_l mV).1
      obtain ⟨s,sw,ns,ms⟩ : ∃ s, M.mem s ω ∧ M.mem n s ∧ M.mem m s := by
        rcases (hw.isOrdinal kp).wellOrder.linear.compare n nw m mw with e | lt | gt
        · obtain ⟨s,su,sw⟩ := hw.1.2 m mw
          exact ⟨s,sw,(Z.1.eq_of_same_members n m e).symm ▸ su.predecessor_mem,su.predecessor_mem⟩
        · obtain ⟨s,su,sw⟩ := hw.1.2 m mw
          exact ⟨s,sw,(su n).mpr (.inl lt),su.predecessor_mem⟩
        · obtain ⟨s,su,sw⟩ := hw.1.2 n nw
          exact ⟨s,sw,su.predecessor_mem,(su m).mpr (.inl gt)⟩
      obtain ⟨p,cut,cand⟩ := localize s sw
      exact cand.2 n m U V ((cut.2 n U).mpr ⟨ns,nU⟩) ((cut.2 m V).mpr ⟨ms,mV⟩) nm
  · intro cand t tl sub
    exact (read t).mpr ⟨tl,rq_candidate_restrict_l Z cand sub (fn0_function_l kp fn).1⟩

/-- 在候选树的整枝上，原测度投影证书精确等价于存在可数完备候选。 -/
theorem rq_measured_candidates_l {ω P Q D x U_t K L : M.Domain}
    (test : ∀ N, Fn0_d ω U_t N → (Branch_d L K N ↔ Rq_candidate_d ω P Q D x N)) :
    Td_measured_projection_d ω P Q D U_t x ↔
      ∃ N, Fn0_d ω U_t N ∧ Branch_d L K N ∧ Rq_thread_complete_d ω P N := by
  constructor
  · rintro ⟨N,fn,sections,coherent,complete⟩
    exact ⟨N,fn,(test N fn).mpr ⟨fun n U nU => sections n (fn.bound_l nU).1,coherent⟩,complete⟩
  · rintro ⟨N,fn,path,complete⟩
    have cand := (test N fn).mp path
    exact ⟨N,fn,fun n nw => by
      obtain ⟨U,_,nU⟩ := fn.2.1 n nw
      exact cand.1 n U nU,cand.2,complete⟩

end YesMetaZFC.SetTheory.LargeCardinal
