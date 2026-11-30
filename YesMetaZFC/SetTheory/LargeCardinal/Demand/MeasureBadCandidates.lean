import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCandidateTree
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 全部坏候选塔的共同实际测试表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_bad_test_d / rq_bad_test_m (ω P N A) in M :=
  ⟪(∃ C, Fn0_d(ω,C,A)) ∧
    (∀ n Q, rd_entry0_sat_l(n,Q,A) → ∃ U, rd_entry0_sat_l(n,U,N) ∧ Q ∈ U) ∧
    ¬ ∃ f, Fn0_d(ω,P,f) ∧ ∀ n Q, rd_entry0_sat_l(n,Q,A) →
      ∃ p ∈ Q, Fn0_d(n,P,p) ∧ p ⊆ f⟫

structure Rq_bad_tests_d (ω P U_t L K B C G : M.Domain) : Prop where
  branches : ∀ N, M.mem N B ↔ Fn0_d ω U_t N ∧ Branch_d L K N
  function : M.IsSetFunctionFromTo I G B C
  witness : ∀ N A, Rd_entry_d N A G → Rq_bad_test_d ω P N A

/-- 原投影失败时，为全部实际候选枝一次选择坏塔见证。
    候选枝集通过将函数图视为自然数对的子集取得连续统大小界。 -/
theorem rq_bad_tests_l (CM : M.Models ZFC) {ω P Q T x U_t L K W : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I U_t ω) (power : M.IsPowerSetOf W ω)
    (test : ∀ N, Fn0_d ω U_t N → (Branch_d L K N ↔ Rq_candidate_d ω P Q T x N))
    (no : ¬ Td_measured_projection_d ω P Q T U_t x) :
    ∃ B C G, M.CardinalLessOrEqual I B W ∧ Rq_bad_tests_d Z ω P U_t L K B C G := by
  let kp := ZF.modelsKP Z
  obtain ⟨D,space⟩ := ZF.exists_functionSpace Z I ω U_t
  let ρ : Env M 5 := ⟨fun i => [x,T,Q,P,ω].get i,fun _ => x⟩
  let φ : UnarySchema 5 := {code := closedₛ rq_candidate_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ D
  have branches N : M.mem N B ↔ Fn0_d ω U_t N ∧ Branch_d L K N := by
    refine (sep N).trans (?_ : (M.mem N D ∧ _) ↔ _)
    have cand := rq_candidate_sat_l Z.1 (ρ.push N) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    constructor
    · rintro ⟨nd,h⟩
      have fn := fn0_of_function_l kp ((space N).mp nd)
      exact ⟨fn,(test N fn).mpr (cand.mp h)⟩
    · rintro ⟨fn,path⟩
      exact ⟨(space N).mpr (fn0_function_l kp fn),cand.mpr ((test N fn).mp path)⟩
  obtain ⟨V,prod⟩ := ZF.exists_cartesianProduct Z I ω U_t
  obtain ⟨X,px⟩ := ZF.exists_powerSet Z V
  obtain ⟨e,ei⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨i,iv⟩ := ZF.countable_product_l I Z hw ⟨e,ei.1⟩ small prod
  obtain ⟨j,jx⟩ := ZF.power_injection_l I Z px power iv
  obtain ⟨l,lb⟩ := ZF.exists_inclusionInjection Z I (fun N nb => (px N).mpr (by
    have fn := fn0_function_l kp ((branches N).mp nb).1
    intro p hp
    obtain ⟨n,U,pr⟩ := fn.1.1 p hp
    have e : Rd_entry_d n U N := ⟨p,pr,hp⟩
    exact (prod p).mpr ⟨n,fn.input_mem_of_pairMember e,U,fn.output_mem_of_pairMember e,pr⟩))
  let ξ : Env M 2 := ⟨Fin.cases P (fun _ => ω),fun _ => ω⟩
  let ψ : BinarySchema 2 := {code := closedₛ rq_bad_test_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat N A : ψ.denote ξ N A ↔ Rq_bad_test_d ω P N A := readₛ rq_bad_test_sat_l Z.1 ..
  obtain ⟨C,G,fn,read⟩ := ZFC.collect_choice_l I CM ψ ξ B (fun N hB => by
    obtain ⟨fn,path⟩ := (branches N).mp hB
    have bad : ¬ Rq_thread_complete_d ω P N :=
      fun comp => no ((rq_measured_candidates_l test).mpr ⟨N,fn,path,comp⟩)
    apply Classical.byContradiction
    intro missing
    apply bad
    intro C A ft lt
    apply Classical.byContradiction
    intro nob
    exact missing ⟨A,(sat N A).mpr ⟨⟨C,ft⟩,lt,nob⟩⟩)
  exact ⟨B,C,G,ZF.exists_compositionInjection Z I lb jx,branches,fn,fun N A h => (sat N A).mp (read N A h)⟩

private set_predicate Rq_branch_test_at_d / rq_branch_test_at_m (n U t X G N E) in M :=
  ⟪E ∈ U ∧ ∃ A, rd_entry0_sat_l(N,A,G) ∧
    ((t ⊆ N ∧ rd_entry0_sat_l(n,E,A)) ∨ (¬ (t ⊆ N) ∧ Formula.satisfies_extensionalEq_iff_eq(E,X)))⟫

/-- 固定一个候选前缀后，所有以它开头的坏塔的同维失败测试可同时相交。
    交的索引数至多给定的实际序数预算。 -/
theorem Rq_bad_tests_d.inter_l (CM : M.Models ZFC)
    {ω P U_t L K B C G τ κ t n U X : M.Domain}
    (bad : Rq_bad_tests_d Z ω P U_t L K B C G)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ) (bound : M.CardinalLessOrEqual I B τ)
    (nU : Rd_entry_d n U t) (top : M.mem X U) (complete : Ed_complete_d κ X U) :
    ∃ D, M.mem D U ∧ ∀ v, M.mem v D ↔ M.mem v X ∧
      ∀ N, M.mem N B → M.MemberSubset t N → ∀ A E,
        Rd_entry_d N A G → Rd_entry_d n E A → M.mem v E := by
  classical
  let kp := ZF.modelsKP Z
  obtain ⟨μ,e,card,bij⟩ := ZF.bounded_cardinal_l I Z (oκ.mem τκ) bound
  obtain ⟨b,bi⟩ := bound
  have lt : M.mem μ κ := by
    rcases card.1.trichotomy Z.1 (oκ.mem τκ) (KP.difference_exists_d kp) (KP.intersection_exists_d kp μ τ)
      with eq | low | high
    · exact (Z.1.eq_of_same_members μ τ eq).symm ▸ τκ
    · exact oκ.transitive τ τκ μ low
    · exact (ZF.cardinal_not_le_member_l I Z card high (ZF.exists_compositionInjection Z I bij.1 bi)).elim
  let ρ : Env M 5 := ⟨fun i => [G,X,t,U,n].get i,fun _ => X⟩
  let φ : BinarySchema 5 := {code := closedₛ (rq_branch_test_at_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have sat N E : φ.denote ρ N E ↔ Rq_branch_test_at_d n U t X G N E := readₛ rq_branch_test_at_sat_l Z.1 ..
  obtain ⟨C',F,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ B (fun N nb => by
    obtain ⟨A,_,na⟩ := bad.function.2.2 N nb
    obtain ⟨D,fa⟩ := (bad.witness N A na).1
    by_cases tn : M.MemberSubset t N
    · have fnN := fn0_function_l kp ((bad.branches N).mp nb).1
      have nU' : Rd_entry_d n U N := nU.elim fun p h => ⟨p,h.1,tn p h.2⟩
      obtain ⟨E,_,ne⟩ := fa.2.1 n (fnN.input_mem_of_pairMember nU')
      obtain ⟨V,nV,ev⟩ := (bad.witness N A na).2.1 n E ne
      have eq := fnN.1.2 n V U nV nU'
      exact ⟨E,(sat N E).mpr ⟨eq ▸ ev,A,na,.inl ⟨tn,ne⟩⟩⟩
    · exact ⟨X,(sat N X).mpr ⟨top,A,na,.inr ⟨tn,rfl⟩⟩⟩)
  have row {N E} (ne : Rd_entry_d N E F) := (sat N E).mp (read N E ne)
  have fn' : M.IsSetFunctionFromTo I F B U := ⟨fn.1,fn.2.1,fun n hn =>
    (fn.2.2 n hn).imp fun E h => ⟨(row h.2).1,h.2⟩⟩
  obtain ⟨H,fh,comp⟩ := ZF.exists_compositionFunction Z I bij.1.1 fn'
  obtain ⟨D,du,law⟩ := complete μ lt H (fn0_of_function_l kp fh)
  refine ⟨D,du,fun v => (law v).trans (and_congr_right fun vX => ⟨?_,?_⟩)⟩
  · intro all N nb tn A E na ne
    obtain ⟨i,iμ,in₀⟩ := bij.2 N nb
    obtain ⟨E',_,ne'⟩ := fn'.2.2 N nb
    have hit := all i iμ E' (fn'.output_mem_of_pairMember ne') ((comp i E').mpr ⟨iμ,N,in₀,ne'⟩)
    obtain ⟨_,A',na',at₀⟩ := row ne'
    have e := bad.function.1.2 N A' A na' na
    subst A'
    rcases at₀ with ⟨_,he⟩ | ⟨no,_⟩
    · obtain ⟨D,fa⟩ := (bad.witness N A na).1
      exact (fn0_function_l kp fa).1.2 n E' E he ne ▸ hit
    · exact (no tn).elim
  · intro all i iμ E eu ie
    obtain ⟨_,N,in₀,ne⟩ := (comp i E).mp ie
    obtain ⟨_,A,na,at₀⟩ := row ne
    rcases at₀ with ⟨tn,he⟩ | ⟨_,eq⟩
    · exact all N (fn'.input_mem_of_pairMember ne) tn A E na he
    · exact eq.symm ▸ vX

end YesMetaZFC.SetTheory.LargeCardinal
