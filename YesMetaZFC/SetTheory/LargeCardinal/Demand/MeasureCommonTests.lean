import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureBadCandidates

/-! # 给所有非空候选节点同时选择测度一测试 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def Rq_complete_pool_d (ω P κ U_t : M.Domain) : Prop :=
  ∀ U, M.mem U U_t → ∃ n X, M.mem n ω ∧ Rq_words_d n P X ∧
    FilterZF.Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ X U

theorem Rq_complete_pool_d.countably_complete_l {ω P κ U_t : M.Domain}
    (pool : Rq_complete_pool_d ω P κ U_t) (wκ : M.mem ω κ) : Rq_measure_pool_d ω P U_t := by
  intro U hU
  obtain_dep ⟨n,X,nw,xx,ultra,complete⟩ := pool U hU
  exact_pack ⟨n,X,nw,xx,ultra,ed_countable_l wκ ultra.2.1 complete⟩

set_predicate Rq_common_row_d / rq_common_row_m (ω P Q T x B G U_t t D) in M using Z.1 :=
  ⟪∃ m n U X E, Fn0_d(m,U_t,t) ∧ KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(n,U,t) ∧
    Rq_words_d(n,P,X) ∧ Td_section_test_d(ω,P,Q,T,x,t,n,E) ∧ D ∈ U ∧
    ∀ v, v ∈ D ↔ v ∈ X ∧ v ∈ E ∧
      ∀ N ∈ B, t ⊆ N → ∀ A R, rd_entry0_sat_l(N,A,G) → rd_entry0_sat_l(n,R,A) → v ∈ R⟫

structure Rq_common_table_d (ω P Q T x B G U_t K K₀ C F : M.Domain) : Prop where
  domain : ∀ t, M.mem t K₀ ↔ M.mem t K ∧ ∃ v, M.mem v t
  function : M.IsSetFunctionFromTo I F K₀ C
  row : ∀ t D, Rd_entry_d t D F → Rq_common_row_d ω P Q T x B G U_t t D

/-- 在选取任何秩标签之前，对全部非空合法候选词收集 (4.3) 的实际集合。
    每行同时满足原树截面和全部通过该节点的坏塔检验。 -/
theorem rq_common_table_l (CM : M.Models ZFC)
    {ω P Q T x U_t L K B C G τ κ : M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L)
    (nodes : ∀ t, M.mem t K ↔ M.mem t L ∧ Rq_candidate_d ω P Q T x t)
    (bad : Rq_bad_tests_d Z ω P U_t L K B C G)
    (pool : Rq_complete_pool_d ω P κ U_t) (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ)
    (bound : M.CardinalLessOrEqual I B τ) :
    ∃ K₀ C' F, Rq_common_table_d Z ω P Q T x B G U_t K K₀ C' F := by
  let kp := ZF.modelsKP Z
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => K⟩
  let ψ : UnarySchema 0 := {code := closedₛ Formula.existsMem .newest (Formula.extensionalEq .newest .newest)}
  obtain ⟨K₀,sep⟩ := ZF.separation_exists_d Z ψ ξ K
  have dom t : M.mem t K₀ ↔ M.mem t K ∧ ∃ v, M.mem v t := by
    apply (sep t).trans
    simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    exact and_congr_right fun _ => ⟨fun ⟨v,h,_⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨v,h,True.intro⟩⟩
  let ρ : Env M 8 := ⟨fun i => [U_t,G,B,x,T,Q,P,ω].get i,fun _ => x⟩
  let φ : BinarySchema 8 := {code := closedₛ (rq_common_row_m (.bound 9) (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat t D : φ.denote ρ t D ↔ Rq_common_row_d ω P Q T x B G U_t t D := readₛ rq_common_row_sat_l Z ..
  obtain_dep ⟨C',F,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ K₀ (fun t ht => by
    obtain_dep ⟨tk,p,pt⟩ := (dom t).mp ht
    obtain_dep ⟨tl,cand⟩ := (nodes t).mp tk
    obtain_dep ⟨m,mw,ft⟩ := (words t).mp tl
    obtain_dep ⟨i,V,pr⟩ := ft.1.1 p pt
    have im := ft.input_mem_of_pairMember (show Rd_entry_d i V t from ⟨p,pr,pt⟩)
    obtain_dep ⟨n,_,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ⟨i,im⟩
    obtain_dep ⟨U,u_t,nU⟩ := ft.2.2 n suc.predecessor_mem
    obtain_dep ⟨l,X,_,xx,ultra,complete⟩ := pool U u_t
    obtain_dep ⟨E,sec⟩ := cand.1 n U nU
    obtain_dep ⟨U',Y,a,nu,eU,yy,fa,ax,law⟩ := sec
    have eq := ft.1.2 n U' U nu nU
    subst U'
    obtain_dep ⟨v,ve⟩ := ultra.2.1 E eU
    have vX := ultra.1.1 E eU v ve
    have vY := ((law v).mp ve).1
    have len := (fn0_function_l kp ((xx v).mp vX)).2.1.eq Z.1
      (fn0_function_l kp ((yy v).mp vY)).2.1
    subst l
    obtain_dep ⟨S,sU,test⟩ := bad.inter_l Z CM oκ τκ bound nU ultra.1.2.1 complete
    obtain_dep ⟨D,cut⟩ := KP.intersection_exists_d kp E S
    have value v : M.mem v D ↔ M.mem v X ∧ M.mem v E ∧
        ∀ N, M.mem N B → M.MemberSubset t N → ∀ A R,
          Rd_entry_d N A G → Rd_entry_d n R A → M.mem v R := by
      refine (cut v).trans ?_
      rw [test v]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
    obtain_dep ⟨J,jU,je,js⟩ := ultra.1.2.2.2 E S eU sU
    have dU := ultra.1.2.2.1 J D jU (fun v hv => (cut v).mpr ⟨je v hv,js v hv⟩)
      (fun v hv => ((value v).mp hv).1)
    exact ⟨D,(sat t D).mpr ⟨m,n,U,X,E,fn0_of_function_l kp ft,suc,nU,xx,
      ⟨U,Y,a,nu,eU,yy,fa,ax,law⟩,dU,value⟩⟩)
  exact_pack ⟨K₀,C',F,dom,fn,fun t D td => (sat t D).mp (read t D td)⟩

/-- 给定原树在一个实数上的测度投影失败，一次得到候选树、全部坏枝的见证
    和每个非空节点上的共同测度一集合。 -/
theorem rq_bad_candidate_data_l (CM : M.Models ZFC)
    {ω P Q T x U_t W τ κ : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ)
    (pool : Rq_complete_pool_d ω P κ U_t) (no : ¬ Td_measured_projection_d ω P Q T U_t x) :
    ∃ L K B C G K₀ C' F, Fseq_space_d I ω U_t L ∧ Tree_d L K ∧
      (∀ t, M.mem t K ↔ M.mem t L ∧ Rq_candidate_d ω P Q T x t) ∧
      (∀ N, Fn0_d ω U_t N → (Branch_d L K N ↔ Rq_candidate_d ω P Q T x N)) ∧
      M.CardinalLessOrEqual I B W ∧ Rq_bad_tests_d Z ω P U_t L K B C G ∧
      Rq_common_table_d Z ω P Q T x B G U_t K K₀ C' F := by
  obtain_dep ⟨L,words⟩ := ZF.fseq_space_exists_l I Z hw U_t
  obtain_dep ⟨K,tree,nodes,path⟩ := rq_candidates_l Z (P := P) (Q := Q) (D := T) (x := x) hw words
  obtain_dep ⟨B,C,G,bound,bad⟩ := rq_bad_tests_l Z CM hw small power path no
  obtain_dep ⟨i,ii⟩ := bound
  obtain_dep ⟨j,jj⟩ := size
  obtain_dep ⟨K₀,C',F,common⟩ := rq_common_table_l Z CM hw words nodes bad pool oκ τκ
    (ZF.exists_compositionInjection Z I ii jj)
  exact_pack ⟨L,K,B,C,G,K₀,C',F,words,tree,nodes,path,⟨i,ii⟩,bad,common⟩

end YesMetaZFC.SetTheory.LargeCardinal
