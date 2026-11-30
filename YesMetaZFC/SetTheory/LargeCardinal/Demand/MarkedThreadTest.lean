import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedMeasurePool

/-! # 共同线程的实际检验树及其根秩界 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 一个有限词通过不超过其长度的全部检验。检验集合来自同一张实际序列表。 -/
set_predicate Td_thread_node_d / td_thread_node_m (ω Y C A t) in M using Z.1 :=
  ⟪∃ l ∈ ω, Fn0_d(l,Y,t) ∧
    ∀ k ∈ ω, (k ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(k,l)) →
      ∀ Q ∈ C, rd_entry0_sat_l(k,Q,A) →
        ∃ p ∈ Q, Fn0_d(k,Y,p) ∧ p ⊆ t⟫

theorem td_thread_node_delta_l {n} (ω Y C A t : Term n) : (td_thread_node_m ω Y C A t).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.forallMem _ (.imp (.disj (.mem ..) (.atom ..))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (fn0_delta_l ..) (.atom ..))))))))

/-- 取所有通过有限检验的词。分支恰为对每个内部自然数通过其检验的同一函数。 -/
theorem td_thread_tree_l {ω Y C A H : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω Y H) (tests : Fn0_d ω C A) :
    ∃ D, Tree_d H D ∧ (∀ t, M.mem t D ↔ Td_thread_node_d ω Y C A t) ∧
      ∀ f, M.IsSetFunctionFromTo I f ω Y →
        (Branch_d H D f ↔ ∀ n Q, Rd_entry_d n Q A →
          ∃ p, M.mem p Q ∧ Fn0_d n Y p ∧ M.MemberSubset p f) := by
  let kp := ZF.modelsKP Z
  let ξ : Env M 4 := ⟨fun i => [A,C,Y,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 4 := {code := closedₛ (td_thread_node_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain ⟨D,sep⟩ := ZF.separation_exists_d Z φ ξ H
  have sat t : φ.denote ξ t ↔ Td_thread_node_d ω Y C A t := readₛ td_thread_node_sat_l Z ..
  have read t : M.mem t D ↔ Td_thread_node_d ω Y C A t :=
    (sep t).trans ⟨fun h => (sat t).mp h.2,fun h => by
      obtain ⟨l,lw,fn,checks⟩ := h
      exact ⟨(space t).mpr ⟨l,lw,fn0_function_l kp fn⟩,(sat t).mpr ⟨l,lw,fn,checks⟩⟩⟩
  have compare {k l} (kw : M.mem k ω) (lw : M.mem l ω) (sub : M.MemberSubset k l) : M.mem k l ∨ k = l := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare k kw l lw with eq | lt | gt
    · exact .inr (Z.1.eq_of_same_members _ _ eq)
    · exact .inl lt
    · exact (KP.mem_irrefl_d kp l (sub _ gt)).elim
  have small {k l} (lw : M.mem l ω) (kl : M.mem k l ∨ k = l) : M.MemberSubset k l :=
    kl.elim ((hw.isOrdinal kp).mem lw).transitive.memberSubset (fun e x hx => e ▸ hx)
  have len_sub {k l s t} (fs : M.IsSetFunctionFromTo I s k Y) (ft : M.IsSetFunctionFromTo I t l Y)
      (sub : M.MemberSubset s t) : M.MemberSubset k l := fun n hn => by
    obtain ⟨b,_,nb⟩ := fs.2.2 n hn
    exact ft.input_mem_of_pairMember (nb.elim fun p h => ⟨p,h.1,sub p h.2⟩)
  refine ⟨D,⟨fun t ht => ((sep t).mp ht).1,?_⟩,read,?_⟩
  · intro t ht s hs st
    obtain ⟨l,lw,ft,checks⟩ := (read t).mp ht
    obtain ⟨k,kw,fs⟩ := (space s).mp hs
    have tfn := fn0_function_l kp ft
    have kl := compare kw lw (len_sub fs tfn st)
    refine (read s).mpr ⟨k,kw,fn0_of_function_l kp fs,fun n nw nk Q qC nQ => ?_⟩
    have nl := compare nw lw (fun x hx => small lw kl x (small kw nk x hx))
    obtain ⟨p,pQ,fp,pt⟩ := checks n nw nl Q qC nQ
    let f := fn0_function_l kp fp
    have ps := ds_prefix_mono_l I f fs.1 ((ds_restrict_iff_l I f tfn.1).mpr pt)
      ((ds_restrict_iff_l I fs tfn.1).mpr st) (small kw nk)
    exact ⟨p,pQ,fp,ps⟩
  intro f ff
  rw [tree_branch_l I Z hw space ff]
  refine ⟨?_,?_⟩
  · intro branch n Q nQ
    have bounds := tests.bound_l nQ
    obtain ⟨p,pD,pf⟩ := branch n bounds.1
    obtain ⟨l,lw,fp,checks⟩ := (read p).mp pD
    have nf := pf.isSetFunctionFromTo ff (hw.transitive kp n bounds.1)
    have len := (fn0_function_l kp fp).2.1.eq Z.1 nf.2.1
    subst l
    obtain ⟨q,qQ,fq,qp⟩ := checks n bounds.1 (.inr rfl) Q bounds.2 nQ
    have sub := (ds_restrict_iff_l I (fn0_function_l kp fp) ff.1).mp pf
    exact ⟨q,qQ,fq,fun x hx => sub x (qp x hx)⟩
  · intro all n nw
    obtain ⟨p,fp,pf,_⟩ := ds_prefix_l I Z hw ff nw
    have ps : M.mem p D := (read p).mpr ⟨n,nw,fn0_of_function_l kp fp,fun k kw kn Q _ kQ => by
      obtain ⟨q,qQ,fq,qf⟩ := all k Q kQ
      let qfn := fn0_function_l kp fq
      exact ⟨q,qQ,fq,ds_prefix_mono_l I qfn fp.1 ((ds_restrict_iff_l I qfn ff.1).mpr qf) pf (small nw kn)⟩⟩
    exact ⟨p,ps,pf⟩

/-- 检验序列表、检验树及无共同线程时的秩同在生成种子的根模型。 -/
theorem Td_seed_table_d.thread_tests_l (CM : M.Models ZFC)
    {ω D e F θ S A J P τ η W γ Y H : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (hw : M.IsOmega ω) (code : M.IsSetInjectionFromTo I e D P)
    (budget : Ic_rank_budget_d Z ω P τ η W) (γη : M.mem γ η) :
    ∀ C B, M.IsPowerSetOf C H → Fn0_d ω C B →
      ∃ T, M.mem C W ∧ M.mem B W ∧ M.mem T W ∧ Tree_d H T ∧
        (∀ t, M.mem t T ↔ Td_thread_node_d ω Y C B t) ∧
        ((¬ ∃ f, M.IsSetFunctionFromTo I f ω Y ∧
            ∀ n Q, Rd_entry_d n Q B → ∃ p, M.mem p Q ∧ Fn0_d n Y p ∧ M.MemberSubset p f) →
          ∃ β r, M.mem β W ∧ M.mem r W ∧ Cg_rank_d ω Y T β r) := by
  intro C B power tests
  have lim := budget.regular.isLimitOrdinal
  have cW := v_power_mem_l I budget.rank lim letters.words_mem power
  have wW := ZF.v_ordinal_mem_l I Z budget.rank budget.omega
  obtain ⟨K,kW,wK,cK⟩ := v_joint_bound_l I budget.rank wW cW
  have bW := v_relation_mem_l I budget.rank lim kW (F := B) (fun p hp => by
    obtain ⟨n,hn,Q,hQ,nQ⟩ := tests.1 p hp
    exact ⟨n,wK n hn,Q,cK Q hQ,nQ⟩)
  obtain ⟨T,tree,read,exactness⟩ := td_thread_tree_l Z hw letters.words tests
  refine ⟨T,cW,bW,v_subset_mem_l I budget.rank letters.words_mem tree.1,tree,read,fun no => ?_⟩
  obtain ⟨β,r,_,bW,rW,rank⟩ := seeds.rank_tests_l Z CM letters hw code budget γη T tree
    (fun f ff fb => no ⟨f,ff,(exactness f ff).mp fb⟩)
  exact ⟨β,r,bW,rW,rank⟩

end YesMetaZFC.SetTheory.LargeCardinal
