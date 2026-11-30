import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower
import YesMetaZFC.SetTheory.Filter.Finite

/-! # 坏塔线程的实际有界秩 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

structure Rq_measure_tower_d (ω P U_t N : M.Domain) : Prop where
  function : Fn0_d ω U_t N
  coherent : Td_coherent_tower_d P N
  measures : ∀ n U, Rd_entry_d n U N → ∃ X, Rq_words_d n P X ∧
    FilterZF.Maximal_d (ℳ := M) X U ∧ FilterZF.Cc_d ω X U

def Rq_thread_large_d (N A : M.Domain) : Prop :=
  ∀ n Q, Rd_entry_d n Q A → ∃ U, Rd_entry_d n U N ∧ M.mem Q U

/-- 可数完备性量化所有内部实际测试序列及共同线程。 -/
def Rq_thread_complete_d (ω P N : M.Domain) : Prop :=
  ∀ C A, Fn0_d ω C A → Rq_thread_large_d N A →
    ∃ f, Fn0_d ω P f ∧ ∀ n Q, Rd_entry_d n Q A →
      ∃ p, M.mem p Q ∧ Fn0_d n P p ∧ M.MemberSubset p f

/-- 树秩的规范值域由树节点满射得到，因此同一字母表上的全部无枝树
    可使用同一个不注入词域的序数。 -/
theorem rq_tree_rank_bounded_l (CM : M.Models ZFC) {ω P H T θ : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω P H) (tree : Tree_d H T)
    (oθ : M.IsOrdinal θ) (size : ¬ M.CardinalLessOrEqual I θ H)
    (no : ∀ f, M.IsSetFunctionFromTo I f ω P → ¬ Branch_d H T f) :
    ∃ α F, M.mem α θ ∧ Cg_rank_d ω P T α F := by
  let kp := ZF.modelsKP Z
  obtain ⟨E,edges⟩ := tree_edges_l I Z ω T
  obtain ⟨α,F,oα,fn,onto,rank⟩ :=
    wr_exists_l I Z (tree_wf_dc_l I Z hw (ZFC.dc_l I CM hw) space tree edges no)
  obtain ⟨j,jf⟩ := ZFC.surjection_bound_l I CM fn onto
  obtain ⟨k,kf⟩ := ZF.exists_inclusionInjection Z I tree.1
  have αH := ZF.exists_compositionInjection Z I jf kf
  have below : M.mem α θ := by
    rcases oα.trichotomy Z.1 oθ (KP.difference_exists_d kp) (KP.intersection_exists_d kp α θ) with eq | low | high
    · exact (size (Z.1.eq_of_same_members α θ eq ▸ αH)).elim
    · exact low
    · obtain ⟨j,jf⟩ := ZF.exists_inclusionInjection Z I (oα.transitive.memberSubset high)
      obtain ⟨k,kf⟩ := αH
      exact (size (ZF.exists_compositionInjection Z I jf kf)).elim
  let ff := fn0_of_function_l kp fn
  have drops s t a b (sa : Rd_entry_d s a F) (tb : Rd_entry_d t b F)
      (step : Tb_step_d ω P s t) : M.mem b a := by
    have st := fn.input_mem_of_pairMember sa
    have tt := fn.input_mem_of_pairMember tb
    exact ((rank.2.2 s a sa).2 b).mpr ⟨t,b,tt,(edges.2 s t).mpr
      ⟨st,tt,(tb_step_l Z hw space (tree.1 s st) (tree.1 t tt)).mp step⟩,tb,.inl rfl⟩
  exact ⟨α,F,below,oα,ff,drops,tb_rank_prefix_l Z hw space tree oα ff drops⟩

private set_predicate Rq_thread_pull_d / rq_thread_pull_m (P X A U k E) in M :=
  ⟪E ∈ U ∧ ∃ Q, rd_entry0_sat_l(k,Q,A) ∧
    ∀ x, x ∈ E ↔ x ∈ X ∧ ∃ p ∈ Q, Fn0_d(k,P,p) ∧ p ⊆ x⟫

/-- 取共同线程的前缀树。每个实际维数上的树截面属于该维原测度。 -/
theorem rq_thread_tree_l (CM : M.Models ZFC)
    {ω P H U_t N C A : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω P H)
    (tower : Rq_measure_tower_d ω P U_t N) (tests : Fn0_d ω C A) (large : Rq_thread_large_d N A) :
    ∃ T, Tree_d H T ∧
      (∀ f, M.IsSetFunctionFromTo I f ω P →
        (Branch_d H T f ↔ ∀ n Q, Rd_entry_d n Q A →
          ∃ p, M.mem p Q ∧ Fn0_d n P p ∧ M.MemberSubset p f)) ∧
      ∀ n U X, Rd_entry_d n U N → Rq_words_d n P X →
        ∃ L, M.mem L U ∧ ∀ x, M.mem x L ↔ M.mem x X ∧ M.mem x T := by
  let kp := ZF.modelsKP Z
  obtain ⟨T,tree,read,branches⟩ := td_thread_tree_l Z hw space tests
  refine ⟨T,tree,branches,fun n U X nU xx => ?_⟩
  have nw := (tower.function.bound_l nU).1
  obtain ⟨X',xx',u,_⟩ := tower.measures n U nU
  have e := Z.1.eq_of_same_members X' X fun x => (xx' x).trans (xx x).symm
  subst X'
  obtain ⟨m,suc,mw⟩ := hw.1.2 n nw
  have extend {k} (km : M.mem k m) : M.mem k n ∨ k = n :=
    ((suc k).mp km).elim Or.inl (fun h => .inr (Z.1.eq_of_same_members _ _ h))
  let ρ : Env M 4 := ⟨fun i => [U,A,X,P].get i,fun _ => n⟩
  let φ : BinarySchema 4 := {code := closedₛ (rq_thread_pull_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat k E : φ.denote ρ k E ↔ Rq_thread_pull_d P X A U k E := readₛ rq_thread_pull_sat_l Z.1 ..
  obtain ⟨D,F,fn,table⟩ := ZFC.collect_choice_l I CM φ ρ m (fun k km => by
    have kw := hw.transitive kp m mw k km
    obtain ⟨Q,_,kQ⟩ := tests.2.1 k kw
    obtain ⟨V,kV,qV⟩ := large k Q kQ
    have kn : M.MemberSubset k n := (extend km).elim
      ((hw.isOrdinal kp).mem nw).transitive.memberSubset (fun e x h => e ▸ h)
    obtain ⟨Y,W,y,w,proj⟩ := tower.coherent k n V U kV nU kn
    have eq := Z.1.eq_of_same_members W X fun x => (w x).trans (xx x).symm
    subst W
    obtain ⟨Y',y',v,_⟩ := tower.measures k V kV
    have eq := Z.1.eq_of_same_members Y' Y fun x => (y' x).trans (y x).symm
    subst Y'
    have sub := v.1.1 Q qV
    obtain ⟨E,law,mem⟩ := proj Q sub
    exact ⟨E,(sat k E).mpr ⟨mem.mp qV,Q,kQ,fun x => (law x).trans (and_congr_right fun _ =>
      exists_congr fun p => and_congr_right fun pQ => ⟨fun px => ⟨(y p).mp (sub p pQ),px⟩,And.right⟩)⟩⟩)
  have each {k E} (kE : Rd_entry_d k E F) := (sat k E).mp (table k E kE)
  have all : Fn0_d m U F := fn0_of_function_l kp ⟨fn.1,fn.2.1,fun k km =>
    (fn.2.2 k km).imp fun E h => ⟨(each h.2).1,h.2⟩⟩
  obtain ⟨B,bU,contained⟩ := FilterZF.finite_meet_l Z hw u.1.base_l m mw F all
  obtain ⟨L,level⟩ := KP.intersection_exists_d kp X T
  have lsub x (hx : M.mem x L) := ((level x).mp hx).1
  refine ⟨L,u.1.2.2.1 B L bU ?_ lsub,level⟩
  intro x xb
  have xX := u.1.1 B bU x xb
  refine (level x).mpr ⟨xX,(read x).mpr ⟨n,nw,(xx x).mp xX,?_⟩⟩
  intro k kw kn Q qC kQ
  have km := (suc k).mpr (kn.elim Or.inl (fun eq => .inr (fun y => eq ▸ Iff.rfl)))
  obtain ⟨E,_,kE⟩ := fn.2.2 k km
  obtain ⟨Q',kQ',law⟩ := (each kE).2
  have eq := (fn0_function_l kp tests).1.2 k Q' Q kQ' kQ
  exact eq ▸ ((law x).mp (contained k E km kE x xb)).2

end YesMetaZFC.SetTheory.LargeCardinal
