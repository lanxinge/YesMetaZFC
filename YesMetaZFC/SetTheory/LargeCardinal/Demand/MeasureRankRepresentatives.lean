import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower
import YesMetaZFC.SetTheory.Filter.Finite

section _merged_0_MeasureThreadRank
/-! # 坏塔线程的实际有界秩 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Rq_measure_tower_d (ω P U_t N : M.Domain) : Prop where
  function : Fn0_d ω U_t N
  coherent : Td_coherent_tower_d P N
  measures : ∀ n U, Rd_entry_d n U N → ∃ X, Rq_words_d n P X ∧
    FilterZF.Maximal_d (ℳ := M) X U ∧ FilterZF.Cc_d ω X U

noncomputable def Rq_thread_large_d (N A : M.Domain) : Prop :=
  ∀ n Q, Rd_entry_d n Q A → ∃ U, Rd_entry_d n U N ∧ M.mem Q U

/-- 可数完备性量化所有内部实际测试序列及共同线程。 -/
noncomputable def Rq_thread_complete_d (ω P N : M.Domain) : Prop :=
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
  obtain_dep ⟨E,edges⟩ := tree_edges_l I Z ω T
  obtain_dep ⟨α,F,oα,fn,onto,rank⟩ :=
    wr_exists_l I Z (tree_wf_dc_l I Z hw (ZFC.dc_l I CM hw) space tree edges no)
  obtain_dep ⟨j,jf⟩ := ZFC.surjection_bound_l I CM fn onto
  obtain_dep ⟨k,kf⟩ := ZF.exists_inclusionInjection Z I tree.1
  have αH := ZF.exists_compositionInjection Z I jf kf
  have below : M.mem α θ := by
    rcases oα.trichotomy Z.1 oθ (KP.difference_exists_d kp) (KP.intersection_exists_d kp α θ) with eq | low | high
    · exact (size (Z.1.eq_of_same_members α θ eq ▸ αH)).elim
    · exact low
    · obtain_dep ⟨j,jf⟩ := ZF.exists_inclusionInjection Z I (oα.transitive.memberSubset high)
      obtain_dep ⟨k,kf⟩ := αH
      exact (size (ZF.exists_compositionInjection Z I jf kf)).elim
  let ff := fn0_of_function_l kp fn
  have drops s t a b (sa : Rd_entry_d s a F) (tb : Rd_entry_d t b F)
      (step : Tb_step_d ω P s t) : M.mem b a := by
    have st := fn.input_mem_of_pairMember sa
    have tt := fn.input_mem_of_pairMember tb
    exact ((rank.2.2 s a sa).2 b).mpr ⟨t,b,tt,(edges.2 s t).mpr
      ⟨st,tt,(tb_step_l Z hw space (tree.1 s st) (tree.1 t tt)).mp step⟩,tb,.inl rfl⟩
  exact_pack ⟨α,F,below,oα,ff,drops,tb_rank_prefix_l Z hw space tree oα ff drops⟩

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
  obtain_dep ⟨T,tree,read,branches⟩ := td_thread_tree_l Z hw space tests
  refine ⟨T,tree,branches,fun n U X nU xx => ?_⟩
  have nw := (tower.function.bound_l nU).1
  obtain_dep ⟨X',xx',u,_⟩ := tower.measures n U nU
  have e := Z.1.eq_of_same_members X' X fun x => (xx' x).trans (xx x).symm
  subst X'
  obtain_dep ⟨m,suc,mw⟩ := hw.1.2 n nw
  have extend {k} (km : M.mem k m) : M.mem k n ∨ k = n :=
    ((suc k).mp km).elim Or.inl (fun h => .inr (Z.1.eq_of_same_members _ _ h))
  let ρ : Env M 4 := ⟨fun i => [U,A,X,P].get i,fun _ => n⟩
  let φ : BinarySchema 4 := {code := closedₛ (rq_thread_pull_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat k E : φ.denote ρ k E ↔ Rq_thread_pull_d P X A U k E := readₛ rq_thread_pull_sat_l Z.1 ..
  obtain_dep ⟨D,F,fn,table⟩ := ZFC.collect_choice_l I CM φ ρ m (fun k km => by
    have kw := hw.transitive kp m mw k km
    obtain_dep ⟨Q,_,kQ⟩ := tests.2.1 k kw
    obtain_dep ⟨V,kV,qV⟩ := large k Q kQ
    have kn : M.MemberSubset k n := (extend km).elim
      ((hw.isOrdinal kp).mem nw).transitive.memberSubset (fun e x h => e ▸ h)
    obtain_dep ⟨Y,W,y,w,proj⟩ := tower.coherent k n V U kV nU kn
    have eq := Z.1.eq_of_same_members W X fun x => (w x).trans (xx x).symm
    subst W
    obtain_dep ⟨Y',y',v,_⟩ := tower.measures k V kV
    have eq := Z.1.eq_of_same_members Y' Y fun x => (y' x).trans (y x).symm
    subst Y'
    have sub := v.1.1 Q qV
    obtain_dep ⟨E,law,mem⟩ := proj Q sub
    exact ⟨E,(sat k E).mpr ⟨mem.mp qV,Q,kQ,fun x => (law x).trans (and_congr_right fun _ =>
      exists_congr fun p => and_congr_right fun pQ => ⟨fun px => ⟨(y p).mp (sub p pQ),px⟩,And.right⟩)⟩⟩)
  have each {k E} (kE : Rd_entry_d k E F) := (sat k E).mp (table k E kE)
  have all : Fn0_d m U F := fn0_of_function_l kp ⟨fn.1,fn.2.1,fun k km =>
    (fn.2.2 k km).imp fun E h => ⟨(each h.2).1,h.2⟩⟩
  obtain_dep ⟨B,bU,contained⟩ := FilterZF.finite_meet_l Z hw u.1.base_l m mw F all
  obtain_dep ⟨L,level⟩ := KP.intersection_exists_d kp X T
  have lsub x (hx : M.mem x L) := ((level x).mp hx).1
  refine ⟨L,u.1.2.2.1 B L bU ?_ lsub,level⟩
  intro x xb
  have xX := u.1.1 B bU x xb
  refine (level x).mpr ⟨xX,(read x).mpr ⟨n,nw,(xx x).mp xX,?_⟩⟩
  intro k kw kn Q qC kQ
  have km := (suc k).mpr (kn.elim Or.inl (fun eq => .inr (fun y => eq ▸ Iff.rfl)))
  obtain_dep ⟨E,_,kE⟩ := fn.2.2 k km
  obtain_dep ⟨Q',kQ',law⟩ := (each kE).2
  have eq := (fn0_function_l kp tests).1.2 k Q' Q kQ' kQ
  exact eq ▸ ((law x).mp (contained k E km kE x xb)).2

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureThreadRank

section _merged_1_MeasureRankRepresentatives
/-! # 从坏线程树的有界秩到共同的下降代表列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_drop_at_d / rq_drop_at_m (n P θ f g v) in M :=
  ⟪∃ u, Fn0_d(n,P,u) ∧ u ⊆ v ∧ ∃ a ∈ θ, ∃ b ∈ θ,
    rd_entry0_sat_l(u,a,f) ∧ rd_entry0_sat_l(v,b,g) ∧ b ∈ a⟫

/-- 代表列是原模型中的一张实际图，每个后继测度集中于严格下降的词。 -/
structure Rq_desc_reps_d (ω P θ N S F : M.Domain) : Prop where
  function : Fn0_d ω S F
  words : ∀ n f, Rd_entry_d n f F → ∃ X, Rq_words_d n P X ∧ Fn0_d X θ f
  drop : ∀ n m f g, M.SuccessorOf m n → Rd_entry_d n f F → Rd_entry_d m g F →
    ∃ U B, Rd_entry_d m U N ∧ M.mem B U ∧ ∀ v, M.mem v B → Rq_drop_at_d n P θ f g v

private set_predicate Rq_rank_value_d / rq_rank_value_m (T R z v a) in M using Z.1 :=
  ⟪(v ∈ T ∧ rd_entry0_sat_l(v,a,R)) ∨ (v ∉ T ∧ Formula.satisfies_extensionalEq_iff_eq(a,z))⟫

private set_predicate Rq_rank_rep_d / rq_rank_rep_m (P θ T R z n f) in M using Z.1 :=
  ⟪∃ X, Rq_words_d(n,P,X) ∧ Fn0_d(X,θ,f) ∧
    ∀ v a, rd_entry0_sat_l(v,a,f) ↔ v ∈ X ∧ rq_rank_value_sat_l(T,R,z,v,a)⟫

/-- 在好前缀上取树秩，在其余词上补同一默认序数。每维的代表函数和整列
    都是通过原模型的实际分离、替换与选择取得的集合。 -/
theorem rq_rank_reps_l (CM : M.Models ZFC)
    {ω P H U_t N T θ α R z : M.Domain}
    (space : Fseq_space_d I ω P H) (tree : Tree_d H T)
    (tower : Rq_measure_tower_d ω P U_t N) (oθ : M.IsOrdinal θ) (αθ : M.mem α θ) (zθ : M.mem z θ)
    (rank : Cg_rank_d ω P T α R)
    (levels : ∀ n U X, Rd_entry_d n U N → Rq_words_d n P X →
      ∃ L, M.mem L U ∧ ∀ x, M.mem x L ↔ M.mem x X ∧ M.mem x T) :
    ∃ S F, Rq_desc_reps_d ω P θ N S F := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 5 := ⟨fun i => [z,R,T,θ,P].get i,fun _ => z⟩
  let φ : BinarySchema 5 := {code := closedₛ rq_rank_rep_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n f : φ.denote ρ n f ↔ Rq_rank_rep_d P θ T R z n f :=
    readₛ rq_rank_rep_sat_l Z Z ..
  obtain_dep ⟨S,F,fn,table⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    obtain_dep ⟨X,words⟩ := ZF.exists_functionSpace Z I n P
    let ξ : Env M 3 := ⟨fun i => [z,R,T].get i,fun _ => z⟩
    let ψ : BinarySchema 3 := {code := closedₛ rq_rank_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read v a : ψ.denote ξ v a ↔ Rq_rank_value_d T R z v a := readₛ rq_rank_value_sat_l Z ..
    obtain_dep ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := X) (target := θ)
      (fun v hv => by
        classical
        by_cases ht : M.mem v T
        · obtain_dep ⟨a,_,va⟩ := rank.function.2.1 v ht
          exact ⟨a,(read v a).mpr (.inl ⟨ht,va⟩)⟩
        · exact ⟨z,(read v z).mpr (.inr ⟨ht,rfl⟩)⟩)
      (fun v hv a b ha hb => by
        rcases (read v a).mp ha with ⟨ht,va⟩ | ⟨nt,eq⟩
        · rcases (read v b).mp hb with ⟨_,vb⟩ | ⟨no,_⟩
          · exact (fn0_function_l kp rank.function).1.2 v a b va vb
          · exact (no ht).elim
        · rcases (read v b).mp hb with ⟨ht,_⟩ | ⟨_,eq'⟩
          · exact (nt ht).elim
          · exact eq.trans eq'.symm)
      (fun v a hv ha => ((read v a).mp ha).elim
        (fun h => oθ.transitive α αθ a (rank.function.bound_l h.2).2)
        (fun h => h.2.symm ▸ zθ))
    exact ⟨f,(sat n f).mpr ⟨X,(rq_words_l Z).mpr words,fn0_of_function_l kp ff,
      fun v a => (graph v a).trans (and_congr_right fun _ => read v a)⟩⟩)
  have row {n f} (nf : Rd_entry_d n f F) := (sat n f).mp (table n f nf)
  refine ⟨S,F,fn0_of_function_l kp fn,fun n f nf => ?_,?_⟩
  · obtain_dep ⟨X,xx,ff,_⟩ := row nf
    exact ⟨X,xx,ff⟩
  intro n m f g suc nf mg
  obtain_dep ⟨X,xx,ff,rf⟩ := row nf
  obtain_dep ⟨Y,yy,fg,rg⟩ := row mg
  have nw := fn.input_mem_of_pairMember nf
  have mw := fn.input_mem_of_pairMember mg
  obtain_dep ⟨U,_,mU⟩ := tower.function.2.1 m mw
  obtain_dep ⟨L,lU,law⟩ := levels m U Y mU yy
  refine ⟨U,L,mU,lU,fun v vl => ?_⟩
  obtain_dep ⟨vy,vt⟩ := (law v).mp vl
  have fv := fn0_function_l kp ((yy v).mp vy)
  obtain_dep ⟨u,cut⟩ := ZF.exists_restriction Z I v n
  have fu := cut.isSetFunctionFromTo fv (fun i hi => (suc i).mpr (.inl hi))
  have uv := (ds_restrict_iff_l I fu fv.1).mp cut
  have ut := tree.2 v vt u ((space u).mpr ⟨n,nw,fu⟩) uv
  have ux := (xx u).mpr (fn0_of_function_l kp fu)
  obtain_dep ⟨a,_,ua⟩ := rank.function.2.1 u ut
  obtain_dep ⟨b,_,vb⟩ := rank.function.2.1 v vt
  have ua' := (rf u a).mpr ⟨ux,.inl ⟨ut,ua⟩⟩
  have vb' := (rg v b).mpr ⟨vy,.inl ⟨vt,vb⟩⟩
  exact_pack ⟨u,fn0_of_function_l kp fu,uv,a,(ff.bound_l ua').2,b,(fg.bound_l vb').2,ua',vb',
    rank.decrease u v a b ua vb ⟨n,nw,m,mw,fn0_of_function_l kp fu,fn0_of_function_l kp fv,suc,uv⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureRankRepresentatives
