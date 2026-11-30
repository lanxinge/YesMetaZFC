import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureRankRepresentatives

/-! # 下降代表列与整塔不完备 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Rq_desc_test_d / rq_desc_test_m (P θ N F n A) in M using Z.1 :=
  ⟪∃ U, rd_entry0_sat_l(n,U,N) ∧ A ∈ U ∧
    ∀ k f g, KP.succ0_sat_l(n,k) → rd_entry0_sat_l(k,f,F) → rd_entry0_sat_l(n,g,F) →
      ∀ v ∈ A, Rq_drop_at_d(k,P,θ,f,g,v)⟫

private set_predicate Rq_thread_eval_d / rq_thread_eval_m (P w F n a) in M :=
  ⟪∃ f s, rd_entry0_sat_l(n,f,F) ∧ Fn0_d(n,P,s) ∧ s ⊆ w ∧ rd_entry0_sat_l(s,a,f)⟫

include Z in
/-- 收集全部后继检验。第零维使用全载体，因而同一个实际测试序列
    可以直接交给整塔可数完备性。 -/
theorem Rq_desc_reps_d.not_complete_l (CM : M.Models ZFC) {ω P θ U_t N S F : M.Domain}
    (desc : Rq_desc_reps_d ω P θ N S F) (hw : M.IsOmega ω) (tower : Rq_measure_tower_d ω P U_t N) :
    ¬ Rq_thread_complete_d ω P N := by
  classical
  intro complete
  let kp := ZF.modelsKP Z
  let ρ : Env M 4 := ⟨fun i => [F,N,θ,P].get i,fun _ => ω⟩
  let φ : BinarySchema 4 := {code := closedₛ (rq_desc_test_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n A : φ.denote ρ n A ↔ Rq_desc_test_d P θ N F n A := readₛ rq_desc_test_sat_l Z ..
  have fn := fn0_function_l kp desc.function
  obtain ⟨C,A,ff,table⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    by_cases ne : ∃ k, M.mem k n
    · obtain ⟨k,kw,s⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
      obtain ⟨f,_,kf⟩ := desc.function.2.1 k kw
      obtain ⟨g,_,ng⟩ := desc.function.2.1 n nw
      obtain ⟨U,B,nU,bU,lower⟩ := desc.drop k n f g s kf ng
      refine ⟨B,(sat n B).mpr ⟨U,nU,bU,fun i f' g' si if' ng' v vb => ?_⟩⟩
      have e := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal kp).mem kw) s si
      subst i
      have ef := fn.1.2 k f f' kf if'
      have eg := fn.1.2 n g g' ng ng'
      exact ef ▸ eg ▸ lower v vb
    · obtain ⟨U,_,nU⟩ := tower.function.2.1 n nw
      obtain ⟨X,_,u,_⟩ := tower.measures n U nU
      exact ⟨X,(sat n X).mpr ⟨U,nU,u.1.2.1,fun k f g s _ _ _ _ => (ne ⟨k,s.predecessor_mem⟩).elim⟩⟩)
  have test {n B} (nB : Rd_entry_d n B A) := (sat n B).mp (table n B nB)
  have large : Rq_thread_large_d N A := fun n B nB => by
    obtain ⟨U,nU,bU,_⟩ := test nB
    exact ⟨U,nU,bU⟩
  obtain ⟨w,fw,thread⟩ := complete C A (fn0_of_function_l kp ff) large
  let wf := fn0_function_l kp fw
  have unique {n s t} (fs : Fn0_d n P s) (ft : Fn0_d n P t)
      (sw : M.MemberSubset s w) (tw : M.MemberSubset t w) : s = t :=
    ((ds_restrict_iff_l I (fn0_function_l kp fs) wf.1).mpr sw).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l kp ft) wf.1).mpr tw)
  let ξ : Env M 3 := ⟨fun i => [F,w,P].get i,fun _ => w⟩
  let ψ : BinarySchema 3 := {code := closedₛ rq_thread_eval_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have value n a : ψ.denote ξ n a ↔ Rq_thread_eval_d P w F n a := readₛ rq_thread_eval_sat_l Z.1 ..
  obtain ⟨G,fn',eval⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := ω) (target := θ)
    (fun n nw => by
      obtain ⟨f,_,nf⟩ := desc.function.2.1 n nw
      obtain ⟨X,xx,hf⟩ := desc.words n f nf
      obtain ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw wf nw
      have fs := fn0_of_function_l kp sf
      obtain ⟨a,_,sa⟩ := hf.2.1 s ((xx s).mpr fs)
      exact ⟨a,(value n a).mpr ⟨f,s,nf,fs,(ds_restrict_iff_l I sf wf.1).mp cut,sa⟩⟩)
    (fun n _ a b ha hb => by
      obtain ⟨f,s,nf,fs,sw,sa⟩ := (value n a).mp ha
      obtain ⟨g,t,ng,ft,tw,tb⟩ := (value n b).mp hb
      have eg := fn.1.2 n f g nf ng
      subst g
      have et := unique fs ft sw tw
      subst t
      obtain ⟨X,_,hf⟩ := desc.words n f nf
      exact (fn0_function_l kp hf).1.2 s a b sa tb)
    (fun n a _ ha => by
      obtain ⟨f,s,nf,_,_,sa⟩ := (value n a).mp ha
      obtain ⟨X,_,hf⟩ := desc.words n f nf
      exact (hf.bound_l sa).2)
  obtain ⟨R,well,edges⟩ := wf_membership_l Z θ
  apply wf_no_desc_l Z hw well (fn0_of_function_l kp fn')
  intro n m a b suc na mb
  obtain ⟨f,s,nf,fs,sw,sa⟩ := (value n a).mp ((eval n a).mp na).2
  obtain ⟨g,t,mg,ft,tw,tb⟩ := (value m b).mp ((eval m b).mp mb).2
  obtain ⟨B,_,mB⟩ := ff.2.2 m (fn'.input_mem_of_pairMember mb)
  obtain ⟨v,vB,fv,vw⟩ := thread m B mB
  obtain ⟨_,_,_,lower⟩ := test mB
  obtain ⟨u,fu,uv,c,cθ,d,dθ,uc,vd,dc⟩ := lower n f g suc nf mg v vB
  have eu := unique fu fs (fun x h => vw x (uv x h)) sw
  have ev := unique fv ft vw tw
  subst u v
  obtain ⟨X,_,hf⟩ := desc.words n f nf
  obtain ⟨Y,_,hg⟩ := desc.words m g mg
  have ea := (fn0_function_l kp hf).1.2 s c a uc sa
  have eb := (fn0_function_l kp hg).1.2 t d b vd tb
  exact (edges b a).mpr ⟨fn'.output_mem_of_pairMember mb,fn'.output_mem_of_pairMember na,ea ▸ eb ▸ dc⟩

/-- 每个坏塔的见证树都使用同一词域上的预先固定序数界。 -/
theorem rq_bad_tower_reps_l (CM : M.Models ZFC) {ω P H θ U_t N : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω P H) (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual I θ H) (tower : Rq_measure_tower_d ω P U_t N) :
    (¬ Rq_thread_complete_d ω P N) ↔ ∃ S F, Rq_desc_reps_d ω P θ N S F := by
  classical
  refine ⟨?_,fun ⟨S,F,desc⟩ => desc.not_complete_l Z CM hw tower⟩
  intro bad
  apply Classical.byContradiction
  intro no
  apply bad
  intro C A tests large
  apply Classical.byContradiction
  intro noThread
  obtain ⟨T,tree,branches,levels⟩ := rq_thread_tree_l Z CM hw space tower tests large
  obtain ⟨α,R,αθ,rank⟩ := rq_tree_rank_bounded_l Z CM hw space tree oθ size
    (fun f ff path => noThread ⟨f,fn0_of_function_l (ZF.modelsKP Z) ff,(branches f ff).mp path⟩)
  exact no (rq_rank_reps_l Z CM space tree tower oθ αθ αθ rank levels)

end YesMetaZFC.SetTheory.LargeCardinal
