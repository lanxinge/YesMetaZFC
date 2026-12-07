import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureRankRepresentatives

section _merged_0_MeasureTowerDescent
/-! # 下降代表列与整塔不完备 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨C,A,ff,table⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    by_cases ne : ∃ k, M.mem k n
    · obtain_dep ⟨k,kw,s⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
      obtain_dep ⟨f,_,kf⟩ := desc.function.2.1 k kw
      obtain_dep ⟨g,_,ng⟩ := desc.function.2.1 n nw
      obtain_dep ⟨U,B,nU,bU,lower⟩ := desc.drop k n f g s kf ng
      refine ⟨B,(sat n B).mpr ⟨U,nU,bU,fun i f' g' si if' ng' v vb => ?_⟩⟩
      have e := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal kp).mem kw) s si
      subst i
      have ef := fn.1.2 k f f' kf if'
      have eg := fn.1.2 n g g' ng ng'
      exact ef ▸ eg ▸ lower v vb
    · obtain_dep ⟨U,_,nU⟩ := tower.function.2.1 n nw
      obtain_dep ⟨X,_,u,_⟩ := tower.measures n U nU
      exact ⟨X,(sat n X).mpr ⟨U,nU,u.1.2.1,fun k f g s _ _ _ _ => (ne ⟨k,s.predecessor_mem⟩).elim⟩⟩)
  have test {n B} (nB : Rd_entry_d n B A) := (sat n B).mp (table n B nB)
  have large : Rq_thread_large_d N A := fun n B nB => by
    obtain_dep ⟨U,nU,bU,_⟩ := test nB
    exact ⟨U,nU,bU⟩
  obtain_dep ⟨w,fw,thread⟩ := complete C A (fn0_of_function_l kp ff) large
  let wf := fn0_function_l kp fw
  have unique {n s t} (fs : Fn0_d n P s) (ft : Fn0_d n P t)
      (sw : M.MemberSubset s w) (tw : M.MemberSubset t w) : s = t :=
    ((ds_restrict_iff_l I (fn0_function_l kp fs) wf.1).mpr sw).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l kp ft) wf.1).mpr tw)
  let ξ : Env M 3 := ⟨fun i => [F,w,P].get i,fun _ => w⟩
  let ψ : BinarySchema 3 := {code := closedₛ rq_thread_eval_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have value n a : ψ.denote ξ n a ↔ Rq_thread_eval_d P w F n a := readₛ rq_thread_eval_sat_l Z.1 ..
  obtain_dep ⟨G,fn',eval⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := ω) (target := θ)
    (fun n nw => by
      obtain_dep ⟨f,_,nf⟩ := desc.function.2.1 n nw
      obtain_dep ⟨X,xx,hf⟩ := desc.words n f nf
      obtain_dep ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw wf nw
      have fs := fn0_of_function_l kp sf
      obtain_dep ⟨a,_,sa⟩ := hf.2.1 s ((xx s).mpr fs)
      exact ⟨a,(value n a).mpr ⟨f,s,nf,fs,(ds_restrict_iff_l I sf wf.1).mp cut,sa⟩⟩)
    (fun n _ a b ha hb => by
      obtain_dep ⟨f,s,nf,fs,sw,sa⟩ := (value n a).mp ha
      obtain_dep ⟨g,t,ng,ft,tw,tb⟩ := (value n b).mp hb
      have eg := fn.1.2 n f g nf ng
      subst g
      have et := unique fs ft sw tw
      subst t
      obtain_dep ⟨X,_,hf⟩ := desc.words n f nf
      exact (fn0_function_l kp hf).1.2 s a b sa tb)
    (fun n a _ ha => by
      obtain_dep ⟨f,s,nf,_,_,sa⟩ := (value n a).mp ha
      obtain_dep ⟨X,_,hf⟩ := desc.words n f nf
      exact (hf.bound_l sa).2)
  obtain_dep ⟨R,well,edges⟩ := wf_membership_l Z θ
  apply wf_no_desc_l Z hw well (fn0_of_function_l kp fn')
  intro n m a b suc na mb
  obtain_dep ⟨f,s,nf,fs,sw,sa⟩ := (value n a).mp ((eval n a).mp na).2
  obtain_dep ⟨g,t,mg,ft,tw,tb⟩ := (value m b).mp ((eval m b).mp mb).2
  obtain_dep ⟨B,_,mB⟩ := ff.2.2 m (fn'.input_mem_of_pairMember mb)
  obtain_dep ⟨v,vB,fv,vw⟩ := thread m B mB
  obtain_dep ⟨_,_,_,lower⟩ := test mB
  obtain_dep ⟨u,fu,uv,c,cθ,d,dθ,uc,vd,dc⟩ := lower n f g suc nf mg v vB
  have eu := unique fu fs (fun x h => vw x (uv x h)) sw
  have ev := unique fv ft vw tw
  subst u v
  obtain_dep ⟨X,_,hf⟩ := desc.words n f nf
  obtain_dep ⟨Y,_,hg⟩ := desc.words m g mg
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
  obtain_dep ⟨T,tree,branches,levels⟩ := rq_thread_tree_l Z CM hw space tower tests large
  obtain_dep ⟨α,R,αθ,rank⟩ := rq_tree_rank_bounded_l Z CM hw space tree oθ size
    (fun f ff path => noThread ⟨f,fn0_of_function_l (ZF.modelsKP Z) ff,(branches f ff).mp path⟩)
  exact no (rq_rank_reps_l Z CM space tree tower oθ αθ αθ rank levels)

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureTowerDescent

section _merged_1_MeasureTowerQuotientTable
/-! # 全部实际维数上的序数值商表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_ordinal_spec_d / rq_ordinal_spec_m (X θ U G δ q) in M using Z.1 :=
  ⟪Rq_words_d(X,θ,G) ∧ Formula.satisfies_isOrdinal_iff(δ) ∧ Fn0_d(G,δ,q) ∧
    (∀ a ∈ δ, ∃ f ∈ G, rd_entry0_sat_l(f,a,q)) ∧
    ∀ f g a b, rd_entry0_sat_l(f,a,q) → rd_entry0_sat_l(g,b,q) →
      (Formula.satisfies_extensionalEq_iff_eq(a,b) ↔ rp_eq_sat_l(θ,U,f,g)) ∧
      (a ∈ b ↔ ∃ A ∈ U, ∀ x ∈ A, Rq_point_d(θ,f,g,x))⟫

theorem rq_ordinal_spec_l {X θ U G δ q : M.Domain} :
    Rq_ordinal_spec_d X θ U G δ q ↔ Rq_ordinal_quotient_d Z X θ U G δ q := by
  let kp := ZF.modelsKP Z
  exact ⟨fun ⟨space,o,ff,onto,read⟩ => ⟨(rq_words_l Z).mp space,o,fn0_function_l kp ff,onto,read⟩,
    fun h => ⟨(rq_words_l Z).mpr h.space,h.ordinal,fn0_of_function_l kp h.function,h.onto,h.read⟩⟩

set_predicate Rq_tower_row_d / rq_tower_row_m (P θ N n c) in M using Z, Z.1 :=
  ⟪∃ U X G δ q, rd_entry0_sat_l(n,U,N) ∧ Rd_quad_d(c,X,G,δ,q) ∧
    Rq_words_d(n,P,X) ∧ rq_ordinal_spec_sat_l(X,θ,U,G,δ,q)⟫

structure Rq_tower_quotients_d (ω P θ N C J : M.Domain) : Prop where
  function : Fn0_d ω C J
  row : ∀ n c, Rd_entry_d n c J → Rq_tower_row_d P θ N n c

include Z in
/-- 按实际维数同时收集规范序数商。每行的原测度由同一塔图读出。 -/
theorem rq_tower_quotients_l (CM : M.Models ZFC) {ω P θ U_t N : M.Domain}
    (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (tower : Rq_measure_tower_d ω P U_t N) :
    ∃ C J, Rq_tower_quotients_d ω P θ N C J := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [N,θ,P].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ rq_tower_row_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n c : φ.denote ρ n c ↔ Rq_tower_row_d P θ N n c := readₛ rq_tower_row_sat_l Z ..
  obtain_dep ⟨C,J,fn,graph⟩ := ZFC.collect_choice_l I CM φ ρ ω fun n nw => by
    obtain_dep ⟨U,_,nU⟩ := tower.function.2.1 n nw
    obtain_dep ⟨X,xx,u,cc⟩ := tower.measures n U nU
    obtain_dep ⟨G,δ,q,h⟩ := rq_ordinal_quotient_l Z hw (ZFC.dc_l I CM hw) oθ ne u cc
    obtain_dep ⟨c,code⟩ := rd_quad_exists_l kp X G δ q
    exact ⟨c,(sat n c).mpr ⟨U,X,G,δ,q,nU,code,xx,(rq_ordinal_spec_l Z).mpr h⟩⟩
  exact ⟨C,J,fn0_of_function_l kp fn,fun n c h => (sat n c).mp (graph n c h)⟩

include Z in
/-- 表中的词域由维数唯一决定，故可直接读取该商所用测度的实际滤子性质。 -/
theorem Rq_measure_tower_d.filter_l {ω P U_t N n U X : M.Domain}
    (tower : Rq_measure_tower_d ω P U_t N) (nU : Rd_entry_d n U N)
    (xx : Rq_words_d n P X) : FilterZF.Maximal_d (ℳ := M) X U := by
  obtain_dep ⟨Y,yy,u,_⟩ := tower.measures n U nU
  exact Z.1.eq_of_same_members Y X (fun t => (yy t).trans (xx t).symm) ▸ u

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureTowerQuotientTable
