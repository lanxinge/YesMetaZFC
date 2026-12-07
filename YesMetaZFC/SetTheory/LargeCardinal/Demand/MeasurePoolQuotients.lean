import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonRanks

/-! # 按原测度池统一编号的规范商和坏候选标签 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Rq_pool_row_d / rq_pool_row_m (ω P θ U c) in M using Z, Z.1 :=
  ⟪∃ n ∈ ω, ∃ X G δ q, Rd_quad_d(c,X,G,δ,q) ∧ Rq_words_d(n,P,X) ∧
    FilterZF.maximal_sat_d(X,U) ∧ rq_ordinal_spec_sat_l(X,θ,U,G,δ,q)⟫

structure Rq_pool_quotients_d (ω P θ U_t C J : M.Domain) : Prop where
  function : Fn0_d U_t C J
  row : ∀ U c, Rd_entry_d U c J → ∃ n X G δ q, M.mem n ω ∧ Rd_quad_d c X G δ q ∧
    Rq_words_d n P X ∧ FilterZF.Maximal_d (ℳ := M) X U ∧ Rq_ordinal_quotient_d Z X θ U G δ q

/-- 规范商表只使用原测度池和固定序数界，因而对所有实数和有限候选共用。 -/
theorem rq_pool_quotients_l (CM : M.Models ZFC) {ω P θ U_t : M.Domain}
    (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (pool : Rq_measure_pool_d ω P U_t) :
    ∃ C J, Rq_pool_quotients_d Z ω P θ U_t C J := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [θ,P,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ rq_pool_row_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat U c : φ.denote ρ U c ↔ Rq_pool_row_d ω P θ U c := readₛ rq_pool_row_sat_l Z ..
  obtain_dep ⟨C,J,fn,graph⟩ := ZFC.collect_choice_l I CM φ ρ U_t (fun U u_t => by
    obtain_dep ⟨n,X,nw,xx,u,cc⟩ := pool U u_t
    obtain_dep ⟨G,δ,q,h⟩ := rq_ordinal_quotient_l Z hw (ZFC.dc_l I CM hw) oθ ne u cc
    obtain_dep ⟨c,code⟩ := rd_quad_exists_l kp X G δ q
    exact ⟨c,(sat U c).mpr ⟨n,nw,X,G,δ,q,code,xx,u,(rq_ordinal_spec_l Z).mpr h⟩⟩)
  refine ⟨C,J,fn0_of_function_l kp fn,fun U c uc => ?_⟩
  obtain_dep ⟨n,nw,X,G,δ,q,code,xx,u,h⟩ := (sat U c).mp (graph U c uc)
  exact_pack ⟨n,X,G,δ,q,nw,code,xx,u,(rq_ordinal_spec_l Z).mp h⟩

/-- 候选的集中截面有实际成员，故商表的原支撑维数就是候选指定的维数。 -/
theorem Rq_pool_quotients_d.at_section_l {ω P θ U_t C J Q T x t n U : M.Domain}
    (charts : Rq_pool_quotients_d Z ω P θ U_t C J) (u_t : M.mem U U_t)
    (sec : ∃ E, Td_section_test_d ω P Q T x t n E) (nU : Rd_entry_d n U t)
    (fn : ∀ i a b, Rd_entry_d i a t → Rd_entry_d i b t → a = b) :
    ∃ c X G δ q, Rd_entry_d U c J ∧ Rd_quad_d c X G δ q ∧ Rq_words_d n P X ∧
      FilterZF.Maximal_d (ℳ := M) X U ∧ Rq_ordinal_quotient_d Z X θ U G δ q := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨c,_,uc⟩ := charts.function.2.1 U u_t
  obtain_dep ⟨i,X,G,δ,q,_,code,xx,u,h⟩ := charts.row U c uc
  obtain_dep ⟨E,V,Y,a,nV,ev,yy,fa,ax,read⟩ := sec
  have e := fn n V U nV nU
  subst V
  obtain_dep ⟨v,ve⟩ := u.2.1 E ev
  have e := (fn0_function_l kp ((xx v).mp (u.1.1 E ev v ve))).2.1.eq Z.1
    (fn0_function_l kp ((yy v).mp ((read v).mp ve).1)).2.1
  subst i
  exact_pack ⟨c,X,G,δ,q,uc,code,xx,u,h⟩

theorem Rq_pool_quotients_d.at_l {ω P θ U_t C J Q T x t n U : M.Domain}
    (charts : Rq_pool_quotients_d Z ω P θ U_t C J) (u_t : M.mem U U_t)
    (cand : Rq_candidate_d ω P Q T x t) (nU : Rd_entry_d n U t)
    (fn : ∀ i a b, Rd_entry_d i a t → Rd_entry_d i b t → a = b) :
    ∃ c X G δ q, Rd_entry_d U c J ∧ Rd_quad_d c X G δ q ∧ Rq_words_d n P X ∧
      FilterZF.Maximal_d (ℳ := M) X U ∧ Rq_ordinal_quotient_d Z X θ U G δ q :=
  charts.at_section_l Z u_t (cand.1 n U nU) nU fn

private set_predicate Rq_common_label_row_d / rq_common_label_row_m (U_t J A t a) in M :=
  ⟪∃ n m U f, Fn0_d(m,U_t,t) ∧ KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(n,U,t) ∧
    rd_entry0_sat_l(t,f,A) ∧ Rq_label_value_d(J,U,f,a)⟫

structure Rq_common_labels_d (U_t θ K₀ J C A : M.Domain) : Prop where
  function : Fn0_d K₀ C A
  labels : ∀ t a n l U, Rd_entry_d t a A → Fn0_d l U_t t → M.SuccessorOf l n → Rd_entry_d n U t →
    ∃ c X G δ q, Rd_entry_d U c J ∧ Rd_quad_d c X G δ q ∧ M.mem a δ
  step : ∀ t t' a b n m l k U V, Rd_entry_d t a A → Rd_entry_d t' b A →
    Fn0_d l U_t t → Fn0_d k U_t t' → M.SuccessorOf l n → M.SuccessorOf k m →
    Rd_entry_d n U t → Rd_entry_d m V t' → M.MemberSubset t t' → M.mem n m →
    Rq_label_step_d θ J U V a b

/-- 同一张实际标签图涵盖所有候选前缀，严格扩展对应规范商中的下降。 -/
theorem rq_common_labels_l (CM : M.Models ZFC)
    {ω P θ Q T x U_t L K K₀ C J V A : M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L)
    (nodes : ∀ t, M.mem t K ↔ M.mem t L ∧ Rq_candidate_d ω P Q T x t)
    (dom : ∀ t, M.mem t K₀ ↔ M.mem t K ∧ ∃ v, M.mem v t)
    (charts : Rq_pool_quotients_d Z ω P θ U_t C J) (reps : Rq_common_reps_d P U_t θ K₀ V A) :
    ∃ S B, Rq_common_labels_d U_t θ K₀ J S B := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [A,J,U_t].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ rq_common_label_row_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat t a : φ.denote ρ t a ↔ Rq_common_label_row_d U_t J A t a := readₛ rq_common_label_row_sat_l Z.1 ..
  obtain_dep ⟨S,B,fn,law⟩ := ZFC.collect_choice_l I CM φ ρ K₀ (fun t ht => by
    obtain_dep ⟨tk,p,pt⟩ := (dom t).mp ht
    obtain_dep ⟨tl,cand⟩ := (nodes t).mp tk
    obtain_dep ⟨l,lw,tf⟩ := (words t).mp tl
    obtain_dep ⟨i,u,pr⟩ := tf.1.1 p pt
    have il := tf.input_mem_of_pairMember ⟨p,pr,pt⟩
    obtain_dep ⟨n,_,s⟩ := hw.exists_predecessor_of_mem_of_nonempty Z lw ⟨i,il⟩
    obtain_dep ⟨U,u_t,nU⟩ := tf.2.2 n s.predecessor_mem
    obtain_dep ⟨f,_,af⟩ := reps.function.2.1 t ht
    have ft := fn0_of_function_l kp tf
    obtain_dep ⟨Y,yy,ff⟩ := reps.words t f n l af ft s
    obtain_dep ⟨c,X,G,δ,q,uc,code,xx,_,h⟩ := charts.at_l Z u_t cand nU tf.1.2
    have eq := Z.1.eq_of_same_members Y X fun v => (yy v).trans (xx v).symm
    have fG := (h.space f).mpr (fn0_function_l kp (eq ▸ ff))
    obtain_dep ⟨a,_,fa⟩ := h.function.2.2 f fG
    exact ⟨a,(sat t a).mpr ⟨n,l,U,f,ft,s,nU,af,(rq_label_value_l Z charts.function uc code).mpr fa⟩⟩)
  have read {t a n l U} (ta : Rd_entry_d t a B) (ft : Fn0_d l U_t t)
      (s : M.SuccessorOf l n) (nU : Rd_entry_d n U t) :
      ∃ c X G δ q f, Rd_entry_d U c J ∧ Rd_quad_d c X G δ q ∧ Rq_words_d n P X ∧
        FilterZF.Maximal_d (ℳ := M) X U ∧ Rq_ordinal_quotient_d Z X θ U G δ q ∧
        Rd_entry_d t f A ∧ Rd_entry_d f a q := by
    obtain_dep ⟨i,j,W,f,ft',s',iw,tf,fa⟩ := (sat t a).mp (law t a ta)
    let g := fn0_function_l kp ft
    have e := (fn0_function_l kp ft').2.1.eq Z.1 g.2.1
    subst j
    obtain_dep ⟨tl,cand⟩ := (nodes t).mp ((dom t).mp (fn.input_mem_of_pairMember ta)).1
    obtain_dep ⟨l',lw,h⟩ := (words t).mp tl
    have e := h.2.1.eq Z.1 g.2.1
    subst l'
    have nw := hw.transitive kp l lw n s.predecessor_mem
    have e := s.predecessor_eq Z.1 ((hw.isOrdinal kp).mem nw) s'
    subst i
    have e := g.1.2 n W U iw nU
    subst W
    obtain_dep ⟨c,X,G,δ,q,uc,code,xx,u,h⟩ := charts.at_l Z (g.output_mem_of_pairMember nU) cand nU g.1.2
    exact_pack ⟨c,X,G,δ,q,f,uc,code,xx,u,h,tf,(rq_label_value_l Z charts.function uc code).mp fa⟩
  refine ⟨S,B,fn0_of_function_l kp fn,fun t a n l U ta ft s nU => ?_,?_⟩
  · obtain_dep ⟨c,X,G,δ,q,_,uc,code,_,_,h,_,fa⟩ := read ta ft s nU
    exact_pack ⟨c,X,G,δ,q,uc,code,h.function.output_mem_of_pairMember fa⟩
  · intro t t' a b n m l k U W ta tb ft ft' s s' nU mW tt nm
    obtain_dep ⟨c,X,G,δ,q,f,uc,code,xx,u,h,tf,fa⟩ := read ta ft s nU
    obtain_dep ⟨d,Y,H,γ,r,g,wd,code',yy,v,h',tg,gb⟩ := read tb ft' s' mW
    obtain_dep ⟨tl,cand⟩ := (nodes t').mp ((dom t').mp (fn.input_mem_of_pairMember tb)).1
    obtain_dep ⟨k',kw,kf⟩ := (words t').mp tl
    have e := kf.2.1.eq Z.1 (fn0_function_l kp ft').2.1
    subst k'
    have mw := hw.transitive kp k kw m s'.predecessor_mem
    have sub := ((hw.isOrdinal kp).mem mw).transitive.memberSubset nm
    have nU' : Rd_entry_d n U t' := nU.elim fun p h => ⟨p,h.1,tt p h.2⟩
    exact (rq_chart_step_l Z cand.2 charts.function uc wd code code' nU' mW xx yy u.1 v.1 h h' fa gb sub).mpr
      (reps.drop t t' f g n m l k W tf tg ft ft' s s' mW tt nm)

/-- 原测度投影失败时，用固定的测度商表生成所有实际候选的下降标签。
    词域与序数预算均可在选取实数以前固定。 -/
theorem rq_bad_candidate_labels_l (CM : M.Models ZFC)
    {ω P Q T x U_t W τ κ Y H θ C J : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ) (pool : Rq_complete_pool_d ω P κ U_t)
    (pair : M.IsCartesianProduct I Y U_t P) (space : Fseq_space_d I ω Y H)
    (oθ : M.IsOrdinal θ) (bound : ¬ M.CardinalLessOrEqual I θ H)
    (charts : Rq_pool_quotients_d Z ω P θ U_t C J)
    (no : ¬ Td_measured_projection_d ω P Q T U_t x) :
    ∃ K₀ S A,
      (∀ t, M.mem t K₀ ↔ (∃ m, M.mem m ω ∧ Fn0_d m U_t t) ∧
        Rq_candidate_d ω P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨L,K,B,E,G,K₀,F,D,words,tree,nodes,_,_,bad,common⟩ :=
    rq_bad_candidate_data_l Z CM hw small power size oκ τκ pool no
  have filter U (u_t : M.mem U U_t) : ∃ n X, Rq_words_d n P X ∧
      FilterZF.IsFilter_d (ℳ := M) X U ∧ FilterZF.Proper_d (ℳ := M) U := by
    obtain_dep ⟨n,X,_,xx,u,_⟩ := pool U u_t
    exact ⟨n,X,xx,u.1,u.2.1⟩
  obtain_dep ⟨V,A,reps⟩ := rq_common_reps_l Z CM hw words tree nodes common bad filter pair space oθ bound
  obtain_dep ⟨S,B,labels⟩ := rq_common_labels_l Z CM hw words nodes common.domain charts reps
  have len t : M.mem t L ↔ ∃ m, M.mem m ω ∧ Fn0_d m U_t t := by
    refine (words t).trans (exists_congr fun m => and_congr_right fun _ => ?_)
    exact ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  refine ⟨K₀,S,B,fun t => ?_,labels⟩
  rw [common.domain,nodes,len,and_assoc]

end YesMetaZFC.SetTheory.LargeCardinal
