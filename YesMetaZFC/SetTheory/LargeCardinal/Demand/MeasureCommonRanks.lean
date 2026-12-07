import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePairTree

/-! # 从同一配对树读取全部候选的下降代表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Rq_pair_val_d / rq_pair_val_m (s R J α v a) in M using Z.1 :=
  ⟪(∃ b ∈ R, Td_zip_d(s,v,b) ∧ rd_entry0_sat_l(b,a,J)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,α) ∧ ¬ ∃ b ∈ R, Td_zip_d(s,v,b))⟫

private set_predicate Rq_pair_rep_d / rq_pair_rep_m (P U_t θ R J α t f) in M :=
  ⟪∃ n m s X, KP.succ0_sat_l(m,n) ∧ Fn0_d(m,U_t,t) ∧ Fn0_d(n,U_t,s) ∧ s ⊆ t ∧
    Rq_words_d(n,P,X) ∧ Fn0_d(X,θ,f) ∧
    ∀ v ∈ X, ∀ a, rd_entry0_sat_l(v,a,f) ↔ Rq_pair_val_d(s,R,J,α,v,a)⟫

/-- 一张实际函数图给每个非空候选选取代表。沿严格扩展的比较在后继测度上成立。 -/
structure Rq_common_reps_d (P U_t θ K₀ V A : M.Domain) : Prop where
  function : Fn0_d K₀ V A
  words : ∀ t f n m, Rd_entry_d t f A → Fn0_d m U_t t → M.SuccessorOf m n → ∃ X, Rq_words_d n P X ∧ Fn0_d X θ f
  drop : ∀ t t' f g n m l k V, Rd_entry_d t f A → Rd_entry_d t' g A →
    Fn0_d l U_t t → Fn0_d k U_t t' → M.SuccessorOf l n → M.SuccessorOf k m →
    Rd_entry_d m V t' → M.MemberSubset t t' → M.mem n m →
    ∃ D, M.mem D V ∧ ∀ v, M.mem v D → Rq_drop_at_d n P θ f g v

/-- 在全部候选共用的秩下，同时生成每个有限候选的实际序数值代表。
    候选 t 的最后一个测度位于 n，因此取 t 的长度 n 的前缀，与长度 n 的支撑词配对。 -/
theorem rq_common_reps_l (CM : M.Models ZFC) {ω P Q T x U_t L K K₀ C F B C' G Y H θ : M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L) (tree : Tree_d L K)
    (nodes : ∀ t, M.mem t K ↔ M.mem t L ∧ Rq_candidate_d ω P Q T x t)
    (c : Rq_common_table_d Z ω P Q T x B G U_t K K₀ C F)
    (bad : Rq_bad_tests_d Z ω P U_t L K B C' G)
    (pool : ∀ U, M.mem U U_t → ∃ n X, Rq_words_d n P X ∧
      FilterZF.IsFilter_d (ℳ := M) X U ∧ FilterZF.Proper_d (ℳ := M) U)
    (pair : M.IsCartesianProduct I Y U_t P) (space : Fseq_space_d I ω Y H)
    (oθ : M.IsOrdinal θ) (size : ¬ M.CardinalLessOrEqual I θ H) :
    ∃ V A, Rq_common_reps_d P U_t θ K₀ V A := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨R,rt,val,no⟩ := rq_pair_tree_l Z hw words tree c bad pair space
  obtain_dep ⟨α,J,aθ,rank⟩ := rq_tree_rank_bounded_l Z CM hw space rt oθ size no
  have a_sub := oθ.transitive.memberSubset aθ
  let ρ : Env M 6 := ⟨fun i => [α,J,R,θ,U_t,P].get i,fun _ => θ⟩
  let φ : BinarySchema 6 := {code := closedₛ (rq_pair_rep_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat t f : φ.denote ρ t f ↔ Rq_pair_rep_d P U_t θ R J α t f := readₛ rq_pair_rep_sat_l (Z := Z) Z.1 ..
  obtain_dep ⟨V,A,fn,rf⟩ := ZFC.collect_choice_l I CM φ ρ K₀ (fun t ht => by
    obtain_dep ⟨tk,ne⟩ := (c.domain t).mp ht
    obtain_dep ⟨m,mw,tf⟩ := (words t).mp (tree.1 t tk)
    obtain_dep ⟨p,pt⟩ := ne
    obtain_dep ⟨j,a,pr⟩ := tf.1.1 p pt
    have jm := tf.input_mem_of_pairMember ⟨p,pr,pt⟩
    obtain_dep ⟨n,nw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ⟨j,jm⟩
    obtain_dep ⟨s,cut⟩ := ZF.exists_restriction Z I t n
    have sf := cut.isSetFunctionFromTo tf (fun i hi => (suc i).mpr (.inl hi))
    obtain_dep ⟨X,xx⟩ := ZF.exists_functionSpace Z I n P
    let ξ : Env M 4 := ⟨fun i => [α,J,R,s].get i,fun _ => θ⟩
    let ψ : BinarySchema 4 := {code := closedₛ (rq_pair_val_m (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
    have read v a : ψ.denote ξ v a ↔ Rq_pair_val_d s R J α v a := readₛ rq_pair_val_sat_l Z ..
    have total v : ∃ a, Rq_pair_val_d s R J α v a := by
      classical
      by_cases h : ∃ b, M.mem b R ∧ Td_zip_d s v b
      · obtain_dep ⟨b,br,zip⟩ := h
        obtain_dep ⟨a,_,ba⟩ := rank.function.2.1 b br
        exact ⟨a,.inl ⟨b,br,zip,ba⟩⟩
      · exact ⟨α,.inr ⟨rfl,h⟩⟩
    have uniq v a b (va : Rq_pair_val_d s R J α v a) (vb : Rq_pair_val_d s R J α v b) : a = b := by
      rcases va with ⟨c,cr,zc,ca⟩ | ⟨ea,na⟩
      · rcases vb with ⟨d,dr,zd,db⟩ | ⟨_,nb⟩
        · obtain_dep ⟨_,_,cf⟩ := (space c).mp (rt.1 c cr)
          obtain_dep ⟨_,_,df⟩ := (space d).mp (rt.1 d dr)
          have eq := cf.1.1.eq_of_pairMember_iff Z.1 df.1.1 (fun i p => (zc i p).trans (zd i p).symm)
          exact (fn0_function_l kp rank.function).1.2 c a b ca (eq.symm ▸ db)
        · exact (nb ⟨c,cr,zc⟩).elim
      · exact vb.elim (fun ⟨d,dr,zd,_⟩ => (na ⟨d,dr,zd⟩).elim) (fun h => ea.trans h.1.symm)
    obtain_dep ⟨f,ff,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := X) (target := θ)
      (fun v _ => (total v).imp fun a h => (read v a).mpr h)
      (fun v _ a b ha hb => uniq v a b ((read v a).mp ha) ((read v b).mp hb))
      (fun v a _ ha => ((read v a).mp ha).elim
        (fun ⟨b,_,_,ba⟩ => a_sub _ (rank.function.bound_l ba).2) (fun h => h.1.symm ▸ aθ))
    exact ⟨f,(sat t f).mpr ⟨n,m,s,X,suc,fn0_of_function_l kp tf,fn0_of_function_l kp sf,
      (ds_restrict_iff_l I sf tf.1).mp cut,(rq_words_l Z).mpr xx,fn0_of_function_l kp ff,
      fun v hv a => (law v a).trans ((and_iff_right hv).trans (read v a))⟩⟩)
  have row {t f} (tf : Rd_entry_d t f A) := (sat t f).mp (rf t f tf)
  have read {t f n m U' : M.Domain} (tf : Rd_entry_d t f A) (ft : Fn0_d m U' t)
      (suc : M.SuccessorOf m n) : ∃ s X, Fn0_d n U_t s ∧ M.MemberSubset s t ∧
      Rq_words_d n P X ∧ Fn0_d X θ f ∧
      ∀ v, M.mem v X → ∀ a, Rd_entry_d v a f ↔ Rq_pair_val_d s R J α v a := by
    obtain_dep ⟨i,j,s,X,step,g,h,st,xx,ff,law⟩ := row tf
    have e := (fn0_function_l kp g).2.1.eq Z.1 (fn0_function_l kp ft).2.1
    subst j
    have tk := ((c.domain t).mp (fn.input_mem_of_pairMember tf)).1
    obtain_dep ⟨l,lw,lf⟩ := (words t).mp (tree.1 t tk)
    have e := lf.2.1.eq Z.1 (fn0_function_l kp ft).2.1
    subst l
    have nw := hw.transitive kp m lw n suc.predecessor_mem
    have e := suc.predecessor_eq Z.1 ((hw.isOrdinal kp).mem nw) step
    subst i
    exact_pack ⟨s,X,h,st,xx,ff,law⟩
  refine ⟨V,A,fn0_of_function_l kp fn,fun t f n m tf ft suc => ?_,?_⟩
  · obtain_dep ⟨s,X,_,_,xx,ff,_⟩ := read tf ft suc
    exact ⟨X,xx,ff⟩
  · intro t t' f g n m l k V' tf tg ft ft' s s' mV tt nm
    obtain_dep ⟨p,X,fp,pt,xx,ff,fl⟩ := read tf ft s
    obtain_dep ⟨q,W,fq,qt,ww,fg,gl⟩ := read tg ft' s'
    have tk := ((c.domain t).mp (fn.input_mem_of_pairMember tf)).1
    have tk' := ((c.domain t').mp (fn.input_mem_of_pairMember tg)).1
    obtain_dep ⟨i,iw,ti⟩ := (words t).mp (tree.1 t tk)
    obtain_dep ⟨j,jw,tj⟩ := (words t').mp (tree.1 t' tk')
    have e := ti.2.1.eq Z.1 (fn0_function_l kp ft).2.1
    have e' := tj.2.1.eq Z.1 (fn0_function_l kp ft').2.1
    subst i j
    have nw := hw.transitive kp l iw n s.predecessor_mem
    have mw := hw.transitive kp k jw m s'.predecessor_mem
    have sub := ((hw.isOrdinal kp).mem mw).transitive.memberSubset nm
    have pf := fn0_function_l kp fp
    have qf := fn0_function_l kp fq
    have pq := ds_prefix_mono_l I pf qf.1
      ((ds_restrict_iff_l I pf tj.1).mpr (fun a ha => tt a (pt a ha)))
      ((ds_restrict_iff_l I qf tj.1).mpr qt) sub
    have pk := tree.2 t tk p ((words p).mpr ⟨n,nw,pf⟩) pt
    have qk := tree.2 t' tk' q ((words q).mpr ⟨m,mw,qf⟩) qt
    obtain_dep ⟨d,Y',yy,filter,proper⟩ := pool V' (tj.output_mem_of_pairMember mV)
    have cand := ((nodes t').mp tk').2
    obtain_dep ⟨E,sec⟩ := cand.1 m V' mV
    obtain_dep ⟨U₀,Y₀,a,mu,eu,yy₀,fa,ax,law⟩ := sec
    have e := tj.1.2 m U₀ V' mu mV
    subst U₀
    obtain_dep ⟨v,ve⟩ := proper E eu
    have e := (fn0_function_l kp ((yy v).mp (filter.1 E eu v ve))).2.1.eq Z.1
      (fn0_function_l kp ((yy₀ v).mp ((law v).mp ve).1)).2.1
    subst d
    have e := Z.1.eq_of_same_members Y' W fun v => (yy v).trans (ww v).symm
    subst Y'
    obtain_dep ⟨D,dV,dom⟩ := c.prefix_large_l Z CM hw words tree cand tk' jw
      (fn0_of_function_l kp tj) s' mV ww filter
    refine ⟨D,dV,fun v vd => ?_⟩
    obtain_dep ⟨vw,hit⟩ := (dom v).mp vd
    have fv := (ww v).mp vw
    have vf := fn0_function_l kp fv
    obtain_dep ⟨u,cut⟩ := ZF.exists_restriction Z I v n
    have uf := cut.isSetFunctionFromTo vf sub
    have fu := fn0_of_function_l kp uf
    have uv := (ds_restrict_iff_l I uf vf.1).mp cut
    have uq : Rq_prefix_hit_d P U_t K₀ F q v := fun r hr rq => hit r hr (fun w h => qt w (rq w h))
    have up := uq.restrict_l Z hw nw fp uf vf.1 pq cut
    obtain_dep ⟨b,fb,zip⟩ := td_zip_exists_l Z pair fp fu
    obtain_dep ⟨d,fd,zip'⟩ := td_zip_exists_l Z pair fq fv
    have br := (val b).mpr ⟨(space b).mpr ⟨n,nw,fn0_function_l kp fb⟩,n,nw,p,pk,u,fp,fu,zip,up⟩
    have dr := (val d).mpr ⟨(space d).mpr ⟨m,mw,fn0_function_l kp fd⟩,m,mw,q,qk,v,fq,fv,zip',uq⟩
    obtain_dep ⟨a,aa,ba⟩ := rank.function.2.1 b br
    obtain_dep ⟨a',a'a,da⟩ := rank.function.2.1 d dr
    have bd := (zip.subset_l Z fp fu fb zip').mpr ⟨pq,uv⟩
    have ne : b ≠ d := fun e => KP.mem_irrefl_d kp n
      ((fn0_function_l kp fb).2.1.eq Z.1 (e.symm ▸ (fn0_function_l kp fd).2.1) ▸ nm)
    exact_pack ⟨u,fu,uv,a,a_sub _ aa,a',a_sub _ a'a,
      (fl u ((xx u).mpr fu) a).mpr (.inl ⟨b,br,zip,ba⟩),
      (gl v vw a').mpr (.inl ⟨d,dr,zip',da⟩),rank.proper b d a a' ba da bd ne⟩

end YesMetaZFC.SetTheory.LargeCardinal
