import YesMetaZFC.SetTheory.Pmax.Closure.CommonTasks
import YesMetaZFC.SetTheory.Pmax.Closure.WeakClub

/-! # 指定种子出发的实际决定性下降列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel FilterZF
universe u
variable {M : Structure.{u}}

private set_predicate Cl_run_pick_d / cl_run_pick_m (ω X Q κ e s n) in M using (Extensional M) :=
  ⟪∃ i ∈ ω, ∃ p ∈ Q, ∃ a ∈ X, ∃ q ∈ Q,
    kpair0_sat_l(s,i,p) ∧ rd_entry0_sat_l(i,a,e) ∧ rd_entry0_sat_l(n,q,e) ∧ q ⊆ p ∧ Cl_task_d(X,κ,a,q)⟫

private theorem cl_run_pick_delta_l {r} (ω X Q κ e s n : Term r) :
    (cl_run_pick_m ω X Q κ e s n).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (.atom ..) (cl_task_delta_l ..))))

variable (K : M.Models KP) in
private set_predicate Cl_run_next_d / cl_run_next_m (ω Q e G s t) in M using K, K.1 :=
  ⟪∃ i ∈ ω, ∃ j ∈ ω, ∃ n ∈ ω, ∃ p ∈ Q, ∃ q ∈ Q,
    kpair0_sat_l(s,i,p) ∧ kpair0_sat_l(t,j,q) ∧ KP.succ0_sat_l(j,i) ∧
    rd_entry0_sat_l(s,n,G) ∧ rd_entry0_sat_l(n,q,e)⟫

private theorem cl_run_next_delta_l {r} (ω Q e G s t : Term r) :
    (cl_run_next_m ω Q e G s t).IsDelta0 := by
  iterate 5 apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (KP.succ0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

/-- 每轮取枚举中首个满足任务的加强。自然数时钟和条件图都由原集合迭代给出，
    内部归纳验证时钟与索引一致。 -/
theorem cl_common_run_l (K : M.Models KP) (sep : Sep_schema_d M) {ω X κ J P Q e p₀ : M.Domain}
    (hw : M.IsOmega ω) (id : Cl_union_ideal_d X κ J) (power : Source_d X κ P)
    (field : Field_d κ P) (pos : ∀ p, M.mem p Q ↔ M.mem p P ∧ ¬ M.mem p J)
    (ef : Fn0_d ω X e) (onto : ∀ a, M.mem a X → ∃ n, Rd_entry_d n a e) (pQ : M.mem p₀ Q) :
    ∃ f, Fn0_d ω Q f ∧ (∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z p₀ f) ∧
      ∀ i j p q, M.SuccessorOf j i → Rd_entry_d i p f → Rd_entry_d j q f →
        M.MemberSubset q p ∧ ∀ a, Rd_entry_d i a e → Cl_task_d X κ a q := by
  let I := kp_pair_l K
  obtain ⟨S,prod⟩ := KP.kprod_exists_l K ω Q
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ cl_run_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ cl_run_pick_delta_l .. }
  let ρ : Env M 5 := ⟨fun i => [ω,X,Q,κ,e].get i,fun _ => ω⟩
  have sat s n : φ.toBinarySchema.denote ρ s n ↔ Cl_run_pick_d ω X Q κ e s n := readₛ cl_run_pick_sat_l K.1 ..
  obtain ⟨G,gf,choose⟩ := cl_least_ordinal_l K φ ρ (X := S) (hw.isOrdinal K) (fun s hs => by
    obtain ⟨i,iw,p,pQ,tag⟩ := (prod s).mp hs
    obtain ⟨a,aX,ia⟩ := ef.2.1 i iw
    obtain ⟨pP,nj⟩ := (pos p).mp pQ
    obtain ⟨q,qP,qj,sub,task⟩ := cl_common_task_refine_l K id power field pP nj aX
    obtain ⟨n,nq⟩ := onto q ((power q).mp qP).1
    exact ⟨n,(ef.bound_l nq).1,(sat s n).mpr
      ⟨i,iw,p,pQ,a,aX,q,(pos q).mpr ⟨qP,qj⟩,tag,ia,nq,sub,task⟩⟩)
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ cl_run_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ cl_run_next_delta_l .. }
  let η : Env M 4 := ⟨fun i => [ω,Q,e,G].get i,fun _ => ω⟩
  have step s t : ψ.toBinarySchema.denote η s t ↔ Cl_run_next_d ω Q e G s t := readₛ cl_run_next_sat_l K ..
  obtain ⟨T,tf,values⟩ := co_bounded_graph_l K ψ η (A := S) (B := S) (fun s hs => by
    obtain ⟨n,nw,sn⟩ := gf.2.1 s hs
    obtain ⟨i,iw,p,pQ,a,aX,q,qQ,sp,ia,nq,sub,task⟩ := (sat s n).mp (choose s n sn)
    obtain ⟨j,succ,jw⟩ := hw.1.2 i iw
    obtain ⟨t,tq⟩ := I.total j q
    exact ⟨t,(prod t).mpr ⟨j,jw,q,qQ,tq⟩,(step s t).mpr ⟨i,iw,j,jw,n,nw,p,pQ,q,qQ,sp,tq,succ,sn,nq⟩⟩) (by
      intro s _ t u ht hu
      obtain ⟨i,iw,j,_,n,_,p,_,q,_,sp,tq,succ,sn,nq⟩ := (step s t).mp ht
      obtain ⟨i',_,j',_,n',_,p',_,q',_,sp',uq',succ',sn',n'q'⟩ := (step s u).mp hu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sp'
      have en := (fn0_function_l K gf).1.2 s n n' sn sn'
      subst n'
      have eq := (fn0_function_l K ef).1.2 n q q' nq n'q'
      subst q'
      exact kpair_unique_l M K.1 tq (succ'.eq K.1 succ ▸ uq'))
  have advance {s t} (st : Rd_entry_d s t T) :
      ∃ i j p q, KPair_d M s i p ∧ KPair_d M t j q ∧ M.SuccessorOf j i ∧
        M.MemberSubset q p ∧ ∀ a, Rd_entry_d i a e → Cl_task_d X κ a q := by
    obtain ⟨i,iw,j,_,n,_,p,_,q,_,sp,tq,succ,sn,nq⟩ := (step s t).mp ((values s t).mp st).2
    obtain ⟨i',_,p',_,a,_,q',_,sp',ia,nq',sub,task⟩ := (sat s n).mp (choose s n sn)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sp'
    have eq := (fn0_function_l K ef).1.2 n q q' nq nq'
    subst q'
    exact ⟨i,j,p,q,sp,tq,succ,sub,fun b ib => (fn0_function_l K ef).1.2 i a b ia ib ▸ task⟩
  obtain ⟨z,empty,zw⟩ := hw.1.1
  obtain ⟨s₀,tag₀⟩ := I.total z p₀
  obtain ⟨h,hf,zero,iterate⟩ := kp_iterate_l K sep hw empty ((prod s₀).mpr ⟨z,zw,p₀,pQ,tag₀⟩) tf
  let χ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (kpair0_m .newest (.bound 2) (.bound 1)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)) }
  let ξ : Env M 2 := ⟨Fin.cases S (fun _ => h),fun _ => h⟩
  have atStage i p : χ.toBinarySchema.denote ξ i p ↔
      ∃ s, M.mem s S ∧ Rd_entry_d i s h ∧ KPair_d M s i p := by
    simp only [χ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l K.1,kpair0_sat_l K.1]
    rfl
  have point i p (ip : χ.toBinarySchema.denote ξ i p) : M.mem p Q := by
    obtain ⟨s,sS,_,tag⟩ := (atStage i p).mp ip
    obtain ⟨t,_,q,qQ,other⟩ := (prod s).mp sS
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag other
    exact qQ
  have clock i (iw : M.mem i ω) : ∃ p, M.mem p Q ∧ χ.toBinarySchema.denote ξ i p := by
    refine hw.induction (fun i => ∃ p, M.mem p Q ∧ χ.toBinarySchema.denote ξ i p) ?_ ?_ ?_ i iw
    · let φ : Delta0UnarySchema 3 := {
        code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
          (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (kpair0_m .newest (.bound 2) (.bound 1))))
        delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))) }
      let ρ : Env M 3 := ξ.push Q
      have sat j : φ.toUnarySchema.denote ρ j ↔ ∃ p, M.mem p Q ∧ χ.toBinarySchema.denote ξ j p := by
        simp only [φ,χ,schema_eval,schema_eval,Formula.satisfies_existsMem_iff,
          Formula.satisfies_conj_iff,rd_entry0_sat_l K.1,kpair0_sat_l K.1]
        rfl
      obtain ⟨A,cut⟩ := KP.separation_exists_d K φ ρ ω
      exact ⟨A,fun j => (cut j).trans (and_congr_right fun _ => sat j)⟩
    · intro w ew
      have eq := K.1.eq_of_same_members w z (fun x => iff_of_false (ew x) (empty x))
      exact ⟨p₀,pQ,eq.symm ▸ (atStage z p₀).mpr ⟨s₀,(hf.bound_l zero).2,zero,tag₀⟩⟩
    · intro i iw ih j succ
      obtain ⟨p,_,ip⟩ := ih
      obtain ⟨s,_,is,sp⟩ := (atStage i p).mp ip
      obtain ⟨k,ks,kw⟩ := hw.1.2 i iw
      obtain ⟨t,tS,jt⟩ := hf.2.1 j (ks.eq K.1 succ ▸ kw)
      obtain ⟨i',j',p',q,sp',tq,ss,_,_⟩ := advance (iterate i j s t succ is jt)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp' sp
      have jq := (atStage j q).mpr ⟨t,tS,jt,ss.eq K.1 succ ▸ tq⟩
      exact ⟨q,point j q jq,jq⟩
  obtain ⟨f,ff,read⟩ := co_bounded_graph_l K χ ξ (A := ω) (B := Q) clock (by
    intro i _ p q ip iq
    obtain ⟨s,_,is,sp⟩ := (atStage i p).mp ip
    obtain ⟨t,_,it,tq⟩ := (atStage i q).mp iq
    have eq := (fn0_function_l K hf).1.2 i t s it is
    exact (kpair_injective_l M sp (eq ▸ tq)).2)
  have state {i p} (ip : Rd_entry_d i p f) : ∃ s, Rd_entry_d i s h ∧ KPair_d M s i p := by
    obtain ⟨s,_,is,sp⟩ := (atStage i p).mp ((read i p).mp ip).2
    exact ⟨s,is,sp⟩
  refine ⟨f,ff,fun w ew => ?_,fun i j p q succ ip jq => ?_⟩
  · have eq := K.1.eq_of_same_members w z (fun x => iff_of_false (ew x) (empty x))
    exact eq.symm ▸ (read z p₀).mpr ⟨zw,(atStage z p₀).mpr ⟨s₀,(hf.bound_l zero).2,zero,tag₀⟩⟩
  obtain ⟨s,is,sp⟩ := state ip
  obtain ⟨t,jt,tq⟩ := state jq
  obtain ⟨i',j',p',q',sp',tq',_,sub,hit⟩ := advance (iterate i j s t succ is jt)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp' sp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tq' tq
  exact ⟨sub,hit⟩

end YesMetaZFC.SetTheory.Pmax
