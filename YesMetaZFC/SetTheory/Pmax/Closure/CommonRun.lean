import YesMetaZFC.SetTheory.Pmax.Closure.UnionIdeal
import YesMetaZFC.SetTheory.Pmax.Closure.WeakClub

section _merged_0_CommonTasks
/-! # 共同正集下降列的布尔决定与回归任务 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal FilterZF
universe u
variable {M : Structure.{u}}

set_predicate Cl_task_d / cl_task_m (X κ a p) in M using (Extensional M) :=
  ⟪(a ⊆ κ → p ⊆ a ∨ ∀ x ∈ p, x ∉ a) ∧
    ∀ A ∈ X, A ⊆ κ → fn0_sat_l(A,κ,a) →
      (∀ x ∈ A, ∀ y ∈ κ, rd_entry0_sat_l(x,y,a) → y ∈ x) →
      ((∀ x ∈ p, x ∉ A) ∨ ∃ y ∈ κ, ∀ x ∈ p, x ∈ A ∧ rd_entry0_sat_l(x,y,a))⟫

theorem cl_task_delta_l {n} (X κ a p : Term n) : (cl_task_m X κ a p).IsDelta0 :=
  .conj (.imp (.atom ..) (.disj (.atom ..) (.forallMem _ (.neg (.mem ..))))) <|
    .forallMem _ <| .imp (.atom ..) <| .imp (fn0_delta_l ..) <|
    .imp (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))) <|
      .disj (.forallMem _ (.neg (.mem ..))) (.existsMem _ (.forallMem _ (.conj (.mem ..) (rd_entry0_delta_l ..))))

private theorem cl_source_restrict_l (K : M.Models KP) {X A B κ f : M.Domain}
    (closed : Rd_closed_d X) (aX : M.mem A X) (kX : M.mem κ X) (fX : M.mem f X)
    (sub : M.MemberSubset A B) (fn : Fn0_d B κ f) :
    ∃ r, M.mem r X ∧ Fn0_d A κ r ∧
      ∀ x y, Rd_entry_d x y r ↔ M.mem x A ∧ Rd_entry_d x y f := by
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l K .prod A κ κ
  have pX := closed .prod A κ κ aX kX kX P prod
  obtain_dep ⟨D,cut⟩ := rd_fun_exists_l K .diff f P P
  have dX := closed .diff f P P fX pX pX D cut
  obtain_dep ⟨r,slice⟩ := rd_fun_exists_l K .diff f D D
  have h t : M.mem t r ↔ M.mem t f ∧ M.mem t P := by
    constructor
    · intro ht
      obtain_dep ⟨tf,nd⟩ := (slice t).mp ht
      exact ⟨tf,Classical.byContradiction fun np => nd ((cut t).mpr ⟨tf,np⟩)⟩
    · rintro ⟨tf,tp⟩
      exact (slice t).mpr ⟨tf,fun td => ((cut t).mp td).2 tp⟩
  have exactRead x y : Rd_entry_d x y r ↔ M.mem x A ∧ Rd_entry_d x y f := by
    constructor
    · rintro ⟨t,xy,tr⟩
      obtain_dep ⟨tf,tp⟩ := (h t).mp tr
      obtain_dep ⟨a,b,ha,_,ab⟩ := (prod t).mp tp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ab
      exact ⟨ha,t,xy,tf⟩
    · rintro ⟨xa,t,xy,tf⟩
      have yk := (fn.bound_l ⟨t,xy,tf⟩).2
      exact ⟨t,xy,(h t).mpr ⟨tf,(prod t).mpr ⟨x,y,xa,yk,xy⟩⟩⟩
  refine ⟨r,closed .diff f D D fX dX dX r slice,⟨?_,?_,?_⟩,exactRead⟩
  · intro t ht
    obtain_dep ⟨a,b,ha,hb,ab⟩ := (prod t).mp ((h t).mp ht).2
    exact ⟨a,ha,b,hb,ab⟩
  · intro a ha
    obtain_dep ⟨y,yk,ay⟩ := fn.2.1 a (sub a ha)
    exact ⟨y,yk,(exactRead a y).mpr ⟨ha,ay⟩⟩
  · intro a _ y _ z _ ay az
    exact (fn0_function_l K fn).1.2 a y z ((exactRead a y).mp ay).2 ((exactRead a z).mp az).2

private theorem cl_positive_split_l {X κ J P p A : M.Domain}
    (id : Cl_union_ideal_d X κ J) (power : Source_d X κ P) (field : Field_d κ P)
    (pP : M.mem p P) (pos : ¬ M.mem p J) (aP : M.mem A P) :
    ∃ q, M.mem q P ∧ ¬ M.mem q J ∧ M.MemberSubset q p ∧
      (M.MemberSubset q A ∨ ∀ x, M.mem x q → ¬ M.mem x A) := by
  classical
  obtain_dep ⟨B,bp,b⟩ := field.inter p A pP aP
  by_cases bj : M.mem B J
  · obtain_dep ⟨C,cP,c⟩ := field.diff A aP
    obtain_dep ⟨D,dP,d⟩ := field.inter p C pP cP
    refine ⟨D,dP,?_,fun x xd => ((d x).mp xd).1,.inr fun x xd => ((c x).mp ((d x).mp xd).2).2⟩
    intro dj
    obtain_dep ⟨T,tJ,t⟩ := id.join B D bj dj
    apply pos (id.down T p tJ ((power p).mp pP).1 ?_)
    intro x xp
    by_cases xa : M.mem x A
    · exact (t x).mpr (.inl ((b x).mpr ⟨xp,xa⟩))
    · exact (t x).mpr (.inr ((d x).mpr ⟨xp,(c x).mpr ⟨field.bounds p pP x xp,xa⟩⟩))
  · exact ⟨B,bp,bj,fun x xb => ((b x).mp xb).1,.inl fun x xb => ((b x).mp xb).2⟩

/-- 对枚举中的一个对象，先决定它代表的布尔子集，再处理它可能代表的回归函数。
    每一步仍给出原并模型中的实际正集。 -/
theorem cl_common_task_refine_l (K : M.Models KP) {X κ J P p a : M.Domain}
    (id : Cl_union_ideal_d X κ J) (power : Source_d X κ P) (field : Field_d κ P)
    (pP : M.mem p P) (pos : ¬ M.mem p J) (aX : M.mem a X) :
    ∃ q, M.mem q P ∧ ¬ M.mem q J ∧ M.MemberSubset q p ∧ Cl_task_d X κ a q := by
  classical
  obtain_dep ⟨p',p'P,nj,sub,dec⟩ : ∃ p', M.mem p' P ∧ ¬ M.mem p' J ∧ M.MemberSubset p' p ∧
      (M.MemberSubset a κ → M.MemberSubset p' a ∨ ∀ x, M.mem x p' → ¬ M.mem x a) := by
    by_cases s : M.MemberSubset a κ
    · obtain_dep ⟨p',pP,nj,sub,h⟩ := cl_positive_split_l id power field pP pos ((power a).mpr ⟨aX,s⟩)
      exact ⟨p',pP,nj,sub,fun _ => h⟩
    · exact ⟨p,pP,pos,fun _ h => h,fun h => (s h).elim⟩
  have decide {q} (s : M.MemberSubset q p') (aκ : M.MemberSubset a κ) :
      M.MemberSubset q a ∨ ∀ x, M.mem x q → ¬ M.mem x a :=
    (dec aκ).imp (fun d x hx => d x (s x hx)) (fun d x hx => d x (s x hx))
  by_cases task : ∃ A, M.mem A X ∧ M.MemberSubset A κ ∧ Fn0_d A κ a ∧
      ∀ x, M.mem x A → ∀ y, M.mem y κ → Rd_entry_d x y a → M.mem y x
  · obtain_dep ⟨A,aX',ak,fn,reg⟩ := task
    obtain_dep ⟨s,sP,sj,subS,hit⟩ := cl_positive_split_l id power field p'P nj ((power A).mpr ⟨aX',ak⟩)
    obtain_dep ⟨q,qP,qj,qs,fiber⟩ : ∃ q, M.mem q P ∧ ¬ M.mem q J ∧ M.MemberSubset q s ∧
        ((∀ x, M.mem x q → ¬ M.mem x A) ∨ ∃ y, M.mem y κ ∧
          ∀ x, M.mem x q → M.mem x A ∧ Rd_entry_d x y a) := by
      rcases hit with hit | miss
      · have sX := ((power s).mp sP).1
        obtain_dep ⟨r,rX,rf,read⟩ := cl_source_restrict_l K id.closed sX id.critical_mem aX hit fn
        obtain_dep ⟨y,q,yk,qX,qp,hr⟩ := id.press s r sX rX ⟨field.bounds s sP,sj⟩ rf
          (fun x y xs xy => reg x (hit x xs) y (rf.bound_l xy).2 ((read x y).mp xy).2)
        have qS x qx := ((hr x).mp qx).1
        refine ⟨q,(power q).mpr ⟨qX,qp.1⟩,qp.2,qS,.inr ⟨y,yk,fun x qx => ?_⟩⟩
        exact ⟨hit x (qS x qx),((read x y).mp ((hr x).mp qx).2).2⟩
      · exact ⟨s,sP,sj,fun _ h => h,.inl miss⟩
    have qp x hx := subS x (qs x hx)
    refine_pack ⟨q,qP,qj,fun x h => sub x (qp x h),decide qp,fun B _ _ bfn _ => ?_⟩
    have eq := K.1.eq_of_same_members A B fun x => ⟨fun xa => by
      obtain_dep ⟨y,_,xy⟩ := fn.2.1 x xa
      exact (bfn.bound_l xy).1,fun xb => by
      obtain_dep ⟨y,_,xy⟩ := bfn.2.1 x xb
      exact (fn.bound_l xy).1⟩
    exact eq ▸ fiber
  · exact_pack ⟨p',p'P,nj,sub,dec,fun A aX aκ fn reg => (task ⟨A,aX,aκ,fn,reg⟩).elim⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CommonTasks

section _merged_1_CommonRun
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
  obtain_dep ⟨S,prod⟩ := KP.kprod_exists_l K ω Q
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ cl_run_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ cl_run_pick_delta_l .. }
  let ρ : Env M 5 := ⟨fun i => [ω,X,Q,κ,e].get i,fun _ => ω⟩
  have sat s n : φ.toBinarySchema.denote ρ s n ↔ Cl_run_pick_d ω X Q κ e s n := readₛ cl_run_pick_sat_l K.1 ..
  obtain_dep ⟨G,gf,choose⟩ := cl_least_ordinal_l K φ ρ (X := S) (hw.isOrdinal K) (fun s hs => by
    obtain_dep ⟨i,iw,p,pQ,tag⟩ := (prod s).mp hs
    obtain_dep ⟨a,aX,ia⟩ := ef.2.1 i iw
    obtain_dep ⟨pP,nj⟩ := (pos p).mp pQ
    obtain_dep ⟨q,qP,qj,sub,task⟩ := cl_common_task_refine_l K id power field pP nj aX
    obtain_dep ⟨n,nq⟩ := onto q ((power q).mp qP).1
    exact ⟨n,(ef.bound_l nq).1,(sat s n).mpr
      ⟨i,iw,p,pQ,a,aX,q,(pos q).mpr ⟨qP,qj⟩,tag,ia,nq,sub,task⟩⟩)
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ cl_run_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ cl_run_next_delta_l .. }
  let η : Env M 4 := ⟨fun i => [ω,Q,e,G].get i,fun _ => ω⟩
  have step s t : ψ.toBinarySchema.denote η s t ↔ Cl_run_next_d ω Q e G s t := readₛ cl_run_next_sat_l K ..
  obtain_dep ⟨T,tf,values⟩ := co_bounded_graph_l K ψ η (A := S) (B := S) (fun s hs => by
    obtain_dep ⟨n,nw,sn⟩ := gf.2.1 s hs
    obtain_dep ⟨i,iw,p,pQ,a,aX,q,qQ,sp,ia,nq,sub,task⟩ := (sat s n).mp (choose s n sn)
    obtain_dep ⟨j,succ,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨t,tq⟩ := I.total j q
    exact ⟨t,(prod t).mpr ⟨j,jw,q,qQ,tq⟩,(step s t).mpr ⟨i,iw,j,jw,n,nw,p,pQ,q,qQ,sp,tq,succ,sn,nq⟩⟩) (by
      intro s _ t u ht hu
      obtain_dep ⟨i,iw,j,_,n,_,p,_,q,_,sp,tq,succ,sn,nq⟩ := (step s t).mp ht
      obtain_dep ⟨i',_,j',_,n',_,p',_,q',_,sp',uq',succ',sn',n'q'⟩ := (step s u).mp hu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sp'
      have en := (fn0_function_l K gf).1.2 s n n' sn sn'
      subst n'
      have eq := (fn0_function_l K ef).1.2 n q q' nq n'q'
      subst q'
      exact kpair_unique_l M K.1 tq (succ'.eq K.1 succ ▸ uq'))
  have advance {s t} (st : Rd_entry_d s t T) :
      ∃ i j p q, KPair_d M s i p ∧ KPair_d M t j q ∧ M.SuccessorOf j i ∧
        M.MemberSubset q p ∧ ∀ a, Rd_entry_d i a e → Cl_task_d X κ a q := by
    obtain_dep ⟨i,iw,j,_,n,_,p,_,q,_,sp,tq,succ,sn,nq⟩ := (step s t).mp ((values s t).mp st).2
    obtain_dep ⟨i',_,p',_,a,_,q',_,sp',ia,nq',sub,task⟩ := (sat s n).mp (choose s n sn)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sp'
    have eq := (fn0_function_l K ef).1.2 n q q' nq nq'
    subst q'
    exact_pack ⟨i,j,p,q,sp,tq,succ,sub,fun b ib => (fn0_function_l K ef).1.2 i a b ia ib ▸ task⟩
  obtain_dep ⟨z,empty,zw⟩ := hw.1.1
  obtain ⟨s₀,tag₀⟩ := I.total z p₀
  obtain_dep ⟨h,hf,zero,iterate⟩ := kp_iterate_l K sep hw empty ((prod s₀).mpr ⟨z,zw,p₀,pQ,tag₀⟩) tf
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
    obtain_dep ⟨s,sS,_,tag⟩ := (atStage i p).mp ip
    obtain_dep ⟨t,_,q,qQ,other⟩ := (prod s).mp sS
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
      obtain_dep ⟨A,cut⟩ := KP.separation_exists_d K φ ρ ω
      exact ⟨A,fun j => (cut j).trans (and_congr_right fun _ => sat j)⟩
    · intro w ew
      have eq := K.1.eq_of_same_members w z (fun x => iff_of_false (ew x) (empty x))
      exact ⟨p₀,pQ,eq.symm ▸ (atStage z p₀).mpr ⟨s₀,(hf.bound_l zero).2,zero,tag₀⟩⟩
    · intro i iw ih j succ
      obtain_dep ⟨p,_,ip⟩ := ih
      obtain_dep ⟨s,_,is,sp⟩ := (atStage i p).mp ip
      obtain_dep ⟨k,ks,kw⟩ := hw.1.2 i iw
      obtain_dep ⟨t,tS,jt⟩ := hf.2.1 j (ks.eq K.1 succ ▸ kw)
      obtain_dep ⟨i',j',p',q,sp',tq,ss,_,_⟩ := advance (iterate i j s t succ is jt)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp' sp
      have jq := (atStage j q).mpr ⟨t,tS,jt,ss.eq K.1 succ ▸ tq⟩
      exact ⟨q,point j q jq,jq⟩
  obtain_dep ⟨f,ff,read⟩ := co_bounded_graph_l K χ ξ (A := ω) (B := Q) clock (by
    intro i _ p q ip iq
    obtain_dep ⟨s,_,is,sp⟩ := (atStage i p).mp ip
    obtain_dep ⟨t,_,it,tq⟩ := (atStage i q).mp iq
    have eq := (fn0_function_l K hf).1.2 i t s it is
    exact (kpair_injective_l M sp (eq ▸ tq)).2)
  have state {i p} (ip : Rd_entry_d i p f) : ∃ s, Rd_entry_d i s h ∧ KPair_d M s i p := by
    obtain_dep ⟨s,_,is,sp⟩ := (atStage i p).mp ((read i p).mp ip).2
    exact ⟨s,is,sp⟩
  refine ⟨f,ff,fun w ew => ?_,fun i j p q succ ip jq => ?_⟩
  · have eq := K.1.eq_of_same_members w z (fun x => iff_of_false (ew x) (empty x))
    exact eq.symm ▸ (read z p₀).mpr ⟨zw,(atStage z p₀).mpr ⟨s₀,(hf.bound_l zero).2,zero,tag₀⟩⟩
  obtain_dep ⟨s,is,sp⟩ := state ip
  obtain_dep ⟨t,jt,tq⟩ := state jq
  obtain_dep ⟨i',j',p',q',sp',tq',_,sub,hit⟩ := advance (iterate i j s t succ is jt)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp' sp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tq' tq
  exact ⟨sub,hit⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CommonRun
