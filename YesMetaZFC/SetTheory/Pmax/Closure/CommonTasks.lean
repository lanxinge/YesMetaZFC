import YesMetaZFC.SetTheory.Pmax.Closure.UnionIdeal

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
  obtain ⟨P,prod⟩ := rd_fun_exists_l K .prod A κ κ
  have pX := closed .prod A κ κ aX kX kX P prod
  obtain ⟨D,cut⟩ := rd_fun_exists_l K .diff f P P
  have dX := closed .diff f P P fX pX pX D cut
  obtain ⟨r,slice⟩ := rd_fun_exists_l K .diff f D D
  have h t : M.mem t r ↔ M.mem t f ∧ M.mem t P := by
    constructor
    · intro ht
      obtain ⟨tf,nd⟩ := (slice t).mp ht
      exact ⟨tf,Classical.byContradiction fun np => nd ((cut t).mpr ⟨tf,np⟩)⟩
    · rintro ⟨tf,tp⟩
      exact (slice t).mpr ⟨tf,fun td => ((cut t).mp td).2 tp⟩
  have exactRead x y : Rd_entry_d x y r ↔ M.mem x A ∧ Rd_entry_d x y f := by
    constructor
    · rintro ⟨t,xy,tr⟩
      obtain ⟨tf,tp⟩ := (h t).mp tr
      obtain ⟨a,b,ha,_,ab⟩ := (prod t).mp tp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ab
      exact ⟨ha,t,xy,tf⟩
    · rintro ⟨xa,t,xy,tf⟩
      have yk := (fn.bound_l ⟨t,xy,tf⟩).2
      exact ⟨t,xy,(h t).mpr ⟨tf,(prod t).mpr ⟨x,y,xa,yk,xy⟩⟩⟩
  refine ⟨r,closed .diff f D D fX dX dX r slice,⟨?_,?_,?_⟩,exactRead⟩
  · intro t ht
    obtain ⟨a,b,ha,hb,ab⟩ := (prod t).mp ((h t).mp ht).2
    exact ⟨a,ha,b,hb,ab⟩
  · intro a ha
    obtain ⟨y,yk,ay⟩ := fn.2.1 a (sub a ha)
    exact ⟨y,yk,(exactRead a y).mpr ⟨ha,ay⟩⟩
  · intro a _ y _ z _ ay az
    exact (fn0_function_l K fn).1.2 a y z ((exactRead a y).mp ay).2 ((exactRead a z).mp az).2

private theorem cl_positive_split_l {X κ J P p A : M.Domain}
    (id : Cl_union_ideal_d X κ J) (power : Source_d X κ P) (field : Field_d κ P)
    (pP : M.mem p P) (pos : ¬ M.mem p J) (aP : M.mem A P) :
    ∃ q, M.mem q P ∧ ¬ M.mem q J ∧ M.MemberSubset q p ∧
      (M.MemberSubset q A ∨ ∀ x, M.mem x q → ¬ M.mem x A) := by
  classical
  obtain ⟨B,bp,b⟩ := field.inter p A pP aP
  by_cases bj : M.mem B J
  · obtain ⟨C,cP,c⟩ := field.diff A aP
    obtain ⟨D,dP,d⟩ := field.inter p C pP cP
    refine ⟨D,dP,?_,fun x xd => ((d x).mp xd).1,.inr fun x xd => ((c x).mp ((d x).mp xd).2).2⟩
    intro dj
    obtain ⟨T,tJ,t⟩ := id.join B D bj dj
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
  obtain ⟨p',p'P,nj,sub,dec⟩ : ∃ p', M.mem p' P ∧ ¬ M.mem p' J ∧ M.MemberSubset p' p ∧
      (M.MemberSubset a κ → M.MemberSubset p' a ∨ ∀ x, M.mem x p' → ¬ M.mem x a) := by
    by_cases s : M.MemberSubset a κ
    · obtain ⟨p',pP,nj,sub,h⟩ := cl_positive_split_l id power field pP pos ((power a).mpr ⟨aX,s⟩)
      exact ⟨p',pP,nj,sub,fun _ => h⟩
    · exact ⟨p,pP,pos,fun _ h => h,fun h => (s h).elim⟩
  have decide {q} (s : M.MemberSubset q p') (aκ : M.MemberSubset a κ) :
      M.MemberSubset q a ∨ ∀ x, M.mem x q → ¬ M.mem x a :=
    (dec aκ).imp (fun d x hx => d x (s x hx)) (fun d x hx => d x (s x hx))
  by_cases task : ∃ A, M.mem A X ∧ M.MemberSubset A κ ∧ Fn0_d A κ a ∧
      ∀ x, M.mem x A → ∀ y, M.mem y κ → Rd_entry_d x y a → M.mem y x
  · obtain ⟨A,aX',ak,fn,reg⟩ := task
    obtain ⟨s,sP,sj,subS,hit⟩ := cl_positive_split_l id power field p'P nj ((power A).mpr ⟨aX',ak⟩)
    obtain ⟨q,qP,qj,qs,fiber⟩ : ∃ q, M.mem q P ∧ ¬ M.mem q J ∧ M.MemberSubset q s ∧
        ((∀ x, M.mem x q → ¬ M.mem x A) ∨ ∃ y, M.mem y κ ∧
          ∀ x, M.mem x q → M.mem x A ∧ Rd_entry_d x y a) := by
      rcases hit with hit | miss
      · have sX := ((power s).mp sP).1
        obtain ⟨r,rX,rf,read⟩ := cl_source_restrict_l K id.closed sX id.critical_mem aX hit fn
        obtain ⟨y,q,yk,qX,qp,hr⟩ := id.press s r sX rX ⟨field.bounds s sP,sj⟩ rf
          (fun x y xs xy => reg x (hit x xs) y (rf.bound_l xy).2 ((read x y).mp xy).2)
        have qS x qx := ((hr x).mp qx).1
        refine ⟨q,(power q).mpr ⟨qX,qp.1⟩,qp.2,qS,.inr ⟨y,yk,fun x qx => ?_⟩⟩
        exact ⟨hit x (qS x qx),((read x y).mp ((hr x).mp qx).2).2⟩
      · exact ⟨s,sP,sj,fun _ h => h,.inl miss⟩
    have qp x hx := subS x (qs x hx)
    refine ⟨q,qP,qj,fun x h => sub x (qp x h),decide qp,fun B _ _ bfn _ => ?_⟩
    have eq := K.1.eq_of_same_members A B fun x => ⟨fun xa => by
      obtain ⟨y,_,xy⟩ := fn.2.1 x xa
      exact (bfn.bound_l xy).1,fun xb => by
      obtain ⟨y,_,xy⟩ := bfn.2.1 x xb
      exact (fn.bound_l xy).1⟩
    exact eq ▸ fiber
  · exact ⟨p',p'P,nj,sub,dec,fun A aX aκ fn reg => (task ⟨A,aX,aκ,fn,reg⟩).elim⟩

end YesMetaZFC.SetTheory.Pmax
