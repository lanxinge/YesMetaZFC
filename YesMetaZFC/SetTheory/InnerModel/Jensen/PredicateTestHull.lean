import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestLow
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermImage

/-! # 测试等级的闭壳

只要求壳对基本运算和本级原始操作封闭。本级能够调用前一级的求值图，
所以这个条件已同时给出全部更低等级的封闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A X L s p U n m G H S T : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_tclosed_d / ra_tclosed_m (X G U) in M using k,k.1 :=
  ⟪U ⊆ X ∧ rd_closed_sat_l(U) ∧ ∀ q ∈ U, ∀ y, rd_entry0_sat_l(q,y,G) → y ∈ U⟫

variable (k : M.Models KP) in
set_predicate Ra_thull_d / ra_thull_m (X G s A p U) in M using k,k.1 :=
  ⟪s ⊆ U ∧ A ∈ U ∧ p ∈ U ∧ Ra_tclosed_d(X,G,U) ∧
    ∀ V, s ⊆ V → A ∈ V → p ∈ V → Ra_tclosed_d(X,G,V) → U ⊆ V⟫

theoremₛ ra_tclosed_self_l (k : M.Models KP) (cl : Rd_closed_d X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) G X X) : Ra_tclosed_d X G X :=
  ⟨fun _ h => h,cl,fun _ _ _ h => fn.output_mem_of_pairMember h⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ ra_thull_exists_l (cl : Rd_closed_d X) (fn : M.IsSetFunctionFromTo I G X X)
    (sub : M.MemberSubset s X) (ax : M.mem A X) (px : M.mem p X) :
    ∃ U, Ra_thull_d X G s A p U := by
  obtainₛ U,read := ⟪x ∈ X | ∀ V, s ⊆ V → A ∈ V → p ∈ V → Ra_tclosed_d(X,G,V) → x ∈ V⟫
  have ux : M.MemberSubset U X := fun x xu => ((read x).mp xu).1
  have least V (sv : M.MemberSubset s V) (av : M.mem A V) (pv : M.mem p V) (h : Ra_tclosed_d X G V) : M.MemberSubset U V :=
    fun x xu => ((read x).mp xu).2 V sv av pv h
  refine ⟨U,fun x xs => (read x).mpr ⟨sub x xs,fun _ h _ _ _ => h x xs⟩,
    (read A).mpr ⟨ax,fun _ _ h _ _ => h⟩,(read p).mpr ⟨px,fun _ _ _ h _ => h⟩,⟨ux,?_,?_⟩,least⟩
  · intro o a b c au bu cu y h
    refine (read y).mpr ⟨cl o a b c (ux _ au) (ux _ bu) (ux _ cu) y h,?_⟩
    intro V sv av pv hv
    have inc := least V sv av pv hv
    exact hv.2.1 o a b c (inc _ au) (inc _ bu) (inc _ cu) y h
  · intro q qu y qy
    exact (read y).mpr ⟨fn.output_mem_of_pairMember qy,fun V sv av pv hv =>
      hv.2.2 q (least V sv av pv hv q qu) y qy⟩

/-- 先用常量标号 3 调用旧操作，再在新操作中读取该项的值。 -/
theoremₛ Ra_tclosed_d.prev_l (t : Ra_base_d X) (fn : M.IsSetFunctionFromTo I G X X)
    (eval : Ra_tm_graph_d k X G H) (jump : Ra_jump_d k X L H S) (closed : Ra_tclosed_d X S U) :
    Ra_tclosed_d X G U := by
  obtain ⟨sub,cl,op⟩ := closed
  refine ⟨sub,cl,?_⟩
  intro x xu y xy
  obtain_dep ⟨p,pu,call⟩ := cl.sop_l k 3 xu xu
  obtain_dep ⟨v,vu,pair⟩ := cl.pair_l k pu xu
  obtain_dep ⟨q,qu,z,zu,num,tag⟩ := cl.tag_l k 0 vu
  obtain_dep ⟨o,_,qo⟩ := jump.1.2.2 q (sub _ qu)
  have yx := fn.output_mem_of_pairMember xy
  have val := ra_tm_build_l t.trans t.closed (sub p pu) (sub x xu) yx call (G := G) xy
  have ans := jump.eval_l (sub v vu) ⟨z,sub z zu,num,tag⟩ qo
  have single := ans.success_l (fun _ _ _ _ => eval.1.1.2 v _ _) yx (eval.entry_l Z t fn pair val)
  have ou := op q qu o qo
  exact cl .union o o o ou ou ou y (ra_unwrap_l single)

theoremₛ Ra_tclosed_d.lower_l (hw : M.IsOmega ω) (t : Ra_base_d X)
    (a : Ra_grade_d k ω A X L n G H) (b : Ra_grade_d k ω A X L m S T)
    (sub : M.MemberSubset n m) (closed : Ra_tclosed_d X S U) : Ra_tclosed_d X G U := by
  have same {j P Q} (g : Ra_grade_d k ω A X L j P Q) (h : Ra_tclosed_d X P U) (eq : n = j) :
      Ra_tclosed_d X G U := by
    subst j
    obtain ⟨rfl,rfl⟩ := a.unique_l Z hw t.trans t.closed g
    exact h
  apply hw.induction (fun j => ∀ P Q, Ra_grade_d k ω A X L j P Q →
    M.MemberSubset n j → Ra_tclosed_d X P U → Ra_tclosed_d X G U)
    ?_ ?_ ?_ m b.unfold_l.1 S T b sub closed
  · obtainₛ D,read := ⟪j ∈ ω | ∀ P Q, Ra_grade_d(ω,A,X,L,j,P,Q) →
      n ⊆ j → Ra_tclosed_d(X,P,U) → Ra_tclosed_d(X,G,U)⟫
    exact ⟨D,read⟩
  · intro e empty _ _ g ne h
    exact same g h (Z.1.eq_of_same_members n e fun x => ⟨ne x,fun he => (empty x he).elim⟩)
  intro i iw ih j ij P Q g nj h
  obtain_dep ⟨V,W,prev,jump⟩ := g.prev_l hw ij
  have lower := h.prev_l Z t prev.functions_l.1 prev.unfold_l.2.1 jump
  rcases (hw.isOrdinal k).compare_eq_l Z.1 a.unfold_l.1 iw with rfl | ni | small
  · exact same prev lower rfl
  · exact ih V W prev ((hw.members_areOrdinals k i iw).transitive n ni) lower
  · apply same g h
    have on' := hw.members_areOrdinals k n a.unfold_l.1
    refine Z.1.eq_of_same_members n j fun x => ⟨nj x,fun xj => ?_⟩
    exact ((ij x).mp xj).elim (on'.transitive i small x) (fun e => (Z.1.eq_of_same_members _ _ e).symm ▸ small)

end YesMetaZFC.SetTheory.InnerModel
