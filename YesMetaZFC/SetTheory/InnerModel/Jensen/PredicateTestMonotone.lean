import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermAlgebra
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestHierarchy

/-! # 测试等级的单调性

由前一层的求值操作读出任意项 p 的值，并对其成功标记取并。这样得到的项
对每个实参都与 p 同值，因而不同等级的子项可以在较高一级直接复合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A X L n m G H S T U p q x y : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_copy_d / ra_copy_m (X G S p q) in M using k,k.1 :=
  ⟪∀ x y, Ra_tm_d(X,G,p,x,y) → Ra_tm_d(X,S,q,x,y)⟫

variable (k : M.Models KP) in
set_predicate Ra_extend_tm_d / ra_extend_tm_m (X G S) in M using k,k.1 :=
  ⟪∀ p ∈ X, ∃ q ∈ X, Ra_copy_d(X,G,S,p,q)⟫

variable {k : M.Models KP}

theoremₛ Ra_extend_tm_d.refl_l (k : M.Models KP) (X G : M.Domain) : Ra_extend_tm_d k X G G :=
  fun p px => ⟨p,px,fun _ _ h => h⟩

theoremₛ Ra_extend_tm_d.comp_l (a : Ra_extend_tm_d k X G S) (b : Ra_extend_tm_d k X S U) :
    Ra_extend_tm_d k X G U := by
  intro p px
  obtain_dep ⟨q,qx,pq⟩ := a p px
  obtain_dep ⟨r,rx,qr⟩ := b q qx
  exact ⟨r,rx,fun x y h => qr x y (pq x y h)⟩

theoremₛ ra_unwrap_l {o : M.Domain} (s : M.IsSingletonOf o x) : Rd_fun_d .union o o o x := by
  intro z
  exact ⟨fun h => ⟨x,(s x).mpr rfl,h⟩,fun ⟨u,uo,zu⟩ => (s u).mp uo ▸ zu⟩

variable (Z : M.Models ZF)
local_alias "l" => ZF.modelsKP Z
local_alias "I" => kp_pair_l l
variable (t : Ra_base_d X)
include t

/-- 读取统一求值表在实际输入对上的条目。 -/
theoremₛ Ra_tm_graph_d.entry_l {r} (fn : M.IsSetFunctionFromTo I G X X) (h : Ra_tm_graph_d l X G H)
    (pair : KPair_d M r p x) (v : Ra_tm_d l X G p x y) : Rd_entry_d r y H := by
  obtain ⟨px,xx,_⟩ := v.mem_l t.trans
  have rx := t.closed .opair p x p px xx px r (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨z,_,rz⟩ := h.1.2.2 r rx
  have eq := ((h.2 r z rz).read_l px xx pair).unique_l Z t.trans t.closed fn v
  exact eq ▸ rz

theoremₛ Ra_tm_graph_d.pos_l (fn : M.IsSetFunctionFromTo I G X X)
    (h : Ra_tm_graph_d l X G H) (v : Ra_tm_d l X G p x y) :
    Ra_pos_d X H p x ↔ ∃ z, M.mem z y := by
  obtain_dep ⟨_,pair⟩ := I.total p x
  exact Ra_pos_d.read_l t.trans h.1 pair (h.entry_l Z t fn pair v)

theoremₛ Ra_copy_d.pos_l (fn : M.IsSetFunctionFromTo I G X X) (h : Ra_tm_graph_d l X G H)
    (sn : M.IsSetFunctionFromTo I S X X) (s : Ra_tm_graph_d l X S T)
    (copy : Ra_copy_d l X G S p q) (px : M.mem p X) (xx : M.mem x X) :
    Ra_pos_d X H p x ↔ Ra_pos_d X T q x := by
  obtain_dep ⟨y,_,val,_⟩ := ra_tm_function_l Z t.trans t.closed fn p px x xx
  exact (h.pos_l Z t fn val).trans (s.pos_l Z t sn (copy x y val)).symm

theoremₛ Ra_jump_d.extend_l (fn : M.IsSetFunctionFromTo I G X X)
    (h : Ra_tm_graph_d l X G H) (jump : Ra_jump_d l X L H S) : Ra_extend_tm_d l X G S := by
  intro p px
  obtain_dep ⟨a,ax,con⟩ := t.const_l l px
  obtain_dep ⟨b,bx,var⟩ := t.var_l l
  obtain_dep ⟨c,cx,pair⟩ := t.pair_l l ax bx
  obtain_dep ⟨d,dx,call⟩ := t.dispatch_l l 0 cx
  obtain_dep ⟨e,ex,un⟩ := t.union_l l dx
  refine ⟨e,ex,?_⟩
  intro x y val
  obtain ⟨_,xx,yx⟩ := val.mem_l t.trans
  obtain_dep ⟨r,rx,pr⟩ := t.closed.pair_l l px xx
  obtain_dep ⟨q,qx,tag⟩ := t.closed.tag_l l 0 rx
  obtain_dep ⟨o,ox,qo⟩ := jump.1.2.2 q qx
  have ry := h.entry_l Z t fn pr val
  have single := (jump.eval_l rx tag qo).success_l (fun _ _ _ _ => h.1.1.2 r _ _) yx ry
  exact un (call (pair (con xx) (var xx) pr) tag ox qo) (ra_unwrap_l single)

theoremₛ Ra_grade_d.extend_l (hw : M.IsOmega ω)
    (g : Ra_grade_d l ω A X L n G H) (s : Ra_grade_d l ω A X L m S T)
    (nm : M.MemberSubset n m) : Ra_extend_tm_d l X G S := by
  have same {m F U} (a : Ra_grade_d l ω A X L m F U) (e : n = m) : Ra_extend_tm_d l X G F := by
    subst m
    obtain ⟨rfl,rfl⟩ := g.unique_l Z hw t.trans t.closed a
    exact Ra_extend_tm_d.refl_l l _ _
  apply hw.induction (fun j => ∀ f u, Ra_grade_d l ω A X L j f u → M.MemberSubset n j → Ra_extend_tm_d l X G f)
    ?_ ?_ ?_ m s.unfold_l.1 S T s nm
  · obtainₛ D,read := ⟪j ∈ ω | ∀ f u, Ra_grade_d(ω,A,X,L,j,f,u) → n ⊆ j → Ra_extend_tm_d(X,G,f)⟫
    exact ⟨D,read⟩
  · intro e empty _ _ h sub
    exact same h (Z.1.eq_of_same_members n e fun x => ⟨sub x,fun he => (empty x he).elim⟩)
  intro i iw ih j ij f u a sub
  have on' := hw.members_areOrdinals l n g.unfold_l.1
  rcases KP.ordinal_trichotomy_l l on' (hw.members_areOrdinals l i iw) with e | ni | small
  · subst i
    obtain_dep ⟨P,Q,prev,jump⟩ := a.prev_l hw ij
    exact (same prev rfl).comp_l (jump.extend_l Z t prev.functions_l.1 prev.unfold_l.2.1)
  · obtain_dep ⟨P,Q,prev,jump⟩ := a.prev_l hw ij
    exact (ih P Q prev ((hw.members_areOrdinals l i iw).transitive n ni)).comp_l
      (jump.extend_l Z t prev.functions_l.1 prev.unfold_l.2.1)
  · apply same a
    refine Z.1.eq_of_same_members n j fun x => ⟨sub x,fun xj => ?_⟩
    exact ((ij x).mp xj).elim (on'.transitive i small x) (fun e => (Z.1.eq_of_same_members _ _ e).symm ▸ small)

end YesMetaZFC.SetTheory.InnerModel
