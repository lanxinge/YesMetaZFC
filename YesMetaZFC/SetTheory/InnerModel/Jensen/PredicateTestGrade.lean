import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNextDefinition

/-! # 测试等级的内部历史

用 n 记录在一级规范选值之后又进行的选值次数。每行 ⟨n,G,H⟩ 保留该级
原始操作和全部有限项的统一求值图。历史只需向下封闭，行的唯一性由归纳推出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A X L n m F G H S T : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_grade_row_d / ra_grade_row_m (F n G H) in M using e :=
  ⟪∃ r ∈ F, rd_triple0_sat_l(r,n,G,H)⟫

variable (k : M.Models KP) in
set_predicate Ra_grades_d / ra_grades_m (ω A X L F) in M using k,k.1 :=
  ⟪∀ n G H, Ra_grade_row_d(F,n,G,H) → n ∈ ω ∧ Ra_tm_graph_d(X,G,H) ∧
    ((num0_sat_l[0] (n) ∧ Ra_sw_flag_d(A,X,L,G)) ∨
      ∃ m ∈ n, ∃ S T, KP.succ0_sat_l(n,m) ∧ Ra_grade_row_d(F,m,S,T) ∧ Ra_jump_d(X,L,T,G))⟫

variable (k : M.Models KP) in
set_predicate Ra_grade_d / ra_grade_m (ω A X L n G H) in M using k,k.1 :=
  ⟪∃ F, Ra_grades_d(ω,A,X,L,F) ∧ Ra_grade_row_d(F,n,G,H)⟫

namespace Ra_grade_d
variable {k : M.Models KP}

theoremₛ unfold_l (g : Ra_grade_d k ω A X L n G H) :
    M.mem n ω ∧ Ra_tm_graph_d k X G H ∧ ((Num_d 0 n ∧ Ra_sw_flag_d k A X L G) ∨
      ∃ m, M.mem m n ∧ ∃ S T, M.SuccessorOf n m ∧ Ra_grade_d k ω A X L m S T ∧ Ra_jump_d k X L T G) := by
  obtain_dep ⟨F,run,row⟩ := g
  obtain ⟨nw,h,b⟩ := run n G H row
  refine ⟨nw,h,b.imp_right ?_⟩
  rintro ⟨i,hin,s,t,hi,e,jump⟩
  exact ⟨i,hin,s,t,hi,⟨F,run,e⟩,jump⟩

theoremₛ functions_l (g : Ra_grade_d k ω A X L n G H) :
    M.IsSetFunctionFromTo (kp_pair_l k) G X X ∧ M.IsSetFunctionFromTo (kp_pair_l k) H X X := by
  obtain ⟨_,h,b⟩ := g.unfold_l
  exact ⟨b.elim (fun v => v.2.1) (fun ⟨_,_,_,_,_,_,v⟩ => v.1),h.1⟩

theoremₛ zero_l (g : Ra_grade_d k ω A X L n G H) (zero : ∀ t, ¬ M.mem t n) : Ra_sw_flag_d k A X L G :=
  g.unfold_l.2.2.elim And.right (fun ⟨i,hin,_⟩ => (zero i hin).elim)

theoremₛ prev_l (hw : M.IsOmega ω) (g : Ra_grade_d k ω A X L n G H) (mn : M.SuccessorOf n m) :
    ∃ S T, Ra_grade_d k ω A X L m S T ∧ Ra_jump_d k X L T G := by
  obtain ⟨nw,_,h⟩ := g.unfold_l
  rcases h with ⟨empty,_⟩ | ⟨i,hi,S,T,add,prev,jump⟩
  · exact (empty m mn.predecessor_mem).elim
  · obtain rfl := add.predecessor_eq k.1 ((hw.members_areOrdinals k n nw).mem hi) mn
    exact ⟨S,T,prev,jump⟩

end Ra_grade_d

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ ra_grade_zero_l (nw : M.mem n ω) (empty : ∀ t, ¬ M.mem t n)
    (flag : Ra_sw_flag_d k A X L G) (eval : Ra_tm_graph_d k X G H) : Ra_grade_d k ω A X L n G H := by
  obtain_dep ⟨p,gh⟩ := I.total G H
  obtain_dep ⟨r,nr⟩ := I.total n p
  have row : Rd_triple_d r n G H := ⟨p,gh,nr⟩
  obtainₛ F,single := ⟪{r,r}⟫
  refine ⟨F,?_,r,(single r).mpr (.inl rfl),row⟩
  rintro i s t ⟨w,wf,v⟩
  obtain rfl := ((single w).mp wf).elim id id
  obtain ⟨rfl,rfl,rfl⟩ := v.unique_l row
  exact ⟨nw,eval,.inl ⟨empty,flag⟩⟩

theoremₛ Ra_grade_d.next_l (g : Ra_grade_d k ω A X L m S T) (mn : M.SuccessorOf n m)
    (nw : M.mem n ω) (jump : Ra_jump_d k X L T G) (eval : Ra_tm_graph_d k X G H) :
    Ra_grade_d k ω A X L n G H := by
  obtain_dep ⟨F,run,r,rf,prev⟩ := g
  obtain_dep ⟨p,gh⟩ := I.total G H
  obtain_dep ⟨w,nw'⟩ := I.total n p
  have row : Rd_triple_d w n G H := ⟨p,gh,nw'⟩
  obtainₛ U,ins := ⟪F ∪ {w}⟫
  have sub := fun x h => (ins x).mpr (.inl h)
  refine ⟨U,?_,w,(ins w).mpr (.inr rfl),row⟩
  rintro i s t ⟨x,xu,v⟩
  rcases (ins x).mp xu with xf | rfl
  · obtain ⟨iw,ev,old⟩ := run i s t ⟨x,xf,v⟩
    refine ⟨iw,ev,old.imp_right ?_⟩
    rintro ⟨j,ji,h,l,add,⟨z,zf,zv⟩,op⟩
    exact ⟨j,ji,h,l,add,⟨z,sub z zf,zv⟩,op⟩
  · obtain ⟨rfl,rfl,rfl⟩ := v.unique_l row
    exact ⟨nw,eval,.inr ⟨m,mn.predecessor_mem,S,T,mn,⟨r,sub r rf,prev⟩,jump⟩⟩

end
end YesMetaZFC.SetTheory.InnerModel
