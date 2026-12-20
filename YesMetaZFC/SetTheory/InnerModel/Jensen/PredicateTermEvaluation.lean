import YesMetaZFC.SetTheory.HereditaryInduction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemFlagImage
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! # 带一次选值操作的一元有限项

每个层内对象都可作项。标号 0 至 4 分别表示常量、配对、复合、调用给定
全函数及取并，其他输入作变量。求值的见证是一张层内记录，行 ⟨p,x,y⟩
断言 p(x) = y。记录可以共享子项，不必选择求值次序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A X G T U p q a b x y z : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_tm_has_d / ra_tm_has_m (T p x y) in M using e :=
  ⟪∃ w ∈ T, rd_triple0_sat_l(w,p,x,y)⟫

theoremₛ ra_tm_has_delta_l {n} (T p x y : Term n) : (ra_tm_has_m T p x y).IsDelta0 :=
  .existsMem _ (rd_triple0_delta_l ..)

variable (k : M.Models KP) in
set_predicate Ra_tm_head_d / ra_tm_head_m (p a b) in M using k :=
  ⟪sop0_sat_l[0] (p,a,b) ∨ sop0_sat_l[1] (p,a,b) ∨ sop0_sat_l[2] (p,a,b) ∨
    sop0_sat_l[3] (p,a,b) ∨ sop0_sat_l[4] (p,a,b)⟫

theoremₛ ra_tm_head_delta_l {n} (p a b : Term n) : (ra_tm_head_m p a b).IsDelta0 :=
  .disj (sop0_delta_l ..) (.disj (sop0_delta_l ..) (.disj (sop0_delta_l ..)
    (.disj (sop0_delta_l ..) (sop0_delta_l ..))))

variable (k : M.Models KP) in
set_predicate Ra_tm_var_d / ra_tm_var_m (X p) in M using k :=
  ⟪¬ ∃ a ∈ X, ∃ b ∈ X, Ra_tm_head_d(p,a,b)⟫

variable (k : M.Models KP) in
set_predicate Ra_tm_line_d / ra_tm_line_m (X G T p x y) in M using k,k.1 :=
  ⟪(Ra_tm_var_d(X,p) ∧ Formula.satisfies_extensionalEq_iff_eq(y,x)) ∨
    ∃ a ∈ X, ∃ b ∈ X,
      (sop0_sat_l[0] (p,a,b) ∧ Formula.satisfies_extensionalEq_iff_eq(y,a)) ∨
      (sop0_sat_l[1] (p,a,b) ∧ ∃ u ∈ X, ∃ v ∈ X,
        Ra_tm_has_d(T,a,x,u) ∧ Ra_tm_has_d(T,b,x,v) ∧ kpair0_sat_l(y,u,v)) ∨
      (sop0_sat_l[2] (p,a,b) ∧ ∃ u ∈ X, Ra_tm_has_d(T,a,x,u) ∧ Ra_tm_has_d(T,b,u,y)) ∨
      (sop0_sat_l[3] (p,a,b) ∧ rd_entry0_sat_l(x,y,G)) ∨
      (sop0_sat_l[4] (p,a,b) ∧ rd_graph_sat_l[Rd_sym.union] (x,x,x,y))⟫

variable (k : M.Models KP) in
set_predicate Ra_tm_run_d / ra_tm_run_m (X G T) in M using k,k.1 :=
  ⟪∀ p ∈ X, ∀ x ∈ X, ∀ y ∈ X, Ra_tm_has_d(T,p,x,y) → Ra_tm_line_d(X,G,T,p,x,y)⟫

variable (k : M.Models KP) in
set_predicate Ra_tm_d / ra_tm_m (X G p x y) in M using k,k.1 :=
  ⟪∃ T ∈ X, Ra_tm_run_d(X,G,T) ∧ Ra_tm_has_d(T,p,x,y)⟫

theoremₛ Ra_tm_has_d.mono_l (sub : M.MemberSubset T U) (h : Ra_tm_has_d T p x y) :
    Ra_tm_has_d U p x y := by
  obtain_dep ⟨w,wt,row⟩ := h
  exact ⟨w,sub w wt,row⟩

variable {k : M.Models KP}

theoremₛ Ra_tm_line_d.mono_l (sub : M.MemberSubset T U) (h : Ra_tm_line_d k X G T p x y) :
    Ra_tm_line_d k X G U p x y := by
  rcases h with base | ⟨a,ax,b,bx,body⟩
  · exact .inl base
  refine .inr ⟨a,ax,b,bx,?_⟩
  rcases body with c | ⟨op,u,ux,v,vx,l,r,val⟩ | ⟨op,u,ux,l,r⟩ | leaf
  · exact .inl c
  · exact .inr (.inl ⟨op,u,ux,v,vx,l.mono_l sub,r.mono_l sub,val⟩)
  · exact .inr (.inr (.inl ⟨op,u,ux,l.mono_l sub,r.mono_l sub⟩))
  · exact .inr (.inr (.inr leaf))

theoremₛ Ra_tm_d.mem_l (tr : M.TransitiveSet X) (h : Ra_tm_d k X G p x y) :
    M.mem p X ∧ M.mem x X ∧ M.mem y X := by
  obtain_dep ⟨T,tx,_,w,wt,r,pair,code⟩ := h
  obtain ⟨px,rx⟩ := code.mem_l M tr (tr T tx w wt)
  exact ⟨px,pair.mem_l M tr rx⟩

theoremₛ Ra_tm_run_d.union_l (cl : Rd_closed_d X) (tx : M.mem T X) (ux : M.mem U X)
    (ht : Ra_tm_run_d k X G T) (hu : Ra_tm_run_d k X G U) :
    ∃ V, M.mem V X ∧ Ra_tm_run_d k X G V ∧ M.MemberSubset T V ∧ M.MemberSubset U V := by
  obtain_dep ⟨V,vx,un⟩ := cl.union_l k tx ux
  have tv : M.MemberSubset T V := fun w h => (un w).mpr (.inl h)
  have uv : M.MemberSubset U V := fun w h => (un w).mpr (.inr h)
  refine ⟨V,vx,?_,tv,uv⟩
  rintro p px x xx y yx ⟨w,wv,row⟩
  rcases (un w).mp wv with h | h
  · exact (ht p px x xx y yx ⟨w,h,row⟩).mono_l tv
  · exact (hu p px x xx y yx ⟨w,h,row⟩).mono_l uv

/-- 只要子项记录已经齐备，即可把本行附在记录中。 -/
theoremₛ Ra_tm_run_d.append_l (cl : Rd_closed_d X) (tx : M.mem T X) (run : Ra_tm_run_d k X G T)
    (px : M.mem p X) (xx : M.mem x X) (yx : M.mem y X)
    (line : Ra_tm_line_d k X G T p x y) : Ra_tm_d k X G p x y := by
  let I := kp_pair_l k
  obtain_dep ⟨v,xy⟩ := I.total x y
  obtain_dep ⟨w,pv⟩ := I.total p v
  have row : Rd_triple_d w p x y := ⟨v,xy,pv⟩
  have wx := cl .triple p x y px xx yx w (rd_triple_value_l k.1 row)
  obtain_dep ⟨U,ux,add⟩ := rd_insert_closed_l k cl tx wx
  have sub : M.MemberSubset T U := fun z h => (add z).mpr (.inl h)
  refine ⟨U,ux,?_,w,(add w).mpr (.inr rfl),row⟩
  rintro a ax b bx c cx ⟨s,su,code⟩
  rcases (add s).mp su with st | rfl
  · exact (run a ax b bx c cx ⟨s,st,code⟩).mono_l sub
  · obtain ⟨rfl,rfl,rfl⟩ := code.unique_l row
    exact line.mono_l sub

end YesMetaZFC.SetTheory.InnerModel
