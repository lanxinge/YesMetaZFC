import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermEvaluation

/-! # 有限项的构造与求值方程

子项是指令码的遗传成员。用模型内的分离和正则公理归纳，既不要求程序
外部良基，也不以外部递归产生求值函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X G T p a b x y : M.Domain} {k : M.Models KP}

theoremₛ Ra_tm_head_d.op_l (h : Ra_tm_head_d k p a b) :
    ∃ n, n < 5 ∧ Sop_d (kp_pair_l k) n p a b := by
  rcases h with h | h | h | h | h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩
  · exact ⟨4,by decide,h⟩

theoremₛ ra_tm_head_l {n} (hn : n < 5) (op : Sop_d (kp_pair_l k) n p a b) : Ra_tm_head_d k p a b := by
  have cases' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl
  · exact .inl op
  · exact .inr (.inl op)
  · exact .inr (.inr (.inl op))
  · exact .inr (.inr (.inr (.inl op)))
  · exact .inr (.inr (.inr (.inr op)))

theoremₛ ra_tm_args_l {n} (tr : M.TransitiveSet T) (sub : M.MemberSubset p T)
    (op : Sop_d (kp_pair_l k) n p a b) : M.mem a T ∧ M.mem b T := by
  obtain_dep ⟨q,z,_,ab,pair⟩ := op
  obtain_dep ⟨t,tp,qt⟩ := (kpair_union_l M pair q).mpr (.inr rfl)
  exact ab.mem_l M tr (tr t (sub t tp) q qt)

theoremₛ ra_tm_induction_l (Z : M.Models ZF) (tr : M.TransitiveSet X) (P : M.Domain → Prop)
    (sep : ∃ D, ∀ p, M.mem p D ↔ M.mem p X ∧ P p)
    (var : ∀ p, M.mem p X → Ra_tm_var_d (ZF.modelsKP Z) X p → P p)
    (node : ∀ p a b, M.mem p X → M.mem a X → M.mem b X → P a → P b →
      ∀ n, n < 5 → Sop_d (kp_pair_l (ZF.modelsKP Z)) n p a b → P p) :
    ∀ p, M.mem p X → P p := by
  apply ZF.hereditary_induction_l Z tr P sep
  intro p px T tt pt ih
  by_cases v : Ra_tm_var_d (ZF.modelsKP Z) X p
  · exact var p px v
  obtain_dep ⟨a,ax,b,bx,h⟩ := Classical.byContradiction (fun no => v no)
  obtain_dep ⟨n,hn,op⟩ := h.op_l
  obtain ⟨at',bt⟩ := ra_tm_args_l tt pt op
  exact node p a b px ax bx (ih a at').2 (ih b bt).2 n hn op

def Ra_tm_body_d (k : M.Models KP) (X G a b x y : M.Domain) : Nat → Prop
  | 0 => y = a
  | 1 => ∃ u v, Ra_tm_d k X G a x u ∧ Ra_tm_d k X G b x v ∧ KPair_d M y u v
  | 2 => ∃ u, Ra_tm_d k X G a x u ∧ Ra_tm_d k X G b u y
  | 3 => Rd_entry_d x y G
  | 4 => Rd_fun_d .union x x x y
  | _ => False

private theoremₛ ra_tm_leaf_l (cl : Rd_closed_d X)
    (px : M.mem p X) (xx : M.mem x X) (yx : M.mem y X)
    (leaf : ∀ T, Ra_tm_line_d k X G T p x y) : Ra_tm_d k X G p x y := by
  obtain_dep ⟨T,tx,diff⟩ := cl.exists_l k .diff xx xx xx
  have run : Ra_tm_run_d k X G T := by
    rintro _ _ _ _ _ _ ⟨w,wt,_⟩
    have no := (diff w).mp wt
    exact (no.2 no.1).elim
  exact run.append_l cl tx px xx yx (leaf T)

theoremₛ ra_tm_var_l (cl : Rd_closed_d X) (px : M.mem p X) (xx : M.mem x X)
    (v : Ra_tm_var_d k X p) : Ra_tm_d k X G p x x :=
  ra_tm_leaf_l cl px xx xx fun _ => .inl ⟨v,rfl⟩

theoremₛ Ra_tm_d.var_l (tr : M.TransitiveSet X) (v : Ra_tm_var_d k X p)
    (h : Ra_tm_d k X G p x y) : y = x := by
  obtain ⟨px,xx,yx⟩ := h.mem_l tr
  obtain_dep ⟨T,_,run,row⟩ := h
  rcases run p px x xx y yx row with h | ⟨a,ax,b,bx,body⟩
  · exact h.2
  exfalso
  refine v ⟨a,ax,b,bx,?_⟩
  rcases body with h | h | h | h | h
  all_goals exact ra_tm_head_l (by decide) h.1

/-- 读取一条已核验的指令，并把子项所在的同一张表用作其求值见证。 -/
theoremₛ Ra_tm_d.read_l {n} (tr : M.TransitiveSet X) (hn : n < 5)
    (op : Sop_d (kp_pair_l k) n p a b) (h : Ra_tm_d k X G p x y) :
    Ra_tm_body_d k X G a b x y n := by
  obtain ⟨px,xx,yx⟩ := h.mem_l tr
  obtain_dep ⟨T,tx,run,row⟩ := h
  rcases run p px x xx y yx row with v | ⟨c,_,d,_,body⟩
  · obtain ⟨ax,bx⟩ := ra_tm_args_l tr (tr p px) op
    exact (v.1 ⟨a,ax,b,bx,ra_tm_head_l hn op⟩).elim
  rcases body with h | h | h | h | h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := sop_injective_l _ k h.1 op
  · exact h.2
  · obtain_dep ⟨u,_,v,_,hu,hv,pair⟩ := h.2
    exact ⟨u,v,⟨T,tx,run,hu⟩,⟨T,tx,run,hv⟩,pair⟩
  · obtain_dep ⟨u,_,hu,hv⟩ := h.2
    exact ⟨u,⟨T,tx,run,hu⟩,⟨T,tx,run,hv⟩⟩
  · exact h.2
  · exact h.2

/-- 拼接两张表只取并，不需要为同一个子项选择唯一的记录。 -/
theoremₛ ra_tm_build_l {n} (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (px : M.mem p X) (xx : M.mem x X) (yx : M.mem y X)
    (op : Sop_d (kp_pair_l k) n p a b) (body : Ra_tm_body_d k X G a b x y n) :
    Ra_tm_d k X G p x y := by
  obtain ⟨ax,bx⟩ := ra_tm_args_l tr (tr p px) op
  match n with
  | 0 => exact ra_tm_leaf_l cl px xx yx fun _ => .inr ⟨a,ax,b,bx,.inl ⟨op,body⟩⟩
  | 1 =>
    obtain_dep ⟨u,v,hu,hv,pair⟩ := body
    have ux := (hu.mem_l tr).2.2
    have vx := (hv.mem_l tr).2.2
    obtain_dep ⟨T,tx,ht,l⟩ := hu
    obtain_dep ⟨U,ux',hU,r⟩ := hv
    obtain_dep ⟨V,vx',run,tv,uv⟩ := ht.union_l cl tx ux' hU
    exact run.append_l cl vx' px xx yx (.inr ⟨a,ax,b,bx,
      .inr (.inl ⟨op,u,ux,v,vx,l.mono_l tv,r.mono_l uv,pair⟩)⟩)
  | 2 =>
    obtain_dep ⟨u,hu,hv⟩ := body
    have ux := (hu.mem_l tr).2.2
    obtain_dep ⟨T,tx,ht,l⟩ := hu
    obtain_dep ⟨U,ux',hU,r⟩ := hv
    obtain_dep ⟨V,vx,run,tv,uv⟩ := ht.union_l cl tx ux' hU
    exact run.append_l cl vx px xx yx (.inr ⟨a,ax,b,bx,
      .inr (.inr (.inl ⟨op,u,ux,l.mono_l tv,r.mono_l uv⟩))⟩)
  | 3 => exact ra_tm_leaf_l cl px xx yx fun _ => .inr ⟨a,ax,b,bx,.inr (.inr (.inr (.inl ⟨op,body⟩)))⟩
  | 4 => exact ra_tm_leaf_l cl px xx yx fun _ => .inr ⟨a,ax,b,bx,.inr (.inr (.inr (.inr ⟨op,body⟩)))⟩
  | _ + 5 => exact False.elim body

end YesMetaZFC.SetTheory.InnerModel
