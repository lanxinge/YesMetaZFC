import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureEvaluator

/-! # 核验矩阵的逐点语义

读出程序指令后，原子情形只查询当前赋值。其余两种情形必须识别出
一份高一级参数包，且所有将要查询的子式行号都严格低于该表的序数界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable {l : M.Models KP}

def Rth_atom_d (l : M.Models KP) (R s w : M.Domain) : Prop :=
  ∃ i j x y, Rd_entry_d i x s ∧ Rd_entry_d j y s ∧
    ((Sop_d (kp_pair_l l) 0 w i j ∧ Rd_entry_d x y R) ∨ (Sop_d (kp_pair_l l) 1 w i j ∧ x = y))

def Rth_branch_d (l : M.Models KP) (X F s t p w b q T : M.Domain) : Prop :=
  ∃ i j, M.mem j b ∧
    ((Sop_d (kp_pair_l l) 2 w i j ∧ q = p ∧ M.mem i b ∧ ¬ (Rd_entry_d i t T ∨ Rd_entry_d j t T)) ∨
     (Sop_d (kp_pair_l l) 3 w i j ∧ ∃ x y, M.mem x X ∧ M.mem y X ∧
       Rth_arg_d q F y t ∧ Se_write_d s i x y ∧ Rd_entry_d j t T))

theoremₛ rth_op_mem_l {d : Nat} (tr : M.TransitiveSet X) (wx : M.mem w X)
    (op : Sop_d (kp_pair_l l) d w i j) : M.mem i X ∧ M.mem j X := by
  obtain_dep ⟨v,_,_,pair,tag⟩ := op
  exact pair.mem_l M tr (tag.mem_l M tr wx).2

theoremₛ rth_arg_eq_l (l : M.Models KP) (h : Rth_arg_d p F s t) (g : Rth_arg_d q F s t) : p = q := by
  obtain_dep ⟨_,_,_,_,nz,z⟩ := h
  obtain_dep ⟨_,_,_,_,ne,e⟩ := g
  obtain rfl := num_unique_l l.1 nz ne
  obtain_dep ⟨a,st,b,fa,code⟩ := se_quad_l.mp z
  obtain_dep ⟨c,st',d,fc,code'⟩ := se_quad_l.mp e
  obtain rfl := (kp_pair_l l).unique st st'
  obtain rfl := (kp_pair_l l).unique fa fc
  exact (kp_pair_l l).unique code code'

variable (tr : M.TransitiveSet X) (px : M.mem p X) (arg : Rth_arg_d p F s t)
  (fn : M.IsSetFunction (kp_pair_l l) F) (row : Rd_entry_d r w F)
  (ctx : u = p ∨ Se_key_d u p)
include arg fn row ctx in
private theoremₛ rth_head_read_l {v : Fin 12 → M.Domain} (h : Rth_head_d r u v) :
    v 0 = p ∧ v 1 = F ∧ v 2 = s ∧ v 3 = t ∧ v 4 = w := by
  obtain ⟨a,key,hrow⟩ := h
  have ep : v 0 = p := by
    rcases ctx with rfl | ⟨_,_,_,_,pair⟩
    · exact key.elim Eq.symm (fun h => (arg.separate_l a h).elim)
    · rcases key with eq | tag
      · subst u
        exact (a.separate_l arg ((se_key_l pair).mpr rfl)).elim
      · exact ((se_key_l pair).mp tag).symm
  obtain ⟨ef,es,et⟩ := (show Rth_arg_d p (v 1) (v 2) (v 3) from ep ▸ a).unique_l arg
  exact ⟨ep,ef,es,et,fn.2 _ _ _ (ef ▸ hrow) row⟩

include tr px arg fn row ctx in
theoremₛ rth_eval_iff_l (ux : M.mem u X) :
    Rth_eval_d l X R r u ↔ Rth_atom_d l R s w ∨
      ∃ b q T, Rd_quad_d u p b q T ∧ Rth_branch_d l X F s t p w b q T := by
  obtain ⟨fx,sx,tx⟩ := arg.mem_l tr px
  have wx := (rd_entry_transitive_l tr fx row).2
  constructor
  · rintro ⟨v,vx,h,k⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := rth_head_read_l arg fn row ctx h
    rcases k with ⟨⟨op,ix,jy⟩,xy⟩ | ⟨op,ix,jx⟩ | ⟨tag,jb,body⟩
    · exact .inl ⟨_,_,_,_,ix,jy,.inl ⟨op,xy⟩⟩
    · exact .inl ⟨_,_,_,_,ix,jx,.inr ⟨op,rfl⟩⟩
    · refine .inr ⟨_,_,_,se_quad_l.mp tag,_,_,jb,body.imp_right ?_⟩
      exact fun h => ⟨h.1,_,_,vx 7,vx 8,h.2⟩
  have pack (i j x y b q T : {z // M.mem z X}) :
      let v : Fin 12 → M.Domain := fun a => ([
        (⟨p,px⟩ : {z // M.mem z X}),⟨F,fx⟩,⟨s,sx⟩,⟨t,tx⟩,⟨w,wx⟩,i,j,x,y,b,q,T].get a).val
      ((Rth_rel_d l v ∧ Rd_entry_d x.val y.val R) ∨ Rth_rest_d l u v) → Rth_eval_d l X R r u := by
    intro v h
    exact ⟨v,fun a => ([(⟨p,px⟩ : {z // M.mem z X}),⟨F,fx⟩,⟨s,sx⟩,⟨t,tx⟩,⟨w,wx⟩,i,j,x,y,b,q,T].get a).property,
      ⟨arg,ctx,row⟩,h⟩
  let d : {z // M.mem z X} := ⟨p,px⟩
  rintro (⟨i,j,x,y,ix,jy,op⟩ | ⟨b,q,T,tag,i,j,jb,body⟩)
  · obtain ⟨iu,xu⟩ := rd_entry_transitive_l tr sx ix
    obtain ⟨ju,yu⟩ := rd_entry_transitive_l tr sx jy
    apply pack ⟨i,iu⟩ ⟨j,ju⟩ ⟨x,xu⟩ ⟨y,yu⟩ d d d
    rcases op with ⟨rel,xy⟩ | ⟨eq,rfl⟩
    · exact .inl ⟨⟨rel,ix,jy⟩,xy⟩
    · exact .inr (.inl ⟨eq,ix,jy⟩)
  · obtain ⟨_,bx,qx,Tx⟩ := tag.mem_l tr ux
    have ju := tr b bx j jb
    rcases body with ⟨op,eq,ib,no⟩ | ⟨op,x,y,xx,yx,h⟩
    · exact pack ⟨i,tr b bx i ib⟩ ⟨j,ju⟩ d d ⟨b,bx⟩ ⟨q,qx⟩ ⟨T,Tx⟩
        (.inr (.inr ⟨se_quad_l.mpr tag,jb,.inl ⟨op,eq,ib,no⟩⟩))
    · exact pack ⟨i,(rth_op_mem_l tr wx op).1⟩ ⟨j,ju⟩ ⟨x,xx⟩ ⟨y,yx⟩ ⟨b,bx⟩ ⟨q,qx⟩ ⟨T,Tx⟩
        (.inr (.inr ⟨se_quad_l.mpr tag,jb,.inr ⟨op,h⟩⟩))

variable (query : Rth_query_d l ω c X t (Rth_eval_d l X R))
  (oa : M.IsOrdinal a) (ax : M.MemberSubset a X) (ra : M.mem r a)
include tr arg fn row query oa ax ra

theoremₛ rth_base_read_l (base : Rth_base_d l ω c X θ G) (tab : Rth_at_d G a p Q) :
    Rd_entry_d r t Q ↔ Rth_atom_d l R s w := by
  have px := (base.read_l.mp tab).2.1
  rw [query.base_l base tab oa ax,and_iff_right ra,rth_eval_iff_l tr px arg fn row (.inl rfl) px]
  refine or_iff_left ?_
  rintro ⟨_,_,_,⟨_,_,_,_,pair⟩,_⟩
  exact arg.separate_l arg ((se_key_l pair).mpr rfl)

theoremₛ rth_next_read_l (cl : Rd_closed_d X) (rx : M.MemberSubset ρ X)
    (prev : Rth_project_d θ X D ρ) (wr : M.mem ω ρ)
    (next : Rth_next_d l ω c X θ D ρ G) (tab : Rth_at_d G a p Q) :
    Rd_entry_d r t Q ↔ Rth_atom_d l R s w ∨
      ∃ b, M.mem b ρ ∧ ∃ q, M.mem q X ∧ ∃ T, M.mem T X ∧ Rth_at_d D b q T ∧
        Rth_branch_d l X F s t p w b q T := by
  have px := (next.read_l.mp tab).2.1
  have eval {b q T u} (br : M.mem b ρ) (qx : M.mem q X) (tx : M.mem T X)
      (tag : Rd_quad_d u p b q T) :
      Rth_eval_d l X R r u ↔ Rth_atom_d l R s w ∨ Rth_branch_d l X F s t p w b q T := by
    have ux := tag.closed_l l cl px (rx _ br) qx tx
    have ⟨_,_,_,_,ph⟩ := tag
    rw [rth_eval_iff_l tr px arg fn row (.inr ((se_key_l ph).mpr rfl)) ux]
    refine or_congr Iff.rfl ⟨?_,fun yes => ⟨b,q,T,tag,yes⟩⟩
    rintro ⟨b',q',T',tag',yes⟩
    obtain ⟨_,rfl,rfl,rfl⟩ := tag.unique_l tag'
    exact yes
  rw [query.next_l cl rx next tab oa ax,and_iff_right ra]
  constructor
  · rintro ⟨b,br,q,qx,T,tx,hit,u,tag,h⟩
    exact ((eval br qx tx tag).mp h).imp_right fun yes => ⟨b,br,q,qx,T,tx,hit,yes⟩
  · rintro (atom | ⟨b,br,q,qx,T,tx,hit,branch⟩)
    · obtain_dep ⟨T,tx,hit⟩ := prev.2 ω wr p px
      obtain_dep ⟨u,tag⟩ := rd_quad_exists_l l p ω p T
      exact ⟨ω,wr,p,px,T,tx,hit,u,tag,(eval wr px tx tag).mpr (.inl atom)⟩
    · obtain_dep ⟨u,tag⟩ := rd_quad_exists_l l p b q T
      exact ⟨b,br,q,qx,T,tx,hit,u,tag,(eval br qx tx tag).mpr (.inr branch)⟩

end YesMetaZFC.SetTheory.InnerModel
