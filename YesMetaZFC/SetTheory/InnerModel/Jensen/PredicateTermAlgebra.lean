import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermFunction

/-! # 一元项的组合运算

原始操作 G 可以随测试等级改变。只有调用 G 的一步需要读值，其余构造
均只使用原层自身的配对、取并和有限标号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X G a b p q x y : M.Domain}

/-- 进行有限项代入所需的载体条件。 -/
structure Ra_base_d (X : M.Domain) : Prop where
  trans : M.TransitiveSet X
  closed : Rd_closed_d X
  nonempty : ∃ x, M.mem x X

theoremₛ ja_base_l (K : M.Models KPi) {A α} (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
    (ne : ∃ x, M.mem x X) : Ra_base_d X :=
  ⟨ja_value_trans_l K lev,(ja_value_closed_l K oa lev).1,ne⟩

theoremₛ Rd_closed_d.sop_l (k : M.Models KP) (cl : Rd_closed_d X) (n : Nat)
    (ax : M.mem a X) (bx : M.mem b X) : ∃ p, M.mem p X ∧ Sop_d (kp_pair_l k) n p a b := by
  obtain_dep ⟨q,qx,ab⟩ := cl.pair_l k ax bx
  obtain_dep ⟨p,px,z,_,hz,code⟩ := cl.tag_l k n qx
  exact ⟨p,px,q,z,hz,ab,code⟩

namespace Ra_base_d
variable (k : M.Models KP) (t : Ra_base_d X)
include t

theoremₛ var_l : ∃ p, M.mem p X ∧ ∀ ⦃G x⦄, M.mem x X → Ra_tm_d k X G p x x := by
  obtain_dep ⟨_,xx⟩ := t.nonempty
  obtain_dep ⟨p,px,e⟩ := t.closed.numeral_l k xx 0
  have v : Ra_tm_var_d k X p := by
    rintro ⟨a,_,b,_,h⟩
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,pair⟩ := h.op_l
    exact e _ ((pair _).mpr (.inl rfl))
  exact ⟨p,px,fun _ _ x => ra_tm_var_l t.closed px x v⟩

theoremₛ const_l (ax : M.mem a X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x⦄, M.mem x X → Ra_tm_d k X G p x a := by
  obtain_dep ⟨p,px,op⟩ := t.closed.sop_l k 0 ax ax
  exact ⟨p,px,fun _ _ xx => ra_tm_build_l t.trans t.closed px xx ax op rfl⟩

theoremₛ pair_l (ax : M.mem a X) (bx : M.mem b X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x u v y⦄, Ra_tm_d k X G a x u → Ra_tm_d k X G b x v →
      KPair_d M y u v → Ra_tm_d k X G p x y := by
  obtain_dep ⟨p,px,op⟩ := t.closed.sop_l k 1 ax bx
  refine ⟨p,px,?_⟩
  intro G x u v y hu hv pair
  obtain ⟨_,xx,ux⟩ := hu.mem_l t.trans
  have vx := (hv.mem_l t.trans).2.2
  have yx := t.closed .opair u v u ux vx ux y (rd_opair_value_l k.1 pair)
  exact ra_tm_build_l t.trans t.closed px xx yx op ⟨u,v,hu,hv,pair⟩

theoremₛ comp_l (ax : M.mem a X) (bx : M.mem b X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x u y⦄, Ra_tm_d k X G a x u → Ra_tm_d k X G b u y → Ra_tm_d k X G p x y := by
  obtain_dep ⟨p,px,op⟩ := t.closed.sop_l k 2 ax bx
  exact ⟨p,px,fun _ _ u _ hu hy => ra_tm_build_l t.trans t.closed px (hu.mem_l t.trans).2.1
    (hy.mem_l t.trans).2.2 op ⟨u,hu,hy⟩⟩

theoremₛ call_l (ax : M.mem a X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x u y⦄, Ra_tm_d k X G a x u → M.mem y X → Rd_entry_d u y G →
      Ra_tm_d k X G p x y := by
  obtain_dep ⟨b,bx,op⟩ := t.closed.sop_l k 3 ax ax
  obtain_dep ⟨p,px,comp⟩ := t.comp_l k ax bx
  exact ⟨p,px,fun _ _ _ _ h yx uy =>
    comp h (ra_tm_build_l t.trans t.closed bx (h.mem_l t.trans).2.2 yx op uy)⟩

theoremₛ union_l (ax : M.mem a X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x u y⦄, Ra_tm_d k X G a x u → Rd_fun_d .union u u u y →
      Ra_tm_d k X G p x y := by
  obtain_dep ⟨b,bx,op⟩ := t.closed.sop_l k 4 ax ax
  obtain_dep ⟨p,px,comp⟩ := t.comp_l k ax bx
  refine ⟨p,px,?_⟩
  intro G x u y h un
  have ux := (h.mem_l t.trans).2.2
  exact comp h (ra_tm_build_l t.trans t.closed bx ux (t.closed .union u u u ux ux ux y un) op un)

/-- 在一个项前加固定标号。 -/
theoremₛ tag_l (n : Nat) (ax : M.mem a X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x u y⦄, Ra_tm_d k X G a x u → Ra_tag_d n X y u → Ra_tm_d k X G p x y := by
  obtain_dep ⟨z,zx,nz⟩ := t.closed.numeral_l k ax n
  obtain_dep ⟨c,cx,con⟩ := t.const_l k zx
  obtain_dep ⟨p,px,pair⟩ := t.pair_l k cx ax
  refine ⟨p,px,?_⟩
  rintro G x u y h ⟨z',_,nz',zu⟩
  obtain rfl := num_unique_l k.1 nz nz'
  exact pair (con (h.mem_l t.trans).2.1) h zu

/-- 将带标号的操作复合到已有项上。 -/
theoremₛ dispatch_l (n : Nat) (ax : M.mem a X) :
    ∃ p, M.mem p X ∧ ∀ ⦃G x u v y⦄, Ra_tm_d k X G a x u → Ra_tag_d n X v u →
      M.mem y X → Rd_entry_d v y G → Ra_tm_d k X G p x y := by
  obtain_dep ⟨b,bx,tag⟩ := t.tag_l k n ax
  obtain_dep ⟨p,px,call⟩ := t.call_l k bx
  exact ⟨p,px,fun _ _ _ _ _ h t => call (tag h t)⟩

end Ra_base_d
end YesMetaZFC.SetTheory.InnerModel
