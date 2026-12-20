import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderDefinition

/-! # 从一层测试构造下一层的选值操作

给定这一层的统一求值图 H，p 在 x 上通过测试当且仅当返回值非空。
新操作接受两类输入。⟨0,q⟩ 读取 H(q)，⟨1,p⟩ 搜寻使 p 通过的最小 x。
两类均沿用单点集与空集的回答约定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X H L G p q x y z : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_pos_d / ra_pos_m (X H p x) in M using e :=
  ⟪∃ q ∈ X, ∃ y ∈ X, kpair0_sat_l(q,p,x) ∧ rd_entry0_sat_l(q,y,H) ∧ ∃ z ∈ X, z ∈ y⟫

variable (e : Extensional M) in
set_predicate Ra_win_d / ra_win_m (X L H p x) in M using e :=
  ⟪Ra_pos_d(X,H,p,x) ∧ ∀ y ∈ X, rd_entry0_sat_l(y,x,L) → ¬ Ra_pos_d(X,H,p,y)⟫

variable (e : Extensional M) in
set_predicate Ra_next_d / ra_next_m (X L H q x) in M using e :=
  ⟪(∃ p ∈ X, Ra_tag_d[0] (X,q,p) ∧ rd_entry0_sat_l(p,x,H)) ∨
    (∃ p ∈ X, Ra_tag_d[1] (X,q,p) ∧ Ra_win_d(X,L,H,p,x))⟫

variable (k : M.Models KP) in
set_predicate Ra_jump_d / ra_jump_m (X L H G) in M using k.1,(kp_pair_l k) :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(G,X,X) ∧
    ∀ q y, rd_entry0_sat_l(q,y,G) → ∀ x, x ∈ y ↔ x ∈ X ∧ Ra_next_d(X,L,H,q,x)⟫

variable {k : M.Models KP}

theoremₛ Ra_jump_d.eval_l (h : Ra_jump_d k X L H G) (px : M.mem p X)
    (tag : Ra_tag_d 0 X q p) (qy : Rd_entry_d q y G) : Ra_answer_d X y (fun x => Rd_entry_d p x H) := by
  intro x
  refine (h.2 q y qy x).trans (and_congr_right fun _ => ⟨?_,fun e => .inl ⟨p,px,tag,e⟩⟩)
  rintro (⟨_,_,t,e⟩ | ⟨_,_,t,_⟩)
  · exact (tag.unique_l k t).2.symm ▸ e
  · cases (tag.unique_l k t).1

theoremₛ Ra_jump_d.choose_l (h : Ra_jump_d k X L H G) (px : M.mem p X)
    (tag : Ra_tag_d 1 X q p) (qy : Rd_entry_d q y G) : Ra_answer_d X y (Ra_win_d X L H p) := by
  intro x
  refine (h.2 q y qy x).trans (and_congr_right fun _ => ⟨?_,fun e => .inr ⟨p,px,tag,e⟩⟩)
  rintro (⟨_,_,t,_⟩ | ⟨_,_,t,e⟩)
  · cases (tag.unique_l k t).1
  · exact (tag.unique_l k t).2.symm ▸ e

theoremₛ Ra_win_d.unique_l (k : M.Models KP) (wo : M.IsSetCodedWellOrder (kp_pair_l k) L X)
    (xx : M.mem x X) (yx : M.mem y X) (a : Ra_win_d X L H p x) (b : Ra_win_d X L H p y) : x = y := by
  rcases (wo.linear.2.2 x xx y yx).imp_left (k.1.eq_of_same_members x y) with eq | lt | gt
  · exact eq
  · exact (b.2 x xx lt a.1).elim
  · exact (a.2 y yx gt b.1).elim

theoremₛ Ra_next_d.unique_l (k : M.Models KP) (wo : M.IsSetCodedWellOrder (kp_pair_l k) L X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) H X X) (xx : M.mem x X) (yx : M.mem y X)
    (a : Ra_next_d X L H q x) (b : Ra_next_d X L H q y) : x = y := by
  rcases a with ⟨p,_,s,e⟩ | ⟨p,_,s,e⟩ <;> rcases b with ⟨r,_,t,f⟩ | ⟨r,_,t,f⟩
  · obtain rfl := (s.unique_l k t).2
    exact fn.1.2 _ x y e f
  · cases (s.unique_l k t).1
  · cases (s.unique_l k t).1
  · obtain rfl := (s.unique_l k t).2
    exact e.unique_l k wo xx yx f

variable (Z : M.Models ZF)
local_alias "l" => ZF.modelsKP Z
local_alias "I" => kp_pair_l l

theoremₛ ra_win_iff_l (wo : M.IsSetCodedWellOrder I L X) :
    (∃ x, M.mem x X ∧ Ra_win_d X L H p x) ↔ ∃ x, M.mem x X ∧ Ra_pos_d X H p x := by
  refine ⟨fun ⟨x,xx,h⟩ => ⟨x,xx,h.1⟩,?_⟩
  rintro ⟨x,xx,yes⟩
  obtainₛ D,read := ⟪y ∈ X | Ra_pos_d(X,H,p,y)⟫
  obtain_dep ⟨y,yd,min⟩ := wo.least D (fun t h => ((read t).mp h).1) ⟨x,(read x).mpr ⟨xx,yes⟩⟩
  obtain ⟨yx,py⟩ := (read y).mp yd
  refine ⟨y,yx,py,fun z zx zy pz => ?_⟩
  rcases (min z ((read z).mpr ⟨zx,pz⟩)).imp_left (Z.1.eq_of_same_members y z) with rfl | yz
  · exact wo.linear.2.1.1 y yx zy
  · exact wo.linear.2.1.1 y yx (wo.linear.2.1.2 y yx z zx y yx yz zy)

/-- 失败恰好表示底层测试没有任何成功输入。 -/
theoremₛ Ra_jump_d.fails_l (wo : M.IsSetCodedWellOrder I L X) (h : Ra_jump_d l X L H G)
    (px : M.mem p X) (tag : Ra_tag_d 1 X q p) (qy : Rd_entry_d q y G) :
    (∀ z, ¬ M.mem z y) ↔ ¬ ∃ z, M.mem z X ∧ Ra_pos_d X H p z :=
  (h.choose_l px tag qy).fail_l.trans (not_congr (ra_win_iff_l Z wo))

end YesMetaZFC.SetTheory.InnerModel
