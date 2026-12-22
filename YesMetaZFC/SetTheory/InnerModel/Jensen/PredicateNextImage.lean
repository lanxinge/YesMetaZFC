import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestImage

/-! # 最小选值和失败标记沿嵌入保持

前一级的测试可双向搬运。要保持新操作，只需在目标有最小成功者时找到
它的原像。最小成功者在像中就足够，其余成功者可以不在像中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A c R Y B d S j L P H T G F U : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
  (cl : Rd_closed_d X) (h : M.IsSetFunctionFromTo I H X X) (t : M.IsSetFunctionFromTo I T Y Y)
  (comm : Ra_comm_d j H T)
  (ord : ∀ ⦃x y u v⦄, Rd_entry_d x u j → Rd_entry_d y v j → (Rd_entry_d x y L ↔ Rd_entry_d u v P))
  (back : ∀ ⦃p q y⦄, Rd_entry_d p q j → M.mem y Y → Ra_win_d Y P T q y → ∃ x, Rd_entry_d x y j)
include sx sy f tx ty cl h t comm

include ord in
private theoremₛ next_back_l {a b y}
    (lift : ∀ ⦃p q y⦄, Rd_entry_d p q j → Ra_tag_d 1 Y b q → M.mem y Y → Ra_win_d Y P T q y →
      ∃ x, Rd_entry_d x y j) (ab : Rd_entry_d a b j) (yy : M.mem y Y)
    (hit : Ra_next_d Y P T b y) : ∃ x, Rd_entry_d x y j ∧ Ra_next_d X L H a x := by
  rcases hit with ⟨q,_,tag,qy⟩ | ⟨q,_,tag,win⟩
  · obtain_dep ⟨p,pq,src⟩ := f.tag_preimage_l k sx sy tx ty ab tag
    have px := f.inject.1.input_mem_of_pairMember pq
    obtain_dep ⟨x,_,px'⟩ := h.2.2 p px
    exact ⟨x,comm _ _ _ _ pq px' qy,.inl ⟨p,px,src,px'⟩⟩
  · obtain_dep ⟨p,pq,src⟩ := f.tag_preimage_l k sx sy tx ty ab tag
    obtain_dep ⟨x,xy⟩ := lift pq tag yy win
    have pos := (f.pos_l k sx sy tx ty cl h t comm pq xy).mpr win.1
    refine ⟨x,xy,.inr ⟨p,f.inject.1.input_mem_of_pairMember pq,src,pos,?_⟩⟩
    intro z zx zx' hz
    obtain_dep ⟨w,wy,zw⟩ := f.inject.1.2.2 z zx
    exact win.2 w wy ((ord zw xy).mp zx') ((f.pos_l k sx sy tx ty cl h t comm pq zw).mp hz)

private theoremₛ next_some_l (wo : M.IsSetCodedWellOrder I P Y) {a b x} (ab : Rd_entry_d a b j)
    (xx : M.mem x X) (hit : Ra_next_d X L H a x) : ∃ y, M.mem y Y ∧ Ra_next_d Y P T b y := by
  rcases hit with ⟨p,px,tag,_⟩ | ⟨p,px,tag,win⟩
  · obtain_dep ⟨q,qy,pq⟩ := f.inject.1.2.2 p px
    obtain_dep ⟨y,yy,v⟩ := t.2.2 q qy
    exact ⟨y,yy,.inl ⟨q,qy,f.tag_l k sx sy tx ty ab pq tag,v⟩⟩
  · obtain_dep ⟨q,qy,pq⟩ := f.inject.1.2.2 p px
    obtain_dep ⟨z,zy,xz⟩ := f.inject.1.2.2 x xx
    have pos := (f.pos_l k sx sy tx ty cl h t comm pq xz).mp win.1
    obtain_dep ⟨y,yy,w⟩ := (ra_win_iff_l Z wo).mpr ⟨z,zy,pos⟩
    exact ⟨y,yy,.inr ⟨q,qy,f.tag_l k sx sy tx ty ab pq tag,w⟩⟩

include ord in
/-- 给定一次调用，只需反拉它所询问的最小成功者。 -/
theoremₛ jump_at_l (wx : M.IsSetCodedWellOrder I L X) (wy : M.IsSetCodedWellOrder I P Y)
    (g : Ra_jump_d k X L H G) (s : Ra_jump_d k Y P T F)
    {a b u v} (ab : Rd_entry_d a b j) (au : Rd_entry_d a u G) (bv : Rd_entry_d b v F)
    (lift : ∀ ⦃p q y⦄, Rd_entry_d p q j → Ra_tag_d 1 Y b q → M.mem y Y → Ra_win_d Y P T q y →
      ∃ x, Rd_entry_d x y j) : Rd_entry_d u v j := by
  have one x y (xu : M.mem x u) (yu : M.mem y u) : x = y := by
    obtain ⟨xx,hx⟩ := (g.2 a u au x).mp xu
    obtain ⟨yx,hy⟩ := (g.2 a u au y).mp yu
    exact hx.unique_l k wx h xx yx hy
  have pull y (yv : M.mem y v) : ∃ x, M.mem x u ∧ Rd_entry_d x y j := by
    obtain ⟨yy,hit⟩ := (s.2 b v bv y).mp yv
    obtain_dep ⟨x,xy,src⟩ := f.next_back_l Z sx sy tx ty cl h t comm ord lift ab yy hit
    exact ⟨x,(g.2 a u au x).mpr ⟨f.inject.1.input_mem_of_pairMember xy,src⟩,xy⟩
  obtain_dep ⟨w,_,uw⟩ := f.inject.1.2.2 u (g.1.output_mem_of_pairMember au)
  have eq := Z.1.eq_of_same_members v w fun y => by
    rw [f.subsingleton_l k sx sy tx ty uw one y]
    refine ⟨pull y,?_⟩
    rintro ⟨x,xu,xy⟩
    obtain ⟨xx,hit⟩ := (g.2 a u au x).mp xu
    obtain_dep ⟨z,zy,hz⟩ := f.next_some_l Z sx sy tx ty cl h t comm wy ab xx hit
    have zv := (s.2 b v bv z).mpr ⟨zy,hz⟩
    obtain_dep ⟨x',xu',xz⟩ := pull z zv
    obtain rfl := one x x' xu xu'
    exact f.inject.1.1.2 _ _ _ xz xy ▸ zv
  exact eq.symm ▸ uw

include ord back in
theoremₛ jump_l (wx : M.IsSetCodedWellOrder I L X) (wy : M.IsSetCodedWellOrder I P Y)
    (g : Ra_jump_d k X L H G) (s : Ra_jump_d k Y P T F) : Ra_comm_d j G F := by
  intro a b u v ab au bv
  exact f.jump_at_l Z sx sy tx ty cl h t comm ord wx wy g s ab au bv
    fun _ _ _ pq _ => back pq

end YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d
