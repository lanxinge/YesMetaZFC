import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestHullImage

/-! # 生成性沿闭壳的逆坍塌回拉 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A c R Y B d S j U s p q G F V W : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (fn : M.IsSetFunctionFromTo I G X X)
  (comm : Ra_comm_d j G F)
include sx sy f tx ty fn comm

/-- 像中的三个实参可同时回拉。基本运算在源闭集内求值，再由单值性识别目标值。 -/
theoremₛ Ra_tclosed_d.image_l (cl : Ra_tclosed_d X G V)
    (image : ∀ y, M.mem y W ↔ ∃ x, M.mem x V ∧ Rd_entry_d x y j) : Ra_tclosed_d Y F W := by
  have push x y (xv : M.mem x V) (xy : Rd_entry_d x y j) := (image y).mpr ⟨x,xv,xy⟩
  have pull x (xv : M.mem x V) := f.inject.1.2.2 x (cl.1 _ xv)
  refine ⟨fun y h => ?_,?_,?_⟩
  · obtain_dep ⟨_,_,xy⟩ := (image y).mp h
    exact f.inject.1.output_mem_of_pairMember xy
  · intro o a b c h₁ h₂ h₃ y val
    obtain_dep ⟨r,rv,ra⟩ := (image a).mp h₁
    obtain_dep ⟨s,sv,sb⟩ := (image b).mp h₂
    obtain_dep ⟨t,tv,tc⟩ := (image c).mp h₃
    obtain_dep ⟨x,xv,hx⟩ := cl.2.1.exists_l k o rv sv tv
    obtain_dep ⟨z,_,xz⟩ := pull x xv
    have hz := (f.rud_l I k sx sy tx ty o ra sb tc xz).mp hx
    exact rd_fun_unique_l Z.1 hz val ▸ push x z xv xz
  · intro a aw y ay
    obtain_dep ⟨r,rv,ra⟩ := (image a).mp aw
    obtain_dep ⟨x,_,rx⟩ := fn.2.2 r (cl.1 _ rv)
    exact push x y (cl.2.2 _ rv _ rx) (comm _ _ _ _ ra rx ay)

/-- 逆像中的闭集给出闭壳内的闭集，因而只能是整个坍塌层。 -/
theoremₛ Ra_thull_d.pull_l (cx : Rd_closed_d X)
    (bij : M.IsSetBijectionFromTo I j X U) (h : Ra_thull_d Y F s B q U)
    (fix : ∀ x, M.mem x s → Rd_entry_d x x j) (ab : Rd_entry_d A B j) (pq : Rd_entry_d p q j) :
    Ra_thull_d X G s A p X := by
  have ix {x y} (xy : Rd_entry_d x y j) := f.inject.1.input_mem_of_pairMember xy
  refine ⟨fun x xs => ix (fix x xs),ix ab,ix pq,ra_tclosed_self_l k cx fn,?_⟩
  intro V sv av pv cl
  obtainₛ W,read := ⟪y ∈ Y | ∃ x ∈ V, rd_entry0_sat_l(x,y,j)⟫
  have image y : M.mem y W ↔ ∃ x, M.mem x V ∧ Rd_entry_d x y j :=
    (read y).trans ⟨And.right,fun ⟨x,xv,xy⟩ => ⟨f.inject.1.output_mem_of_pairMember xy,x,xv,xy⟩⟩
  have cw := cl.image_l Z sx sy f tx ty fn comm image
  have uw := h.2.2.2.2 W (fun x xs => (image x).mpr ⟨x,sv x xs,fix x xs⟩)
    ((image B).mpr ⟨A,av,ab⟩) ((image q).mpr ⟨p,pv,pq⟩) cw
  intro x xx
  obtain_dep ⟨y,yu,xy⟩ := bij.1.1.2.2 x xx
  obtain_dep ⟨z,zv,zy⟩ := (image y).mp (uw _ yu)
  exact f.inject.2 z x y zy xy ▸ zv

omit fn in
/-- 对任意目标闭集取逆像。用于把整层的逐点像放进目标小壳。 -/
theoremₛ Ra_tclosed_d.preimage_l (cx : Rd_closed_d X) (ff : M.IsSetFunctionFromTo I F Y Y)
    (cl : Ra_tclosed_d Y F W) (pre : ∀ x, M.mem x V ↔ ∃ y, M.mem y W ∧ Rd_entry_d x y j) :
    Ra_tclosed_d X G V := by
  have sub : M.MemberSubset V X := by
    intro x xv
    obtain_dep ⟨_,_,xy⟩ := (pre x).mp xv
    exact f.inject.1.input_mem_of_pairMember xy
  refine ⟨sub,?_,?_⟩
  · intro o a b c av bv cv x hx
    obtain_dep ⟨r,rw,ar⟩ := (pre a).mp av
    obtain_dep ⟨s,sw,bs⟩ := (pre b).mp bv
    obtain_dep ⟨t,tw,ct⟩ := (pre c).mp cv
    obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (cx o a b c (sub _ av) (sub _ bv) (sub _ cv) x hx)
    exact (pre x).mpr ⟨y,cl.2.1 o r s t rw sw tw y ((f.rud_l I k sx sy tx ty o ar bs ct xy).mp hx),xy⟩
  · intro a av x ax
    obtain_dep ⟨r,rw,ar⟩ := (pre a).mp av
    obtain_dep ⟨y,_,ry⟩ := ff.2.2 r (cl.1 _ rw)
    exact (pre x).mpr ⟨y,cl.2.2 r rw y ry,comm a r x y ar ax ry⟩

end YesMetaZFC.SetTheory.InnerModel
