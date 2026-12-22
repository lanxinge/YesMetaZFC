import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration

/-! # 小集的子集由序数子集确定
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ Y X : M.Domain} (k : M.Models KP)

/-- 每个元素都有可在层内由 κ 枚举的传递容器。 -/
def Ra_enumerable_d (κ Y : M.Domain) : Prop :=
  ∀ x, M.mem x Y → ∃ T f, M.mem T Y ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.mem f Y ∧
    Fn0_d κ T f ∧ ∀ y, M.mem y T → ∃ i, Rd_entry_d i y f

structure Ra_agree_d (κ Y X : M.Domain) : Prop where
  index : M.mem κ Y
  sub : M.MemberSubset Y X
  small : Ra_enumerable_d κ Y
  power : ∀ R, M.mem R X → M.MemberSubset R κ → M.mem R Y

include k in
/-- 拉回到 κ 上再沿原枚举推出。逆像是各纤维的并，正像是受限图的值域。
    只用两侧的有限基闭性，不要求任一侧实现分离模式。 -/
theoremₛ Ra_agree_d.subset_l (cy : Rd_closed_d Y) (cx : Rd_closed_d X) (h : Ra_agree_d κ Y X)
    {B R} (by' : M.mem B Y) (rx : M.mem R X) (rb : M.MemberSubset R B) :
    M.mem R Y := by
  obtain_dep ⟨T,f,ty,tr,bt,fy,fn,onto⟩ := h.small B by'
  have fx := h.sub f fy
  obtain_dep ⟨A,ax,fibers⟩ := cx.exists_l k .fibers fx rx fx
  obtain_dep ⟨S,sx,all'⟩ := cx.exists_l k .union ax ax ax
  have pre i : M.mem i S ↔ ∃ x, M.mem x R ∧ Rd_entry_d i x f := by
    apply (all' i).trans
    constructor
    · rintro ⟨P,pa,ip⟩
      obtain_dep ⟨x,xr,fib⟩ := (fibers P).mp pa
      exact ⟨x,xr,(fib i).mp ip⟩
    · rintro ⟨x,xr,ix⟩
      obtain_dep ⟨P,fib⟩ := rd_fun_exists_l k .fiber f x f
      exact ⟨P,(fibers P).mpr ⟨x,xr,fib⟩,(fib i).mpr ix⟩
  have sy := h.power S sx fun i si => by
    chaseₛ
  obtain_dep ⟨P,py,prod⟩ := cy.exists_l k .prod sy ty sy
  obtain_dep ⟨L,ly,left⟩ := cy.exists_l k .diff fy py fy
  obtain_dep ⟨G,gy,cut⟩ := cy.exists_l k .diff fy ly fy
  obtain_dep ⟨E,ey,ran⟩ := cy.exists_l k .range gy gy gy
  have eq : E = R := by
    apply k.1.eq_of_same_members
    intro x
    apply (ran x).trans
    constructor
    · rintro ⟨i,p,ix,pg⟩
      obtain ⟨pf,out⟩ := (cut p).mp pg
      have pp := Classical.byContradiction fun bad => out ((left p).mpr ⟨pf,bad⟩)
      obtain_dep ⟨j,y,js,_,jy⟩ := (prod p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ix jy
      obtain_dep ⟨z,zr,iz⟩ := (pre i).mp js
      exact (fn0_function_l k fn).1.2 i z x iz ⟨p,ix,pf⟩ ▸ zr
    · intro xr
      have xt := tr B bt x (rb x xr)
      obtain_dep ⟨i,p,ix,pf⟩ := onto x xt
      have si := (pre i).mpr ⟨x,xr,p,ix,pf⟩
      exact ⟨i,p,ix,(cut p).mpr ⟨pf,fun pl => ((left p).mp pl).2 ((prod p).mpr ⟨i,x,si,xt,ix⟩)⟩⟩
  exact eq ▸ ey

end YesMetaZFC.SetTheory.InnerModel
