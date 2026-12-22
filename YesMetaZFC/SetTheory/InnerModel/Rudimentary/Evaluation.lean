import YesMetaZFC.SetTheory.InnerModel.Separation.Tuple
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 有限基闭集中的坐标和求值

无须传递性。取单对关系的值域和纤维能读出两个坐标。
将函数交上单行矩形后，值域恰为单点集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Rd_closed_d
open Definitional.Project
universe u
variable {M : Structure.{u}} {H p x y f : M.Domain} (k : M.Models KP) (cl : Rd_closed_d H)
include cl

theoremₛ of_singleton_l {S} (sh : M.mem S H) (s : M.IsSingletonOf S x) : M.mem x H :=
  cl .union S S S sh sh sh x fun _ =>
    ⟨fun h => ⟨x,(s x).mpr rfl,h⟩,fun ⟨u,us,zu⟩ => (s u).mp us ▸ zu⟩

include k

theoremₛ unpair_l (ph : M.mem p H) (tag : KPair_d M p x y) : M.mem x H ∧ M.mem y H := by
  obtain_dep ⟨R,rh,r⟩ := cl.exists_l k .pair ph ph ph
  have edge u v : Rd_entry_d u v R ↔ u = x ∧ v = y := by
    constructor
    · rintro ⟨q,t,qr⟩
      have eq : q = p := ((r q).mp qr).elim id id
      exact kpair_injective_l M (eq ▸ t) tag
    · rintro ⟨rfl,rfl⟩
      exact ⟨p,tag,(r p).mpr (.inl rfl)⟩
  obtain_dep ⟨B,bh,b⟩ := cl.exists_l k .range rh rh rh
  have sy : M.IsSingletonOf B y := fun v => (b v).trans
    ⟨fun ⟨u,h⟩ => ((edge u v).mp h).2,fun e => ⟨x,(edge x v).mpr ⟨rfl,e⟩⟩⟩
  have yh := cl.of_singleton_l bh sy
  obtain_dep ⟨A,ah,a⟩ := cl.exists_l k .fiber rh yh rh
  have sx : M.IsSingletonOf A x := fun u => (a u).trans ((edge u y).trans (and_iff_left rfl))
  exact ⟨cl.of_singleton_l ah sx,yh⟩

theoremₛ value_l (fh : M.mem f H) (xh : M.mem x H)
    (fn : M.IsSetFunction (kp_pair_l k) f) (xy : Rd_entry_d x y f) : M.mem y H := by
  obtain_dep ⟨D,dh,d⟩ := cl.exists_l k .pair xh xh xh
  obtain_dep ⟨E,eh,e⟩ := cl.exists_l k .range fh fh fh
  obtain_dep ⟨T,th,t⟩ := cl.exists_l k .prod dh eh dh
  obtain_dep ⟨U,uh,u⟩ := cl.exists_l k .diff fh th fh
  obtain_dep ⟨R,rh,r⟩ := cl.exists_l k .diff fh uh fh
  obtain_dep ⟨B,bh,b⟩ := cl.exists_l k .range rh rh rh
  have one : M.IsSingletonOf B y := by
    intro v
    refine (b v).trans ⟨?_,?_⟩
    · rintro ⟨a,p,tag,pr⟩
      obtain ⟨pf,pu⟩ := (r p).mp pr
      have pt := Classical.byContradiction fun h => pu ((u p).mpr ⟨pf,h⟩)
      obtain_dep ⟨c,_,cd,_,pair⟩ := (t p).mp pt
      have ax := (kpair_injective_l M tag pair).1.trans (((d c).mp cd).elim id id)
      exact fn.2 x v y ⟨p,ax ▸ tag,pf⟩ xy
    · rintro rfl
      obtain_dep ⟨p,tag,pf⟩ := xy
      have pt := (t p).mpr ⟨x,v,(d x).mpr (.inl rfl),(e v).mpr ⟨x,p,tag,pf⟩,tag⟩
      exact ⟨x,p,tag,(r p).mpr ⟨pf,fun h => ((u p).mp h).2 pt⟩⟩
  exact cl.of_singleton_l bh one

end YesMetaZFC.SetTheory.InnerModel.Rd_closed_d
