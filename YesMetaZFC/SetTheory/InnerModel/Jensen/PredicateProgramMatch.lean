import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredMatch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProgramMap

/-! # 两级程序表的比较与闭集的双向传递

目标行上每一次调用都能沿图反拉，就可把闭集推过去。
沿图取原像则用另一方向的运算对应。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω θ D X V P Y W Q j n H C E U i m r F G T A B R : M.Domain}

structure Ra_match_d (j n H C P Q : M.Domain) : Prop where
  push : ∀ ⦃m F⦄, Rd_entry_d m F P → (M.mem m n ∨ m = n) →
    ∃ G, Rd_entry_d m G Q ∧ Ra_sync_d j n H C m F G
  pull : ∀ ⦃m G⦄, Rd_entry_d m G Q → (M.mem m n ∨ m = n) →
    ∃ F, Rd_entry_d m F P ∧ Ra_sync_d j n H C m F G

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_fin_map_d
variable (f : Ra_fin_map_d k X A Y B j) {J : M.Domain}
include f

theoremₛ rud_preimage_l (cx : Rd_closed_d X) (cl : Rd_closed_d J)
    (pre : ∀ x, M.mem x U ↔ ∃ y, M.mem y J ∧ Rd_entry_d x y j) : Rd_closed_d U := by
  intro o a b c au bu cu z val
  obtain_dep ⟨x,xj,ax⟩ := (pre a).mp au
  obtain_dep ⟨y,yj,by'⟩ := (pre b).mp bu
  obtain_dep ⟨v,vj,cv⟩ := (pre c).mp cu
  have src {x y} (xy : Rd_entry_d x y j) := f.inject.1.input_mem_of_pairMember xy
  obtain_dep ⟨w,_,zw⟩ := f.inject.1.2.2 z (cx o a b c (src ax) (src by') (src cv) z val)
  exact (pre z).mpr ⟨w,cl o x y v xj yj vj w (f.rud o ax by' cv zw val),zw⟩

theoremₛ mclosed_preimage_l (cx : Rd_closed_d X) (cl : Ra_mclosed_d Y Q m J)
    (pre : ∀ x, M.mem x U ↔ ∃ y, M.mem y J ∧ Rd_entry_d x y j) (jc : M.MemberSubset J C)
    (push : ∀ F, Rd_entry_d m F P → ∃ G, Rd_entry_d m G Q ∧ Fn0_d Y Y G ∧ Ra_link_d j C F G) :
    Ra_mclosed_d X P m U := by
  refine ⟨fun x xu => ((pre x).mp xu).elim fun _ h => f.inject.1.input_mem_of_pairMember h.2,
    f.rud_preimage_l Z cx cl.2.1 pre,?_⟩
  intro F mf x xu a xa
  obtain_dep ⟨y,yj,xy⟩ := (pre x).mp xu
  obtain_dep ⟨G,mg,gn,v⟩ := push F mf
  obtain_dep ⟨b,_,yb⟩ := gn.2.1 y (cl.1 y yj)
  exact (pre a).mpr ⟨b,cl.2.2 G mg y yj b yb,v _ _ _ _ xy (jc y yj) xa yb⟩

end Ra_fin_map_d
end YesMetaZFC.SetTheory.InnerModel
