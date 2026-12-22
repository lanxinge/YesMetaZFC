import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWeakMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProgramMatch

/-! # 弱闭集在相对层嵌入下的原像

源端取已有的运算值，再把它送向目标。这里不要求目标闭集包含在像中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X A L Y B P a b α β U V D E H J f g x y u v : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_fin_map_d
variable (m : Ra_fin_map_d k X A Y B f)
include m

theoremₛ weak_preimage_l (s : Ra_ordered_d A X L) (t : Ra_ordered_d B Y P)
    (cl : Ra_weak_step_d B Y P J J)
    (pre : ∀ x, M.mem x H ↔ ∃ y, M.mem y J ∧ Rd_entry_d x y f) : Ra_weak_step_d A X L H H := by
  have rud : Rd_closed_d J := fun r x y z xh yh zh a op => cl.2.1 a ⟨r,x,y,z,xh,yh,zh,op⟩
  refine ⟨fun _ h => h,?_,?_⟩
  · rintro a ⟨r,x,y,z,xh,yh,zh,op⟩
    exact m.rud_preimage_l Z (s.closed_l Z).1 rud pre r x y z xh yh zh a op
  intro x xh a val
  obtain_dep ⟨y,yj,xy⟩ := (pre x).mp xh
  have ax : M.mem a X := by
    rcases val with cut | pick | box
    · exact (s.closed_l Z).2 x (m.inject.1.input_mem_of_pairMember xy) a cut
    · exact pick.1
    · exact box.1
  obtain_dep ⟨b,_,ab⟩ := m.inject.1.2.2 a ax
  refine (pre a).mpr ⟨b,cl.2.2 y yj b ?_,ab⟩
  exact val.imp (m.cut xy ab) (Or.imp (m.pick_l Z s t xy ab) (m.box_l Z s t xy ab))

end Ra_fin_map_d
end YesMetaZFC.SetTheory.InnerModel
