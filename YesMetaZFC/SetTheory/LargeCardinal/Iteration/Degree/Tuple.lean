import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Row
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRefinement

/-! # 极限中理论输入和有限实参的共同后站
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y j f g P i x y a b A V z t h H q p u v w B : M.Domain}
variable {s T U G K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 把任意三个目标元素并入同一后站。先在目标配成一个三元组，
把整组取回，再由有界初等性在站内拆开。 -/
theoremₛ Ild_limit_d.triple_l (leg : Ild_leg_d H P i X A f)
    (ay : M.mem a Y) (py : M.mem p Y) (ty : M.mem T Y) :
    ∃ t U C g j b q V, Ild_leg_d H P t U C g ∧ It_map_d G i t j ∧
      Rd_entry_d b a g ∧ Rd_entry_d q p g ∧ Rd_entry_d V T g := by
  haveₛ⟨_,ob,ly⟩ := sys.level
  have cl := (ja_value_closed_l K ob ly).1
  haveₛ⟨u,uy,pT⟩ := cl.pair_l k py ty
  haveₛ⟨v,vy,av⟩ := cl.pair_l k ay uy
  haveₛ⟨t,U,C,g,j,w,later,edge,wv⟩ := sys.later leg v vy
  haveₛ⟨⟨_,_,lu⟩,_,_,_,_,su,sy,emb⟩ := sys.leg later
  have pull {s s' x y} (ss : Rd_entry_d s s' g) (pair : KPair_d M s' x y) :=
    (emb.s0_l I).kpair_preimage_l k su sy (ja_value_trans_l K lu) (ja_value_trans_l K ly) ss pair
  haveₛ⟨b,z,ba,zu,_⟩ := pull wv av
  haveₛ⟨q,V,qp,vt,_⟩ := pull zu pT
  exact ⟨t,U,C,g,j,b,q,V,later,edge,ba,qp,vt⟩

/-- 对任意有限元组，在后站同时取像。所取各值在极限中仍是原来的值。 -/
theoremₛ Ild_limit_d.arguments_l {l : Nat} {v w : Fin l → M.Domain}
    (start : Ild_leg_d H P i X A f) (later : Ild_leg_d H P t U C g) (edge : It_map_d G i t j)
    (val : ∀ h, Rd_entry_d (v h) (w h) f) :
    ∃ u : Fin l → M.Domain, (∀ h, Rd_entry_d (v h) (u h) j) ∧ ∀ h, Rd_entry_d (u h) (w h) g := by
  haveₛ⟨_,_,_,_,_,_,_,left⟩ := sys.leg start
  haveₛ⟨⟨_,_,_,_,_,_,step⟩,_⟩ := sys.link start later edge
  haveₛ⟨u,hit⟩ := ew_tuple_l fun h =>
    step.inject.1.2.2 _ (left.inject.1.input_mem_of_pairMember (val h))
  exact ⟨u,fun h => (hit h).2,fun h => sys.commutes_l Z start later edge (hit h).2 (val h)⟩

end YesMetaZFC.SetTheory.LargeCardinal
