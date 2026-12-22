import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemLocalMap

/-! # 运算表闭集的像

把目标表的每一个运算拉回源表即可。不同的表允许给同一运算使用不同程序。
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
variable {n F G Q : M.Domain}

theoremₛ mclosed_on_l {C} (cl : Ra_mclosed_d X P n H) (im : Ev_image_d I f H J)
    (jc : M.MemberSubset J C) (pull : ∀ G, Rd_entry_d n G Q →
      ∃ F, Rd_entry_d n F P ∧ Fn0_d X X F ∧ Ra_link_d f C F G) :
    Ra_mclosed_d Y Q n J := by
  refine ⟨im.sub_l I m.inject.1,m.rud_image_l Z cl.1 cl.2.1 im,?_⟩
  intro G mg y yj b yb
  obtain_dep ⟨x,xu,xy⟩ := (im y).mp yj
  obtain_dep ⟨F,mf,fn,v⟩ := pull G mg
  obtain_dep ⟨a,_,xa⟩ := fn.2.1 x (cl.1 _ xu)
  exact (im b).mpr ⟨a,cl.2.2 F mf x xu a xa,v _ _ _ _ xy (jc y yj) xa yb⟩

theoremₛ mclosed_image_l (cl : Ra_mclosed_d X P n H) (im : Ev_image_d I f H J)
    (pull : ∀ G, Rd_entry_d n G Q → ∃ F, Rd_entry_d n F P ∧ Fn0_d X X F ∧ Ra_comm_d f F G) :
    Ra_mclosed_d Y Q n J :=
  m.mclosed_on_l Z cl im (C := J) (fun _ h => h) fun G ng => by
    obtain_dep ⟨F,nf,fn,comm⟩ := pull G ng
    exact ⟨F,nf,fn,comm.link_l⟩

/-- 大层中函数图本身有像时，限制到它的定义域就得到逐点交换。 -/
theoremₛ comm_l (tx : M.TransitiveSet X) (uv : Rd_entry_d U V f) (fg : Rd_entry_d F G f)
    (res : M.IsRestrictionOf I g f U) (fn : Fn0_d U U F) (gn : Fn0_d V V G) :
    Ra_comm_d g F G := by
  intro x y a b xy xa yb
  have au := (fn.bound_l xa).2
  obtain_dep ⟨v,_,av⟩ := m.inject.1.2.2 a (tx U (m.inject.1.input_mem_of_pairMember uv) a au)
  obtain_dep ⟨p,tag,pf⟩ := xa
  obtain_dep ⟨q,_,pq⟩ := m.inject.1.2.2 p (tx F (m.inject.1.input_mem_of_pairMember fg) p pf)
  have xx := ((res.2 x y).mp xy).2
  have rq := m.rud .opair xx av xx pq (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨r,r0⟩ := I.total y v
  have yv : Rd_entry_d y v G :=
    ⟨r,r0,rd_fun_unique_l Z.1 rq (rd_opair_value_l Z.1 r0) ▸ (m.member pq fg).mp pf⟩
  exact (res.2 a b).mpr ⟨au,(fn0_function_l k gn).1.2 _ _ _ yv yb ▸ av⟩

end Ra_fin_map_d
end YesMetaZFC.SetTheory.InnerModel
