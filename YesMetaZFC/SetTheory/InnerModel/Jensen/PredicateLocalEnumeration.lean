import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberClub
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEarlySubsets
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetAgreement

/-! # 局部后继以下的传递容器

每个元素位于较早的一整层。该层的序数高度仍在旧层中，
先按高度给它编号，再与该高度到 κ 的单射复合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

include Z in
/-- 在极限宏层内，包含给定参数的较早层可由严格较小的序数编号。 -/
theoremₛ ja_earlier_number_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal a)
    (lx : Ja_value_d A a X) (ht : Ra_height_d θ X) (xx : M.mem x X) :
    ∃ T r g, M.mem T X ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.mem r θ ∧
      M.mem g X ∧ M.IsSetInjectionFromTo I g T r := by
  obtain_dep ⟨b,bt,T,lt,xt⟩ := (ja_limit_l K lim lx x).mp xx
  have ob := lim.1.mem bt
  have tx := ja_value_mem_l K bt lt lx
  obtain_dep ⟨r,rx,part⟩ := ja_ordinal_part_l Z lim.1 lx tx
  have tr := ja_value_trans_l K lt
  have lr := Ra_height_d.nonempty_limit_l Z ob lt (show Ra_height_d r T from part) xt
  have rt := (ht r).mpr ⟨rx,lr.1⟩
  obtain_dep ⟨g,gx,code⟩ := ja_level_number_l Z hw ob lt lr part lim.1 lx tx
  exact ⟨T,r,g,tx,tr,xt,rt,gx,code⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X)
include Z hw lim lx ht kt small

/-- 不要求 θ 在外部是基数。 -/
theoremₛ ja_container_l (xx : M.mem x X) :
    ∃ T f, M.mem T X ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.mem f X ∧
      M.IsSetInjectionFromTo I f T κ := by
  obtain_dep ⟨T,r,g,tx,tr,xt,rt,gx,code⟩ := ja_earlier_number_l Z hw lim lx ht xx
  have rx := ((ht r).mp rt).1
  obtain_dep ⟨h,hx,inj⟩ := small r rt
  balance via [ja_comp_inj_l Z lim.1 lx tx rx ((ht κ).mp kt).1 gx hx code ((co_inj0_iff_l k).mp inj)]

theoremₛ ja_enumerable_l : Ra_enumerable_d κ X := by
  intro x xx
  obtain_dep ⟨T,f,tx,tr,xt,fx,inj⟩ := ja_container_l Z hw lim lx ht kt small xx
  obtain_dep ⟨g,gx,fn,onto,_⟩ := ja_retract_l Z lim.1 lx ((ht κ).mp kt).1 tx ⟨x,xt⟩ fx inj
  exact ⟨T,g,tx,tr,xt,gx,fn0_of_function_l k fn,fun y yt => (onto y yt).imp fun _ h => h.2⟩

theoremₛ Ra_power_cut_d.agree_l (s : Ra_power_cut_d A θ X κ c U) : Ra_agree_d κ X U :=
  ⟨((ht κ).mp kt).1,ja_value_mono_l K s.above lx s.level,
    ja_enumerable_l Z hw lim lx ht kt small,s.old⟩

end YesMetaZFC.SetTheory.InnerModel
