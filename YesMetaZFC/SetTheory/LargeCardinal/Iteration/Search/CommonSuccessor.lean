import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonHereditary
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionLevel

/-! # 稳定点之上的实际后继层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d f g P i x a δ A V h H α β μ C Q T : M.Domain}
variable {U W G θ O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc
variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include cof common
variable (sv : Itv_stable_d ω T O G R δ d V)
include ord sv
local_alias "kp" => ZF.models_kpi_l Z

/-- 在任意更高稳定站中取 d 的内部后继。其 Jensen 层恰好由原站中
遗传大小不超过 d 的对象构成，且整层也属于共同载体。 -/
theoremₛ Itv_stable_d.successor_l :
    ∃ θ H, Ek_level_d ω C d θ H ∧ (∃ A, InnerModel.Ja_value_d A θ H) ∧
      (∃ ne, (rt_model_l H ne).Models ZFCMinus) ∧ ∀ x, M.mem x H ↔ Ra_hered_d d V x := by
  haveₛ⟨μ,W,dm,sw⟩ := cof _ sv.1
  haveₛ⟨A,a,oa,lw,aw⟩ := sw.2.1.level_l CM tree models root lim lx acc
  haveₛ⟨_,_,src⟩ := sw.source_l CM tree models
  haveₛ⟨_,cd,_⟩ := sv.raise_l CM tree models sw dm
  have cm := sw.2.2.2.1
  have ld := cd.limit_l Z tree.omega oa lw sv.2.2.1
  haveₛ⟨θ,dt,tm,ct,num⟩ := ja_internal_next_l Z oa lw ld.1 cd.1 cm.2.1 cm.1 (cm.2.2 _ dm)
  haveₛ⟨ta,lt,H,lh,ht,small,cut⟩ := ct.successor_level_l Z tree.omega ld oa lw dt num aw
  have hw := ja_value_mem_l kp ta lh lw
  haveₛ⟨e,ew,inj⟩ := ja_level_number_l Z tree.omega lt.1 lh lt ht oa lw hw
  have code : M.IsSetInjectionFromTo I e H μ := ⟨inj.1.mono_target_l I tm,inj.2⟩
  have lm := cm.limit_l Z tree.omega oa lw sw.2.2.1
  have hc := (common _).mpr ⟨μ,W,sw,src.hered_l Z lm hw (ja_value_trans_l kp lh) ew code hw (fun _ h => h)⟩
  have eq x : M.mem x H ↔ Ra_hered_d d V x := by
    refine (cut.hereditary_l Z tree.omega ld lt lh ht dt small (x := x)).trans ?_
    refine Iff.trans ?_ (sv.hered_l CM tree models root lim lx acc sw dm).symm
    exact ⟨fun ⟨U,uw,tr,xu,g,gw,idx⟩ => ⟨U,uw,tr,xu,g,gw,(co_inj0_iff_l k).mpr idx⟩,
      fun ⟨U,uw,tr,xu,g,gw,idx⟩ => ⟨U,uw,tr,xu,g,gw,(co_inj0_iff_l k).mp idx⟩⟩
  have hsub := common.transitive_l H hc
  have dh := ((ht _).mp dt).1
  have ne : Nonempty {x // M.mem x H} := ⟨⟨d,dh⟩⟩
  have read := cut.agree_l Z tree.omega lt lh ht dt small
  refine ⟨θ,H,⟨sv.2.2.1,sv.card_l CM tree models root lim lx acc ord cof common,dt,
    sw.lower_card_l CM tree models root lim lx acc ord cof common ct tm,lt,
    ja_value_trans_l kp lh,(ja_value_closed_l kp lt.1 lh).1,ht,hc,small,
    ⟨dh,hsub,read.small,?_⟩,?_⟩,⟨A,lh⟩,⟨ne,cut.model_l Z tree.omega ld lt lh ht dt small hw ne⟩,eq⟩
  · intro x xc xd
    exact read.power _ (sw.set_l CM tree models root lim lx acc ord cof common xc
      (fun _ h => cm.2.1.transitive _ dm _ (xd _ h))) xd
  intro x
  refine ⟨fun xh => ?_,fun h => (eq x).mpr (sv.hereditary_l CM tree models root lim lx acc ord cof common h)⟩
  haveₛ⟨U,f,uh,tr,xu,fh,idx⟩ := ja_container_l Z tree.omega lt lh ht dt small xh
  exact ⟨U,hsub _ uh,tr,xu,f,hsub _ fh,(co_inj0_iff_l k).mpr idx⟩

end YesMetaZFC.SetTheory.LargeCardinal
