import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFixed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorClosure
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage

/-! # 截短支撑保持生成元和自然长度
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' f g i x a b A n t h u v w α χ U h' : M.Domain}
variable {K t' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (cut : Eg_cut_d k ω X Y j d χ U i f)
include Z cut

/-- 因子固定支撑与指定值的像时，可以在短商和全商之间直接换读求值。 -/
theoremₛ Eg_cut_d.value_l (gx : M.mem g X) (aa : Rd_entry_d a a f) (uv : Rd_entry_d u v f) :
    Ee_value_d i a g u ↔ Ee_value_d j a g v := by
  haveₛ⟨h,hu,gh⟩ := cut.first.inject.1.2.2 _ gx
  haveₛ⟨t,_,ht⟩ := cut.next.inject.1.2.2 _ hu
  have gt := (cut.comp.value_l (fn0_of_function_l k cut.first.inject.1)
    (fn0_of_function_l k cut.next.inject.1) gh).mpr ht
  have read : Rd_entry_d a u h ↔ Rd_entry_d a v t := by
    transferₛ via cut.next.delta using [aa,uv,ht,rd_entry0_delta_l] reading rd_entry0_sat_l
  constructor
  · rintro ⟨h',gh',yes⟩
    obtain rfl := cut.first.inject.1.1.2 _ _ _ gh gh'
    exact ⟨t,gt,read.mp yes⟩
  rintro ⟨t',gt',yes⟩
  obtain rfl := (fn0_function_l k cut.comp.1).1.2 _ _ _ gt gt'
  exact ⟨h,gh,read.mpr yes⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (map : Ra_delta_map_d k X Y j) (ty : M.TransitiveSet Y)
    (crit : Wd_crit_d I X j d d') (oc : M.IsOrdinal χ) (cd : M.MemberSubset χ d')
include hw oa lx map ty crit oc cd

/-- 一个坐标能否由严格更小的坐标生成，不受其后的支撑改变。 -/
theoremₛ Eg_cut_d.generator_l (tc : M.mem t χ) :
    Eg_generator_d ω X i d t ↔ Eg_generator_d ω X j d t := by
  have src := ja_generated_source_l Z hw oa lx crit.source
  have fix := cut.fixed_l Z hw src map ty crit cd oc (fun _ h _ => h)
  haveₛ⟨_,_,_,_,⟨_,ou,lu⟩,_⟩ := cut.first.passive_l Z hw oa lx cut.target cut.cofinal ⟨d,crit.source⟩
  have tu := cut.next.inject.1.input_mem_of_pairMember (fix t tc)
  apply not_congr
  refine exists_congr fun n => and_congr_right fun nw => exists_congr fun a =>
    and_congr_right fun inj => exists_congr fun g => and_congr_right fun gx => and_congr Iff.rfl ?_
  have aa := cut.next.fixed_tuple_l Z hw cut.target (ja_value_closed_l K ou lu).1 tu fix nw
    (inj.1.mono_target_l (oc.transitive _ tc))
  exact cut.value_l Z gx aa (fix t tc)

theoremₛ Eg_cut_d.natural_l :
    Eg_natural_d ω X i d b χ w ↔ Eg_natural_d ω X j d b χ w := by
  refine forall_congr' fun x => iff_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact exists_congr fun t => and_congr_right fun tc =>
    and_congr (cut.generator_l Z hw oa lx map ty crit oc cd tc) Iff.rfl

end YesMetaZFC.SetTheory.LargeCardinal
