import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopParameter
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerParameters
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopRow

/-! # 指定标准参数包在末行取像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g P b A n h H D F q p β m E B : M.Domain}
variable {J L Q U G ξ ρ σ τ ν θ h' p' q' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 有序对按两项取像，故标准参数与低级常量可以分别处理。 -/
theoremₛ Eu_action_d.pair_image_l (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j)
    (key : KPair_d M q p h) : ∃ q', M.mem q' Y ∧ Rd_entry_d q q' j ∧ KPair_d M q' p' h' := by
  have map := act.bounded_l Z
  have fn := map.inject.1
  have px := fn.input_mem_of_pairMember pp
  have hx := fn.input_mem_of_pairMember hh
  have qx := act.quot.source.amenable.1 .opair p h p px hx px q (rd_opair_value_l Z.1 key)
  haveₛ⟨q',qy,qq⟩ := fn.2.2 _ qx
  refine ⟨q',qy,qq,?_⟩
  transferₛ from key via map.delta using [qq,pp,hh,kpair0_delta_l] reading kpair0_sat_l

section
variable (one : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include one
omit act in
/-- 一级作用的标准参数与整表见证。只要求高位参数合法、坚实，
并由该参数包单值生成源。无需预设目标的投射或标准参数。 -/
theoremₛ Eu_action_d.first_standard_l (zero : Num_d 0 n)
    (top : Ru_top_d k ω c X θ d n A ρ .one) (ht : Ra_height_d β Y)
    (dst : Rth_level_d k ω b Y β n E τ)
    (hp : Rp_param_d k ω θ ρ p) (solid : Rp_solid_d A p h)
    (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j)
    (key : KPair_d M q p h) (gen : Rp_gen_d ω ρ one.quot.source.model .one q) :
    Ra_image_union_d j ρ τ ∧ Rp_std_d k ω β E τ p' h' ∧ Rp_solid_d E p' h' := by
  haveₛ⟨q',qy,qq,tag⟩ := one.pair_image_l Z pp hh key
  haveₛ⟨ν,_,img,_⟩ := one.sup_l Z top
  have names := one.first_names_l Z top img qq gen
  have keep := one.quot.preserve_zero_l Z ht top.height top.prior.row (dst.zero_l zero)
  haveₛ⟨eq,std,sld⟩ := one.standard_l Z top ht dst keep img (g := .one) trivial
    (dst.zero_l zero) hp solid pp hh tag qy names
  exact ⟨eq ▸ img,std,sld⟩
end

section
variable (high : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include high
omit act in
/-- 前一级能命名合法输入，末行由所给参数包在本级单值生成，
便可将生成式与支撑程序复合。结论同时包含投射、标准参数和全部高位见证。 -/
theoremₛ Eu_action_d.high_standard_l (succ : M.SuccessorOf n m)
    (top : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ)) (ht : Ra_height_d β Y)
    (dst : Rth_level_d k ω b Y β n E τ)
    (hp : Rp_param_d k ω θ ρ p) (solid : Rp_solid_d A p h)
    (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j)
    (key : KPair_d M q p h) (named : Eu_named_d k ω θ D σ high.quot.source.model)
    (gen : Rp_gen_d ω ρ high.quot.source.model (.step θ m D σ) q) :
    Ra_image_union_d j ρ τ ∧ Rp_std_d k ω β E τ p' h' ∧ Rp_solid_d E p' h' := by
  have uq := high.quot
  haveₛ⟨q',qy,qq,tag⟩ := high.pair_image_l Z pp hh key
  haveₛ⟨C,ξ,prev,next⟩ := dst.prev_l uq.source.omega succ
  have low := high.image_l Z ht uq.source.ready.2.layer.theory (fun _ h => h) prev
  haveₛ⟨ν,_,img,_⟩ := high.sup_l Z top
  have names := high.high_names_l Z top ht prev named img qq gen
  have keep := high.high_preserve_l Z succ top ht dst named
  haveₛ⟨eq,std,sld⟩ := high.standard_l Z top ht dst keep img (g := .step β m C ξ)
    low.sub next hp solid pp hh tag qy names
  exact ⟨eq ▸ img,std,sld⟩
end

end YesMetaZFC.SetTheory.LargeCardinal
