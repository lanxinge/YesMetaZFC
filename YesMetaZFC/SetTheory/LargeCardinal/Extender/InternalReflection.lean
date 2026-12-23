import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompleteReflection

/-! # 从传递模型读出完整反射
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e d x a δ A t h w U K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 完整反射作为闭句从传递模型读出，保留原来的有限元关系和表。
内部 ω 与给定的 ω 相同。 -/
theoremₛ Ek_complete_d.total_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (ne : Nonempty {x // M.mem x X}) (l : (rt_model_l X ne).Models KP)
    (all : Ek_complete_d (M := rt_model_l X ne)) :
    ∃ δ C, Ek_total_d ω δ C X := by
  let U := rt_model_l X ne
  let e : U.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  haveₛ⟨d,w,c,tower,pass⟩ := all
  obtain rfl := KP.kp_omega_image_eq_l l k e ei full tower.omega hw
  have high := tower.image_l l k e ei full hw
  refine ⟨e d,e c,high,d.property,c.property,fun A ax words => ?_⟩
  let a : U.Domain := ⟨A,ax⟩
  have test t (ta : U.mem t a) : Eg_tuple_d w d t := by
    have ta' : M.mem (e t) A := ta
    transferₛ from (words (e t) ta') via e using [eg_tuple_delta_l]
  exact (pass a test).image_l l Z e ei full hw high.transitive (high.closed_l k)

end YesMetaZFC.SetTheory.LargeCardinal
