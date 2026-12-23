import YesMetaZFC.SetTheory.LargeCardinal.Extender.WeakAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProductSurjection

/-! # 弱可顺从性与任意高值的有界枚举
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y S j d d' f x y A V H D α β B T G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : InnerModel.Ja_value_d B β Y)
    (map : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (weak : Ew_weak_d d X Y)
include Z oa lx ob ly map crit weak

/-- 在临界点以下，旧序数逐点不动，故任意集合在这里的迹仍在源中。
对共同后继层内的任意 D，用该层的枚举把这个结论推到 D。 -/
theoremₛ Ew_weak_d.trace_l (small : Ra_enumerable_d d H) (sub : M.MemberSubset H X)
    (dh : M.mem D H) : Ra_trace_d X Y j D := by
  have low : Ra_trace_d X Y j d := by
    have dy := ja_value_trans_l K ly _ (map.inject.1.output_mem_of_pairMember crit.image) _
      (crit.moves_l Z map)
    intro T ty
    let φ : Delta0UnarySchema 1 := {
      code := closedₛ set! (x T) ⟪x ∈ T⟫
      delta0 := deltaₛ .mem .. }
    haveₛ⟨V,vy,cut⟩ := ja_separation_l Z ob ly dy φ envₛ[T] (by rowₛ)
    refine ⟨V,weak _ vy (fun x xv => ((cut _).mp xv).1),fun x y xd xy => ?_⟩
    obtain rfl := map.inject.1.1.2 _ _ _ (crit.fixed x xd) xy
    refine (cut _).trans ((and_iff_right xd).trans ?_)
    simp only [φ,schema_read,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨V,f,vh,tr,dv,fh,fn,onto⟩ := small D dh
  have all := low.image_l Z oa lx ob ly map crit.source (sub _ vh) (sub _ fh) fn onto
  intro T ty
  haveₛ⟨S,sx,read⟩ := all T ty
  exact ⟨S,sx,fun x y xd => read x y (tr _ dv _ xd)⟩

/-- 把弱可顺从性用于任意高行的族。控制的是编号域的大小。 -/
theoremₛ Ew_weak_d.numbered_l (small : Ra_enumerable_d d H) (sub : M.MemberSubset H X)
    (num : Ra_numbered_d H X G) : Ra_trace_d X Y j G := by
  haveₛ⟨gx,D,f,dh,fx,fn,onto⟩ := num
  exact (weak.trace_l Z oa lx ob ly map crit small sub dh).image_l Z oa lx ob ly map (sub _ dh) gx fx fn onto

end YesMetaZFC.SetTheory.LargeCardinal
