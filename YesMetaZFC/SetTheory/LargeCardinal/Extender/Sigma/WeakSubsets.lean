import YesMetaZFC.SetTheory.LargeCardinal.Extender.WeakAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FixedSegment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap

/-! # 正次数商的弱可顺从性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f P b A V n H F B J L Q U W G : M.Domain}
variable {ρ Y₀ j₀ ν θ G₀ J₀ K R₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 对同一扩张子，由零次商向正次数商搬运弱可顺从性。
临界点在末行投射的像上确界内，所以它的全部子集都在同名因子的固定范围内。 -/
theoremₛ Eu_factor_d.weak_l (low : Ew_raw_d ω d L X X F G₀ R₀)
    (col : Wc_map_d G₀ R₀ Y₀ J₀)
    (fac : Eu_factor_d k X W Y₀ J₀ j₀ Y J j f) (weak : Ew_weak_d d X Y₀) :
    Ew_weak_d d X Y := by
  have existsTop : ∃ θ n A ρ, Ru_top_d k ω c X θ d n A ρ kind := by
    cases kind with
    | one =>
      haveₛ⟨_,pr,_⟩ := act.quot.source.ready
      haveₛ⟨θ,n,A,_,top⟩ := act.one_l Z pr
      exact ⟨θ,n,A,_,top⟩
    | step _ _ _ _ =>
      haveₛ⟨n,A,ρ,_,top⟩ := act.high_l Z
      exact ⟨_,n,A,ρ,top⟩
  haveₛ⟨_,_,_,_,top⟩ := existsTop
  haveₛ⟨ν,_,img,_⟩ := act.sup_l Z top
  haveₛ⟨_,crit,_⟩ := act.critical
  have dv := (img d).mpr ⟨d,top.low,_,crit.image,crit.moves_l Z (act.bounded_l Z)⟩
  have power := (fac.powers_l Z act low col top img).2 d dv
  exact fun V vy vd => weak V ((power V vd).1.mpr vy) vd

end YesMetaZFC.SetTheory.LargeCardinal
