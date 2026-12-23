import YesMetaZFC.SetTheory.LargeCardinal.Extender.ParallelEdges
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedCoherence

/-! # 共同低层上的生成元不变性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d f g P x a b V n D F L W N π K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 两个作用段在共同低层上的图相同，故较大段给出的每个 d 值代表函数
都可以从共同层逐字取回。生成元的判定也就与所选的作用段无关。 -/
theoremₛ Eg_edge_d.generator_iff_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d P b V) (left : Eg_edge_d k ω X Y j d L F)
    (right : Eg_edge_d k ω N W π d L F) (low : Ra_agree_d d V X)
    (old : Ra_agree_d d V N) (x : M.Domain) :
    Eg_generator_d ω X j d x ↔ Eg_generator_d ω N π d x := by
  have same := left.agreement_l Z hw ob lv right low old
  constructor
  · rintro gen ⟨n,nw,a,inj,f,fn,⟨D,sp,ff⟩,g,fg,ax⟩
    have fv := old.low_function_l Z hw ob lv right.src.closed nw sp fn ff
    exact gen ⟨n,nw,a,inj,f,low.sub _ fv,⟨D,sp,ff⟩,g,(same _ fv _).mpr fg,ax⟩
  rintro gen ⟨n,nw,a,inj,f,fx,⟨D,sp,ff⟩,g,fg,ax⟩
  have fv := low.low_function_l Z hw ob lv left.src.closed nw sp fx ff
  exact gen ⟨n,nw,a,inj,f,old.sub _ fv,⟨D,sp,ff⟩,g,(same _ fv _).mp fg,ax⟩

end YesMetaZFC.SetTheory.LargeCardinal
