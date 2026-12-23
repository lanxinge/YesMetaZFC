import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Los

/-! # 正次数商的对角嵌入
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i b H F B J L Q U G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z u1

/-- 常值名字给出的对角嵌入在带谓词 Σ₁ 公式上双向保真。
归约到与所有常值相容的一次完整赋值即可。 -/
theoremₛ Eu_quot_d.diagonal_l :
    ∃ j, Ew_diag_d d L J j ∧ Spred_s1map_d I c R b S j u1.source.model.1 u1.target.1 := by
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  haveₛ⟨_,_,_,_,lh,ht,dt,_,cut⟩ := u1.source.levels
  have dx := ja_value_mono_l K cut.above lh cut.level d ((ht d).mp dt).1
  have hw := u1.source.omega
  have sep := u1.source.separates_l Z u1.measures oa lx old
  haveₛ⟨j,inj,diag⟩ := u1.raw.diagonal_l Z hw (ja_generated_source_l Z hw oa lx dx)
    (u1.source.internal_l Z) u1.measures sep u1.collapse
  refine ⟨j,diag,inj,?_⟩
  intro l φ hc pr ρ η val
  haveₛ⟨ps,names⟩ := ew_tuple_l fun i => diag (val i)
  have agr := u1.agree_l Z (ps := ps) (η := η) (fun i => (names i).1) pr hc
  haveₛ⟨e,fe,sat⟩ := Ew_big_d.point_l Z u1.measures agr
  exact (sat ρ (fun i => (names i).2 e fe)).symm

end YesMetaZFC.SetTheory.LargeCardinal
