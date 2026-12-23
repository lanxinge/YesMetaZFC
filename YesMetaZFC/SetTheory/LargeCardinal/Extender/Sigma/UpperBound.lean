import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ParameterTerms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterDiagonal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterPureGeneration

/-! # 源的单值生成性给出投射等式
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i b z h H F p v B J L Q T U : M.Domain}
variable {G ρ σ τ ν p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include Z act

/-- 目标中的单值生成式直接给出缺失主码。这里使用的默认值只有源生成参数的像。 -/
theoremₛ Eu_action_d.projectum_l (pr : Ra_pr1_d k ω c X σ) (dst : Ra_pr1_d k ω b Y τ)
    (px : M.mem p X) (gen : Rp_gen_d ω σ act.quot.source.model .one p) : Ra_image_union_d j σ τ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,_,top⟩ := act.one_l Z pr
  haveₛ⟨ν,lim,img,lower,_⟩ := act.bound_l Z pr dst
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,cl⟩ := uq.level_l Z
  haveₛ⟨_,dst',sub⟩ := ra_pr1_exists_l Z hw uq.target uq.collapse.transitive
  obtain rfl := dst.unique_l k dst'
  haveₛ⟨p',py,pp⟩ := act.elementary.inject.1.2.2 _ px
  have names := act.first_names_l Z top img pp gen
  haveₛ⟨T,table⟩ := ra_mc_exists_l Z (c := b) (C := Y) (ρ := ν) (p := p') hw
  have miss : ¬ M.mem T Y := by
    refine names.missing_l Z uq.target uq.collapse.transitive hw cl.1 lim
      (fun _ h => sub _ (lower _ h)) fun z => (table z).trans ⟨fun h => ⟨p',py,rfl,h⟩,?_⟩
    rintro ⟨v,_,eq,h⟩
    change v = p' at eq
    exact eq ▸ h
  have upper := table.projectum_le_l Z hw ob ly uq.target cl lim py miss dst
  exact Z.1.eq_of_same_members ν τ (fun i => ⟨lower i,upper i⟩) ▸ img

end YesMetaZFC.SetTheory.LargeCardinal
