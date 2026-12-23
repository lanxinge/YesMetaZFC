import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.IndexHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Admissible

/-! # 供体中的一次索引超幂和对应谓词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j d γ P i x b h F v χ L Q G N K l : M.Domain}

/-- 由被动谓词的 v 行得到的一次索引超幂，保留其中使用的实际谓词 Q。 -/
def Eg_after_d (l : M.Models KP) (ω P v Q Y : M.Domain) : Prop :=
  ∃ d F X j, Eg_record_d l ω P v d F X ∧ Eg_edge_d l ω X Y j d v F ∧
    (∀ x, M.mem x X → (M.mem x P ↔ M.mem x Q)) ∧ Ra_fin_map_d l X Q Y Q j ∧ Ra_level_d Q Y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 每条真实记录都给出一次这样的作用。 -/
theoremₛ Eg_record_d.after_l (hw : M.IsOmega ω) (row : Eg_record_d k ω P v d F X) :
    ∃ Q Y, Eg_after_d k ω P v Q Y := by
  haveₛ⟨Q,χ,_,_,⟨γ,Y,j,b,S,idx,_,same,seq,fam⟩,_⟩ := id row
  haveₛ⟨map,fin,sub,hull⟩ := idx.recover_l Z hw
  haveₛ⟨og,lx,ly,_,crit,dc,cv,card,_⟩ := idx
  have ov := card.2.1
  exact ⟨Q,Y,d,F,X,j,row,⟨ja_generated_source_l Z hw ov lx crit.source,ja_value_trans_l K ly,
    map,ov,ov.transitive _ cv _ dc,⟨b,crit,sub⟩,hull,fam.trace_l Z seq X⟩,same,fin,γ,og,ly⟩

/-- 在行号层作为供体时，较早行的一次索引超幂既在供体中，
又带有可接受的层级。因此能在其中直接读出更高的被动记录。 -/
theoremₛ Eg_after_d.inside_l (hw : M.IsOmega ω)
    (row : Eg_record_d k ω P L e G N) (acc : Ra_acceptable_d k P L)
    (vl : M.mem v L) (after : Eg_after_d k ω P v Q Y) :
    M.mem Y N ∧ ∃ γ, M.IsOrdinal γ ∧ InnerModel.Ja_value_d Q γ Y ∧ Ra_acceptable_d k Q γ := by
  haveₛ⟨ol,ln,_,_⟩ := row.level_l Z
  haveₛ⟨_,ne,model⟩ := row.model_l Z hw acc
  haveₛ⟨d,F,X,j,old,edge,same,fin,γ,og,ly⟩ := after
  have wn := ja_value_ordinals_l K ol ln _ vl
  have yn := old.index_inside_l Z hw ol ln acc ne (ZFCMinus.models_kp_l model)
    (ja_minus_separation_l model) edge wn
  haveₛ⟨ov,lx,ht,_⟩ := old.level_l Z
  haveₛ⟨_,crit,_⟩ := edge.critical
  have low : Ra_acceptable_d k P v := fun i h => acc i (ol.transitive _ vl _ h)
  have lx' := ja_value_congr_l K ov lx same
  have lim := ht.nonempty_limit_l Z ov lx crit.source
  have co := edge.hull.cofinal_l Z hw edge.src edge.map crit.image
  exact ⟨yn,γ,og,ly,edge.map.acceptable_l Z fin co lim lx' og ly (low.congr_l Z ov lx same)⟩

end YesMetaZFC.SetTheory.LargeCardinal
