import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.IndexModel
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.ShortObstruction

/-! # 两种初段位置在原供体中的取回
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e d γ g P i h F v α E L Q U W G K l : M.Domain}

/-- 一张表的实际记录位置。可以直接在 X 上读到，也可以先对 v 处的行
作一次索引超幂，再在所得序列内读到。两种情形均要求行号属于相应载体。 -/
def Eg_place_d (l : M.Models KP) (ω P X v α d E : M.Domain) : Prop :=
  (M.mem α X ∧ ∃ W, Eg_record_d l ω P α d E W) ∨
    ∃ Q Y W, Eg_after_d l ω P v Q Y ∧ M.mem α Y ∧ Eg_record_d l ω Q α d E W

theoremₛ Eg_unplaced_d.excludes_l {l : M.Models KP} (va : M.mem v α)
    (out : Eg_unplaced_d l ω P d α) : ¬ Eg_place_d l ω P X v α d E := by
  rintro (⟨_,W,row⟩ | ⟨Q,Y,_,⟨e,G,U,g,row,edge,_⟩,ay,_⟩)
  · exact out.1 E W row
  exact out.2 v va e G U Y g row edge ay

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 两种放置都给出原供体中的实际测度图。一次超幂的情形先坍塌
整个较早的行，再在其可接受层中读出所需记录。 -/
theoremₛ Eg_place_d.internal_l (hw : M.IsOmega ω)
    (row : Eg_record_d k ω P L e F X) (acc : Ra_acceptable_d k P L)
    (vl : M.mem v L) (site : Eg_place_d k ω P X v α d E) : M.mem E X := by
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  rcases site with ⟨ax,W,old⟩ | ⟨Q,Y,W,after,ay,old⟩
  · have al := (ht _).mpr ⟨ax,(old.level_l Z).1⟩
    exact old.internal_l Z hw (fun i h => acc i (ol.transitive _ al _ h)) ol lx ax
  haveₛ⟨yx,γ,og,ly,good⟩ := after.inside_l Z hw row acc vl
  haveₛ⟨oa,lw,height,_⟩ := old.level_l Z
  haveₛ⟨ag,_⟩ := height.inside_l Z oa lw oa og ly ay
  exact ja_value_trans_l K lx _ yx _ (old.internal_l Z hw
    (fun i h => good i (og.transitive _ ag _ h)) og ly ay)

end YesMetaZFC.SetTheory.LargeCardinal
