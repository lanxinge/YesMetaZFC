import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutFailure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentCofinality
import YesMetaZFC.SetTheory.LargeCardinal.Extender.WeakAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage

/-! # 共同层上的超幂与下降列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y e R j d γ f g i x a A h H D F E B J L T : M.Domain}
variable {U G N π θ R' G₀ K : M.Domain}

/-- 非良基时同时得到无法共同编号的可数族，以及只能在外部合并的正测试列。 -/
structure Ew_failure_d (l : M.Models KP) (ω d L F H N U G R : M.Domain) : Prop where
  obstruction : Ew_obstruction_d l ω d L F H N U G R
  uncovered : ∃ E, M.MemberSubset E U ∧ M.CardinalLessOrEqual (kp_pair_l l) E ω ∧
    ∀ h, M.mem h U → Fn0_d d U h → ¬ ∀ x, M.mem x E → ∃ i, Rd_entry_d i x h

/-- 在作用段上，保留零次商的坍塌、共尾图和被动谓词的实际像。 -/
structure Ew_action_d (l : M.Models KP) (ω D X d L F G R Y J j : M.Domain) : Prop where
  collapse : Wc_map_d G R Y J ∧ Ew_diag_d d L J j
  edge : Eg_edge_d l ω X Y j d L F
  cofinal : Ra_cofinal_d Y j
  weak : Ew_weak_d d X Y
  passive : ∃ A B, Ra_cut_d D X A ∧ M.MemberSubset B Y ∧ Ra_level_d B Y ∧
    Spred_s1_emb_d (kp_pair_l l) X A Y B j ∧ Ra_fin_map_d l X D Y B j

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在整个前驱与真作用段上使用同一个低层索引图。商良基时得到实际的
共尾嵌入和谓词像，非良基时同时定位下降列和失败的共同赋值。 -/
theoremₛ Eg_floor_d.apply_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (acc : Ra_acceptable_d k B γ)
    (inside : M.mem L N) (row : Eg_record_d k ω B L d F X) (large : ¬ Ra_number_d d N L) :
    ∃ G R, Ew_raw_d ω d L U U F G R ∧ Ew_source_d k ω d L U F ∧
      (Ew_failure_d k ω d L F H N U G R ∨ ∃ Y J j, Ew_action_d k ω D U d L F G R Y J j) := by
  haveₛ⟨lg,wd,hx,Y,π,edge,base⟩ := floor.edge_l Z hw og ln acc inside row large
  obtain ⟨lt,dt,_,lh,_,ht,num,_,agree,cut⟩ := id floor
  haveₛ⟨e,crit,sub⟩ := edge.critical
  have ld := crit.limit_l Z edge.map
  have du := agree.sub _ agree.index
  have src := base.transfer_l Z (agree.powers_l Z hw lt.1 lh
    (ja_value_closed_l K cut.ordinal cut.level).1)
  haveₛ⟨G,R,raw⟩ := ew_raw_l Z hw d L U U F
  refine ⟨G,R,raw,src,?_⟩
  by_cases wf : Wf_rel_d G R
  · haveₛ⟨T,J,col⟩ := wc_map_exists_l Z wf
    haveₛ⟨j,diag,co,act,_⟩ := raw.extend_edge_l Z hw lt.1 lh agree cut.ordinal cut.level edge base col
    have fn := row.internal_l Z hw (fun i h => acc i (og.transitive _ lg _ h)) og ln inside
    have weak := act.weak_l Z hw cut.ordinal cut.level lt.1 lh og ln agree floor.low fn
    exact .inr ⟨T,J,j,⟨col,diag⟩,act,co,weak,act.map.passive_l Z hw cut.ordinal cut.level
      col.transitive co ⟨d,du⟩⟩
  have sec := agree.sections_l Z (ja_value_closed_l K lt.1 lh).1
    (ja_value_closed_l K cut.ordinal cut.level).1
  have fail := floor.failure_l Z hw dc og ln (fun i h => acc i (og.transitive _ lg _ h))
    row wd hx edge base sec raw wf
  haveₛ⟨_,_,low,well⟩ := fail.low
  haveₛ⟨_,fl,desc⟩ := fail.descent
  exact .inl ⟨fail,raw.uncovered_l Z hw ld lt lh ht dt num cut base low well fl desc⟩

end YesMetaZFC.SetTheory.LargeCardinal
