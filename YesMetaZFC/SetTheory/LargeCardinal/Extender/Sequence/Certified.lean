import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.ReadMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.VisibleRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.InitialSegment
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSample

/-! # 逐行记录一元测度的外部证据
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e d γ P x t h F p L Q U W G L' K : M.Domain}

variable (l : M.Models KP) in
/-- 两种足够排除反例的证据。临界点在背景中仍是基数，
或者由唯一的一元坐标读出的测度在背景中可数完备。 -/
set_predicate Eg_checked_d / eg_checked_m (ω d L X F) in M using l,l.1,(kp_pair_l l) :=
  ⟪Formula.satisfies_isCardinal_iff(d) ∨ ∃ U, Eo_projection_d(ω,d,L,X,F,U) ∧ Dj_cc_d(ω,d,U)⟫

variable (l : M.Models KP) in
/-- 每个条目连同它的实际整行和该行的证据一起读出。 -/
set_predicate Eg_certified_d / eg_certified_m (ω P) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ p ∈ P, ∃ L t X d F, kpair0_sat_l(p,L,t) ∧ t ∈ X ∧ Eg_record_d(ω,P,L,d,F,X) ∧
    Eg_checked_d(ω,d,L,X,F)⟫

theoremₛ Eg_certified_d.empty_l (l : M.Models KP) (empty : ∀ p, ¬ M.mem p P) :
    Eg_certified_d l ω P := fun p h => (empty p h).elim

theoremₛ Eg_certified_d.sequence_l (l : M.Models KP) (seq : Eg_certified_d l ω P) :
    Eg_sequence_d l ω P := by
  intro p h
  haveₛ⟨L,t,X,d,F,key,tx,row,_⟩ := seq p h
  exact ⟨L,t,X,d,F,key,tx,row⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 外部证据只依赖行号、行号层及测度图。改变更高谓词或截取初段时可原样保留。 -/
theoremₛ Eg_certified_d.cut_l (seq : Eg_certified_d k ω P)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y) (cut : Ra_cut_d P Y Q) :
    Eg_certified_d k ω Q := by
  intro p pq
  haveₛ⟨py,pp⟩ := cut.1 p pq
  haveₛ⟨L,t,X,d,F,key,tx,row,ok⟩ := seq p pp
  have same x (xy : M.mem x Y) : M.mem x P ↔ M.mem x Q :=
    ⟨cut.2 _ xy,fun h => (cut.1 _ h).2⟩
  have ly' := (key.mem_l M (ja_value_trans_l K ly) py).1
  exact ⟨L,t,X,d,F,key,tx,(row.move_l Z og ly ly' same).2.2,ok⟩

/-- 记录的唯一性将条目携带的证据传给同一行任意一种索引表示。 -/
theoremₛ Eg_certified_d.checked_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (seq : Eg_certified_d k ω P) (row : Eg_record_d k ω P L d F X) :
    Eg_checked_d k ω d L X F := by
  haveₛ⟨W,step⟩ := ja_step_exists_l K P X
  haveₛ⟨p,t,key,_,pp,_⟩ := row.visible_l Z hw acc step
  haveₛ⟨L',t',Y,e,G,key',_,other,ok⟩ := seq p pp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  obtain ⟨rfl,rfl,rfl⟩ := row.unique_l Z hw acc other
  exact ok

end YesMetaZFC.SetTheory.LargeCardinal
