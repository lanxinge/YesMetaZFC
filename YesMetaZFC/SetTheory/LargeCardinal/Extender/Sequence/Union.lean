import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.InitialSegment

/-! # 共尾截面与阶段谓词的并
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d γ P i x V t D F p L Q U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 极限层的序列条件可在任意共尾族的截面上检验。每条记录出现的
层有界，越过这个界就能同时带回决定整行的所有数据。 -/
theoremₛ eg_sequence_limit_l (lim : M.IsLimitOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (py : M.MemberSubset P Y) :
    Eg_sequence_d k ω P ↔ ∀ i, M.mem i γ → ∃ j V D, M.mem i j ∧ M.mem j γ ∧
      InnerModel.Ja_value_d P j V ∧ Ra_cut_d P V D ∧ Eg_sequence_d k ω D := by
  constructor
  · intro seq i ig
    haveₛ⟨j,jg,ij⟩ := lim.2.2 i ig
    haveₛ⟨V,lv⟩ := ja_value_exists_l K P j
    haveₛ⟨D,cut⟩ := ra_cut_exists_l k P V
    exact ⟨j,V,D,ij,jg,lv,cut,seq.cut_l Z (lim.1.mem jg) lv cut⟩
  intro co p pp
  haveₛ⟨i,ig,X,lx,px⟩ := (ja_limit_l K lim ly p).mp (py p pp)
  haveₛ⟨j,V,D,ij,jg,lv,cut,seq⟩ := co i ig
  have oj := lim.1.mem jg
  have pv := ja_value_mono_l K (oj.transitive _ ij) lx lv _ px
  haveₛ⟨L,t,U,d,F,tag,tu,row⟩ := seq p (cut.2 p pv pp)
  have same x (xv : M.mem x V) : M.mem x D ↔ M.mem x P :=
    ⟨fun xd => (cut.1 _ xd).2,cut.2 _ xv⟩
  have ld := ja_value_trace_l K oj lv cut
  exact ⟨L,t,U,d,F,tag,tu,(row.move_l Z oj ld (tag.mem_l M (ja_value_trans_l K lv) pv).1 same).2.2⟩

/-- 直接对一族相容的阶段谓词取并。只要求每个阶段在自己的层上
不再被改写，不必先给出极限谓词或臆定它已是序列。 -/
theoremₛ eg_sequence_union_l (R : M.Domain)
    (stages : ∀ D, M.mem D R → Eg_sequence_d k ω D ∧ ∃ γ Y, M.IsOrdinal γ ∧
      InnerModel.Ja_value_d D γ Y ∧ M.MemberSubset D Y ∧
        ∀ Q, M.mem Q R → ∀ x, M.mem x Y → M.mem x Q → M.mem x D) :
    ∃ P, (∀ p, M.mem p P ↔ ∃ D, M.mem D R ∧ M.mem p D) ∧ Eg_sequence_d k ω P := by
  letₛ P := ⟪⋃R⟫
  refine ⟨P,hP,fun p pp => ?_⟩
  haveₛ⟨D,dr,pd⟩ := (hP p).mp pp
  haveₛ⟨seq,γ,Y,og,ly,sub,endExt⟩ := stages _ dr
  haveₛ⟨L,t,X,d,F,tag,tx,row⟩ := seq p pd
  have same x (xy : M.mem x Y) : M.mem x D ↔ M.mem x P := by
    refine ⟨fun xd => (hP x).mpr ⟨D,dr,xd⟩,fun xp => ?_⟩
    haveₛ⟨Q,qr,xq⟩ := (hP _).mp xp
    exact endExt Q qr _ xy xq
  have inside := (tag.mem_l M (ja_value_trans_l K ly) (sub p pd)).1
  exact ⟨L,t,X,d,F,tag,tx,(row.move_l Z og ly inside same).2.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
