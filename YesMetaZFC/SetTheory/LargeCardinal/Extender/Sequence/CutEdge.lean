import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestSegment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Restriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportExtension

/-! # 同一供体算出的两份低层及其作用图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j d γ f a r h H D F B L T U N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 供体在选择新行和比较旧行号时所算的两个 d⁺ 一致。
所以索引图限制在同一个 H 上，而 H 同时控制实际作用段 U 的所有测试。 -/
theoremₛ Eg_floor_d.edge_l (hw : M.IsOmega ω)
    (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (acc : Ra_acceptable_d k B γ)
    (inside : M.mem L N) (row : Eg_record_d k ω B L d F X) (large : ¬ Ra_number_d d N L) :
    M.mem L γ ∧ M.mem ω d ∧ M.MemberSubset H X ∧
      ∃ Y j, Eg_edge_d k ω H Y j d L F ∧ Ew_source_d k ω d L H F := by
  obtain ⟨lt,dt,ct,lh,lh',ht,num,low,agree,cut⟩ := floor
  haveₛ⟨lg,_,wd,_,r,T,Y,j,S,_,lr,rt,edge,seq,fam,dr,cr,small,tx⟩ :=
    row.restrict_l Z hw og ln acc inside large
  have eq : θ = r := by
    rcases KP.ordinal_trichotomy_l k lt.1 cr.2.1 with eq | h | h
    · exact eq
    · haveₛ⟨f,ft,inj⟩ := small θ h
      exact (ct.2.2 _ dt ⟨f,rt.sub _ ft,inj⟩).elim
    haveₛ⟨f,fh,inj⟩ := num r h
    exact (cr.2.2 _ dr ⟨f,low.sub _ fh,inj⟩).elim
  subst r
  obtain rfl := ja_value_unique_l K lh' lr
  haveₛ⟨e,crit,sub⟩ := edge.critical
  have ne := (crit.limit_l Z edge.map).2.1
  exact ⟨lg,wd,tx,Y,j,edge,
    fam.direct_l Z hw lt.1 lh ne edge.map crit.image seq sub⟩

end YesMetaZFC.SetTheory.LargeCardinal
