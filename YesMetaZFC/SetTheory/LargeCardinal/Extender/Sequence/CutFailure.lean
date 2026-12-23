import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.MissingTests
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportEscape

/-! # 低层上方的非良基商
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X e d γ f g P i x a A h H D F p B L Q T U W : M.Domain}
variable {G N π θ G₀ K C Q₀ : M.Domain}

/-- 在任意次数的非良基支撑商上，低层部分仍良基。所有下降列逐项避开低层。
还存在一棵各层属于 H 的外部坏测试树。 -/
structure Ew_obstruction_d (l : M.Models KP) (ω d L F H N U G Q : M.Domain) : Prop where
  low : ∃ G₀ Q₀, Ew_raw_d ω d L H H F G₀ Q₀ ∧ Wf_rel_d G₀ Q₀
  descent : ∃ g, Fn0_d ω G g ∧ Wf_desc_d Q g
  avoid : ∀ g, Fn0_d ω G g → Wf_desc_d Q g → ∀ i p, Rd_entry_d i p g →
    ∀ C, M.mem C H → ¬ Ew_big_d ω d L F (fun e => ∀ x, Ew_value_d d L p e x → M.mem x C)
  missing : ∃ A f T, Eg_missing_d l ω d L F H N U A f T

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Eg_floor_d.failure_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (acc : Ra_acceptable_d k B L) (row : Eg_record_d k ω B L d F X)
    (wd : M.mem ω d) (hx : M.MemberSubset H X) (edge : Eg_edge_d k ω H W π d L F)
    (base : Ew_source_d k ω d L H F) (sections : ∀ f, M.mem f P → Ra_closed_d f H)
    (raw : Ew_raw_d ω d L P U F G Q) (bad : ¬ Wf_rel_d G Q) :
    Ew_obstruction_d k ω d L F H N U G Q := by
  haveₛ⟨e,crit,sub⟩ := edge.critical
  haveₛ⟨G₀,Q₀,low⟩ := ew_raw_l Z hw d L H H F
  haveₛ⟨_,col,_⟩ := low.recover_l Z hw floor.limit.1 floor.source edge.map edge.target
    edge.hull crit.image sub base edge.trace
  have wf := col.well_founded_l k
  have wl : M.MemberSubset ω L := fun _ h =>
    edge.length.transitive _ edge.above _ (crit.ordinal.transitive _ wd _ h)
  haveₛ⟨A,g,levels,hit,inj,miss⟩ := raw.bad_tests_l Z hw dc wl base bad
  haveₛ⟨T,missing⟩ := floor.missing_l Z hw og ln acc row wd hx base levels hit inj miss
  exact ⟨⟨G₀,Q₀,low,wf⟩,Classical.byContradiction fun no =>
      bad (wf_of_no_desc_l Z dc fun f fl desc => no ⟨f,fl,desc⟩),
    fun _ fn desc _ _ ip _ ch =>
      Ew_raw_d.avoid_l Z hw floor.source edge.src sections base low wf raw fn desc ip ch,
    A,g,T,missing⟩

end YesMetaZFC.SetTheory.LargeCardinal
