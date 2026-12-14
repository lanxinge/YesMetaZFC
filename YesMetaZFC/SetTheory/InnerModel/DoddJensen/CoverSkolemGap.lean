import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalTarget
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPartAgreement

/-! # 首个缺码后继层没有延拓图

这里不假定目标层可迭代、共尾、在 K 中，甚至不假定它是 Jensen 层。
限制到像的并之后，只要目标谓词在 K 中，生成性和原壳的大小差即给矛盾。
若 τ 正好是 K 的 δ 后继，原还原的 E 只需逐 κ 和 κ² 码同像。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T X Y m : M.Domain}
  {Φ : List Lr_formula}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

section
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw inf g

theoremₛ Dj_lift_d.no_generated_bound_l {R a V s p}
    (oa : M.IsOrdinal a) (lx : Ja_value_d R a X)
    (h : Dj_bounded_map_d X Y m) (rv : Rd_entry_d R V m)
    (cv : Dj_core_d k ω V) (gen : Ra_generated_d k ω R X s p) (se : M.mem s η)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m) : False := by
  have level : Ra_level_d R X := ⟨a,oa,lx⟩
  obtain_dep ⟨T₁,_,r,co,vy,f,b,ob,ly⟩ := h.predicate_target_l Z level rv
  obtain ⟨rx,vt⟩ := r.graph.bound_l rv
  have cut : Ra_cut_d R X R := ⟨fun _ u => ⟨r.source R rx _ u,u⟩,fun _ _ u => u⟩
  obtain_dep ⟨c,L,src⟩ := spred_exists_l I Z ⟨R,rx⟩ (r.source R rx)
  obtain_dep ⟨d,N,dst⟩ := spred_exists_l I Z ⟨V,vt⟩ vy
  exact g.no_generated_trace_l C hw inf oa lx ob ly cv src dst
    (f.sigma1_l Z level ⟨b,ob,ly⟩ co src dst) cut gen se same

theoremₛ Dj_lift_d.no_successor_trace_l {R a V L H}
    (lim : M.IsLimitOrdinal η) (gap : Ra_first_gap_d R η L a H X)
    (rel : M.IsSetRelationOn I R κ) (h : Dj_bounded_map_d X Y m)
    (rv : Rd_entry_d R V m) (cv : Dj_core_d k ω V)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m) : False := by
  obtain_dep ⟨v,ve,x,xx,low,new⟩ := gap.new
  have both : ∃ u, M.mem u η ∧ M.MemberSubset κ u ∧ M.MemberSubset v u := by
    rcases KP.ordinal_trichotomy_l k g.limit.1 (lim.1.mem ve) with eq | lt | gt
    · exact ⟨v,ve,fun _ u => eq ▸ u,fun _ u => u⟩
    · exact ⟨v,ve,(lim.1.mem ve).transitive κ lt,fun _ u => u⟩
    · exact ⟨κ,g.above,fun _ u => u,g.limit.1.transitive v gt⟩
  obtain_dep ⟨u,ue,ku,vu⟩ := both
  obtain_dep ⟨s,us,gen⟩ := gap.generated_l Z hw lim.1 ku ue rel xx (low.mono_l vu) new
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨X₁,lx⟩ := ja_value_exists_l K R b
  have level : Ja_value_d R b X :=
    (ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ab gap.level lx)).symm ▸ lx
  exact g.no_generated_bound_l C hw inf ob level h rv cv gen (oc_succ_in_lim_l k lim ue us) same

end

local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z _ hd.1⟩ : D.Domain)
variable (next : D.IsHartogsNumber J t d)
  (sub : M.MemberSubset E X)
  (same : ∀ x, M.mem x E → Ra_bounded_d κ x → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m)
include hw inf hd bad g next sub same

theoremₛ Dj_reduction_d.no_successor_low_l {R a L H}
    (gap : Ra_first_gap_d R η L a H X) (rel : M.IsSetRelationOn I R κ)
    (re : M.mem R E) (h : Dj_bounded_map_d X Y m) : False := by
  obtain_dep ⟨V,rv⟩ := g.toLr_map_d.value_l (g.subLevel _ (g.subPart _ re))
  have cv := g.target _ _ (g.subPart _ re) rv
  have bd : Ra_bounded_d κ R := .inr fun p pr => by
    obtain_dep ⟨i,u,tag⟩ := rel.1 p pr
    obtain ⟨ik,uk⟩ := rel.2 i u ⟨p,tag,pr⟩
    exact ⟨i,ik,u,uk,tag⟩
  have lim := (g.toLr_map_d.limit_l Z hw g.image).mpr (bad.limit_l Z hw inf)
  have high := g.part_agree_l C hw inf hd bad next sub same h
  exact g.toDj_lift_d.no_successor_trace_l C hw inf lim gap rel h (same _ re bd _ rv) cv
    (fun x xe => high x (((g.part_height_l C hw inf hd bad x).mp xe).1))

end YesMetaZFC.SetTheory.InnerModel
