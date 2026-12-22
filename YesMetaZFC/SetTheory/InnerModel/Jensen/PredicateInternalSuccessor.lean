import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedAcceptance
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorHeight

/-! # 实际的内部后继基数

以一个已知在当前层中不能单射到 κ 的序数为界，取第一处失败。
其全部较小序数在该层内都有编号。对纯 Jensen 层，可以从背景的
Hartogs 数出发，得到一份不需要预设可接受性或内部后继存在的遗传片段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
variable {δ : M.Domain}

include Z in
theoremₛ ja_internal_next_l (oc : M.IsOrdinal c) (lu : Ja_value_d A c U)
    (ok : M.IsOrdinal κ) (ku : M.mem κ U) (od : M.IsOrdinal δ) (du : M.mem δ U)
    (no : ¬ Ra_number_d κ U δ) :
    ∃ θ, M.mem κ θ ∧ M.MemberSubset θ δ ∧ Ra_card_d θ U ∧ Ra_local_size_d κ θ U := by
  obtain_dep ⟨d,ol,sd⟩ := KP.ordinal_successor_l k od
  obtainₛ B,read := ⟪i ∈ d | ¬ Ra_number_d(κ,U,i)⟫
  obtain_dep ⟨θ,tb,first⟩ := KP.mem_minimal_exists_d k ⟨δ,(read δ).mpr ⟨sd.predecessor_mem,no⟩⟩
  obtain ⟨td,miss⟩ := (read θ).mp tb
  have ot := ol.mem td
  have small : Ra_local_size_d κ θ U := fun i it => Classical.byContradiction fun bad =>
    first i ((read i).mpr ⟨ol.transitive θ td i it,bad⟩) it
  have tr := ja_value_trans_l K lu
  have hu : M.mem θ U ∧ M.MemberSubset θ δ := by
    rcases (sd θ).mp td with lt | same
    · exact ⟨tr δ du θ lt,od.transitive θ lt⟩
    · obtain rfl := Z.1.eq_of_same_members θ δ same
      exact ⟨du,fun _ h => h⟩
  have kt : M.mem κ θ := by
    have bad (sub : M.MemberSubset θ κ) : False := by
      obtain_dep ⟨f,fu,num,_⟩ := ja_inclusion_l Z oc lu hu.1 ku sub
      exact miss ⟨f,fu,(co_inj0_iff_l k).mpr num⟩
    rcases KP.ordinal_trichotomy_l k ok ot with eq | lt | gt
    · exact (bad (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (bad (ok.transitive θ gt)).elim
  refine ⟨θ,kt,hu.2,⟨hu.1,ot,?_⟩,small⟩
  rintro i it ⟨f,fu,inj⟩
  obtain_dep ⟨g,gu,num⟩ := small i it
  obtain_dep ⟨h,hy,comp⟩ := ja_comp_inj_l Z oc lu hu.1 (tr θ hu.1 i it) ku fu gu
    ((co_inj0_iff_l k).mp inj) ((co_inj0_iff_l k).mp num)
  exact miss ⟨h,hy,(co_inj0_iff_l k).mpr comp⟩

/-- 给任意非零极限 κ，用 θ ≤ Hartogs(κ) 的实际纯层实现 ZFC⁻。 -/
theoremₛ ja_pure_successor_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (next : M.IsHartogsNumber I δ κ) (empty : ∀ x, ¬ M.mem x A) :
    ∃ θ X, M.mem κ θ ∧ M.MemberSubset θ δ ∧ Ja_value_d A θ X ∧ Ra_height_d θ X ∧
      Ra_local_size_d κ θ X ∧ ∃ ne, (rt_model_l X ne).Models ZFCMinus := by
  obtain_dep ⟨c,oc,dc⟩ := KP.ordinal_successor_l k next.1
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K A c
  have kd := (next.2 κ lk.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have du := ja_value_ordinals_l K oc lu δ dc.predecessor_mem
  have ku := ja_value_trans_l K lu δ du κ kd
  have no (h : Ra_number_d κ U δ) : False := by
    obtain_dep ⟨f,_,inj⟩ := h
    exact KP.mem_irrefl_d k δ ((next.2 δ next.1).mpr ⟨f,(co_inj0_iff_l k).mp inj⟩)
  obtain_dep ⟨θ,kt,td,card,num⟩ := ja_internal_next_l Z oc lu lk.1 ku next.1 du no
  obtain_dep ⟨tc,lim,X,lx,ht,small,cut⟩ := card.successor_level_l Z hw lk oc lu kt num
    (ja_empty_acceptable_l Z hw empty oc)
  have ne : Nonempty {x // M.mem x X} := ⟨⟨κ,((ht κ).mp kt).1⟩⟩
  exact ⟨θ,X,kt,td,lx,ht,small,ne,cut.model_l Z hw lk lim lx ht kt small (ja_value_mem_l K tc lx lu) ne⟩

end YesMetaZFC.SetTheory.InnerModel
