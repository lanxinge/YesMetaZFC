import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelSize
import YesMetaZFC.Model.SetTheory.Internal.HereditaryKP
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel

/-! # 子集谓词的 Jensen 层基数界

任意谓词的层大小已由整层编号控制。谓词由底集的子集组成时，
再用凝聚把随后出现的每个低子集降到大小至多 μ 的初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω μ κ a F X : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ rt_h_kpi_l {τ H} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal τ) (wt : M.mem ω τ) (hh : H_d I τ H)
    (ne : Nonempty {x // M.mem x H}) : (rt_model_l H ne).Models KPi := by
  have tr := ZF.h_transitive_l I Z hh
  obtain_dep ⟨c, R, hm⟩ := smdl_membership_l I Z ⟨ω, ZF.h_ordinal_l I Z lim hh wt⟩
  have src : Smem_d I c H R := hm
  have mdl := mh_h_kp_l C hw lim wt hh src
  apply rt_model_kpi_l Z tr ne
  refine ⟨rt_model_ext_l Z.1 tr ne, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  exact fun g => (smem_formula_l I src ne s.formula ⟨Fin.elim0, g⟩).mpr
    ((Structure.satisfiesSentence_iff _ s).mp (mdl.2 s hs) g)

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (ok : M.IsOrdinal κ) (km : M.CardinalLessOrEqual I κ μ)
  (pred : ∀ x, M.mem x F → M.MemberSubset x κ) (oa : M.IsOrdinal a) (lx : Ja_value_d F a X)
include hw inf ok km pred oa lx

theoremₛ ja_subsets_stable_l (large : ¬ M.CardinalLessOrEqual I a μ) {b Y}
    (ob : M.IsOrdinal b) (ly : Ja_value_d F b Y) (ky : M.mem κ Y) :
    ∀ x, M.mem x Y → M.MemberSubset x κ → M.mem x X := by
  intro x xy xk
  obtain_dep ⟨c, T, oc, _, lt, _, xt, small, _⟩ :=
    ja_subset_hull_l C hw inf ok km (fun x h => .inl (pred x h)) ob ly ky xy (.inl xk)
  have sub : M.MemberSubset c a := by
    rcases KP.ordinal_trichotomy_l k oc oa with eq | ca | ac
    · exact eq ▸ fun _ h => h
    · exact oa.transitive c ca
    · have at' : M.MemberSubset a T := fun i hi => ja_value_ordinals_l K oc lt i (oc.transitive a ac i hi)
      obtainₛ _, f := ⟪a ↪ T⟫ using I via at'
      obtain_dep ⟨_, g⟩ := small
      exact (large (ZF.exists_compositionInjection Z I f g)).elim
  balance [ja_value_mono_l K]

theoremₛ ja_large_step_l (kx : M.mem κ X) (big : ¬ M.CardinalLessOrEqual I X μ) :
    ∃ b Y, M.SuccessorOf b a ∧ Ja_value_d F b Y ∧ ∀ x, M.mem x Y → M.MemberSubset x κ → M.mem x X := by
  obtain_dep ⟨b, ob, ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨Y, ly⟩ := ja_value_exists_l K F b
  have ky := ja_value_trans_l K ly X (ja_value_mem_l K ab.predecessor_mem lx ly) κ kx
  have large := fun am => big (ja_cardinal_bound_l Z hw inf oa lx am)
  exact ⟨b, Y, ab, ly, by balance [ja_subsets_stable_l]⟩

end YesMetaZFC.SetTheory.InnerModel
