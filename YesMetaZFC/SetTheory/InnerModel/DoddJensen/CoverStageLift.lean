import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageRelations

/-! # 所选子层的两种像与原测度层的有界测试

第二个规范 δ 迭代同样是所选像中的真初段。此时比较的参数是 κ+1 而
不是 η；允许临界点上的无界关系，所以前后两个方向都要验证。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A X U Y R Q b x : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
include hw inf hd

theoremₛ Dj_lift_d.first_iterate_l
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (club : Oc_club_filter_d δ R) (ob : M.IsOrdinal b) (lev : Ja_value_d R b Y)
    (sq : M.IsCartesianProduct I Q κ κ) (xy : Rd_entry_d X Y j)
    (it : Dj_iterable_d k κ X U)
    (bd : M.MemberSubset x κ ∨ M.MemberSubset x Q)
    (xY : M.mem x Y) (nx : ¬ M.mem x X) :
    ∃ a N V, M.mem δ a ∧ M.mem a b ∧ M.mem N Y ∧ Dj_iterate_d k κ X U δ δ N V ∧
      Dj_iterable_d k δ N V ∧ Ja_value_d R a N ∧ Ra_cut_d R N V ∧
      (∀ y, Ra_bounded_d κ y → (M.mem y N ↔ M.mem y X)) ∧ ¬ M.mem x N := by
  obtainₛ _, inc := ⟪X ↪ B⟫ using I via (g.trans X (g.toLr_map_d.src_l xy))
  obtain_dep ⟨_,size⟩ := g.size
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨N,V,move,r,cut,a,oa,ln⟩ := it.regular_iterate_l C hw
    (ZFC.hartogs_regular_l I C hw inf hd) wd md (ZF.exists_compositionInjection Z I inc size) club
  have early (y) (h : Ra_bounded_d κ y) : M.mem y N ↔ M.mem y X := by
    rcases (ra_bounded_iff_l sq).mp h with sub | sub
    · exact (move.subsets_l Z sub).symm
    · exact ⟨move.relation_back_l Z sq sub,move.relation_forward_l Z g.upper sq sub⟩
  have nt : ¬ M.mem x N := fun xn => nx ((early x ((ra_bounded_iff_l sq).mpr bd)).mp xn)
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k oa ob with eq | lt | gt
    · exact (nt (ja_value_mono_l K (eq ▸ fun _ h => h) lev ln x xY)).elim
    · exact lt
    exact (nt (ja_value_mono_l K (oa.transitive b gt) lev ln x xY)).elim
  exact ⟨a,N,V,dj_stage_index_l C hw inf hd oa ln (r.stage_l Z).index,
    ab,ja_value_mem_l K ab ln lev,move,r,ln,cut,early,nt⟩

end YesMetaZFC.SetTheory.InnerModel
