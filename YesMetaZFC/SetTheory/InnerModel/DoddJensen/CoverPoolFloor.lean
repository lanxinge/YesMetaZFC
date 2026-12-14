import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolRecovery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageCritical
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBudget

/-! # 缺口前驱及其截迹恢复原像的两张表

在首缺口以前，逐个恢复 η-短鼠段 S 的代码，再以内模型的分离取回 S 和 E。
这里没有把「在相对构造类里」换成「属于前驱本身」。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R Y H G a b L p : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf hd bad g

theoremₛ Dj_reduction_d.floor_seed_l
    (read : ∀ f ∈ dj_pool_tests, f ∈ Φ) (run : ∀ f ∈ dj_run_tests, f ∈ Φ)
    (club : Oc_club_filter_d δ R) (gap : Ra_first_gap_d R η E a H X)
    (cut : Ra_cut_d R H L) (code : Rd_triple_d p δ H L) :
    Dj_mouse_construct_d p S ∧ Dj_mouse_construct_d p E := by
  have ps : Dj_mouse_construct_d p S := by
    refine g.span.front.collect_l C hw g.height ?_
    intro s ss
    obtain_dep ⟨d,Y,V,tag,mouse⟩ := (g.span.front s ss).1.mouse_l
    have m := g.toLr_map_d
    have st := m.trans S (m.src_l g.pool) s ss
    have yb := (rd_triple_mem_l tag m.trans st).2.1
    obtainₛ _,inc := ⟪Y ↪ B⟫ using I via (m.trans Y yb)
    obtain_dep ⟨_,size⟩ := g.size
    have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
    have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
    obtain_dep ⟨b,ρ,q,key⟩ := mouse.regular_key_l C hw wd (ZFC.hartogs_regular_l I C hw inf hd)
      md (ZF.exists_compositionInjection Z I inc size) club
    obtain_dep ⟨N,W,lev,_,it,_⟩ := key.origin_l Z tag mouse
    obtain_dep ⟨_,_,_,_,_,_,nh,target,_⟩ := g.pool_floor_l C hw inf hd bad run club gap s ss
    obtain ⟨rfl,rfl⟩ := target.unique_l Z (show Dj_target_d k δ s N W from ⟨d,Y,V,δ,tag,it⟩)
    have ba := ja_index_le_of_ordinals_l Z hw key.1 gap.ordinal lev gap.level (fun x hx _ => nh x hx)
    obtain_dep ⟨D₀,tc⟩ := ZF.tc_exists_l I Z p
    obtain ⟨_,hm,lm⟩ := rd_triple_mem_l code tc.1 tc.2.1
    have known {x} (hx : M.mem x D₀) :=
      Relative.la_transitive_l D₀ K tc.1 (Relative.la_seed_l D₀ K) hx
    exact ⟨D₀,tc,key.recover_l Z hw mouse.2.2.1 tag gap.ordinal gap.level cut ba tc.1
      (known hm) (known lm)⟩
  exact ⟨ps,ps.mono_l Z (g.seed_part_l C hw inf hd bad read)⟩

end YesMetaZFC.SetTheory.InnerModel
